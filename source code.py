#!/usr/bin/env python3
"""
Yerinde Arşiv Dönüştürücü (ZIP / Çok Parçalı ZIP / RAR4 & RAR5 + Hole Punch + Journal)
--------------------------------------------------------------------------------------
HatchZip'in (docs/how-it-works.md, journal.rs, platform/windows.rs, platform/linux.rs)
mimarisi baz alınarak hazırlanmıştır:
- Elektrik kesintisi / Durdurma sonrası kaldığı yerden devam (Journal + Saved Tail).
- Hole Punching (Windows NTFS FSCTL_SET_SPARSE + FSCTL_SET_ZERO_DATA, Linux fallocate).
- Tekli/çok parçalı ZIP, bölünmüş .zip.001 ve RAR4/RAR5 desteği.
- İsteğe bağlı "İç içe arşivleri de otomatik çıkart (1 katman)" seçeneği.

Opsiyonel (pencere içi sürükle-bırak için):
    pip install tkinterdnd2
"""

from __future__ import annotations

import ctypes
import ctypes.util
import errno
import io
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import bz2
import concurrent.futures
import lzma
import tempfile
import threading
import time
import traceback
import zipfile
import zlib
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable, Optional

try:
    import tkinter as tk
    from tkinter import filedialog, messagebox, ttk

    HAS_TK = True
except ImportError:
    tk = None  # type: ignore[assignment]
    filedialog = None  # type: ignore[assignment]
    messagebox = None  # type: ignore[assignment]
    ttk = None  # type: ignore[assignment]
    HAS_TK = False

try:
    from tkinterdnd2 import DND_FILES, TkinterDnD  # type: ignore

    try:
        from tkinterdnd2 import COPY as DND_COPY, MOVE as DND_MOVE  # type: ignore
    except ImportError:
        DND_MOVE = "move"
        DND_COPY = "copy"

    HAS_DND = True
except ImportError:
    DND_FILES = None
    DND_MOVE = "move"
    DND_COPY = "copy"
    TkinterDnD = None
    HAS_DND = False

try:
    import inflate64  # type: ignore

    HAS_DEFLATE64 = True
except ImportError:
    inflate64 = None
    HAS_DEFLATE64 = False

try:
    import zstandard  # type: ignore

    HAS_ZSTD = True
except ImportError:
    zstandard = None
    HAS_ZSTD = False

ZIP_METHOD_NAMES: dict[int, str] = {
    0: "Stored",
    8: "Deflate",
    9: "Deflate64",
    12: "BZip2",
    14: "LZMA",
    93: "Zstandard",
    98: "PPMd",
}

try:
    import pystray  # type: ignore[import-not-found]
    from PIL import Image as PilImage  # type: ignore[import-not-found]
    HAS_TRAY = True
except Exception:
    pystray = None
    PilImage = None
    HAS_TRAY = False

CHUNK_SIZE = 4 * 1024 * 1024  # 4 MB yüksek hızlı okuma/yazma tamponu
WRITE_BUF_SIZE = 4 * 1024 * 1024  # 4 MB SSD/NVMe yazma tamponu
HOLE_PUNCH_MIN_ENTRY = 64 * 1024 * 1024  # 64 MB ve üzeri tek dosyalarda delik açma aktif
HOLE_PUNCH_STEP = 128 * 1024 * 1024  # Her 128 MB'ta bir diskten blok boşalt (daha az flush)
HOLE_PUNCH_GUARD = 512 * 1024  # Okuyucu tampon güvenliği (512 KB)
NTFS_PUNCH_UNIT_CLUSTERS = 16  # NTFS sparse birimi = 16 küme
NTFS_PUNCH_UNIT_FALLBACK = NTFS_PUNCH_UNIT_CLUSTERS * 4096  # 64 KiB varsayılan
PROGRESS_INTERVAL_SEC = 0.2  # Arayüzü en az 200 ms'de bir güncelle
ZIP_COMMIT_BATCH_FILES = 256  # HatchZip tarzı 256 dosya toplu commit + paralel çıkartma
ZIP_COMMIT_BATCH_BYTES = 64 * 1024 * 1024  # veya her 64 MB arşiv verisinde bir
PARALLEL_WORKERS = min(8, max(2, os.cpu_count() or 4))

RAR_BATCH_MAX_BYTES = 128 * 1024 * 1024  # 128 MB / grup
RAR_BATCH_MAX_FILES = 128

JOURNAL_VERSION = 1
JOURNAL_SUFFIX = ".yzd-journal.json"
TAIL_SUFFIX = ".yzd-tail"
PART_TMP_SUFFIX = ".yzd-part"

RAR5_SIG = b"Rar!\x1a\x07\x01\x00"
RAR4_SIG = b"Rar!\x1a\x07\x00"

SPLIT_ZIP_RE = re.compile(r"^(.+\.zip)\.(\d{3,})$", re.IGNORECASE)
PART_RAR_RE = re.compile(r"^(.+?)\.part(\d+)\.rar$", re.IGNORECASE)
OLD_RAR_VOL_RE = re.compile(r"^(.+?)\.r(\d{2})$", re.IGNORECASE)
UNRAR_VOLUME_RE = re.compile(r"Extracting from\s+(.+)$", re.IGNORECASE)

_FSCTL_SET_SPARSE = 0x000900C4
_FSCTL_SET_ZERO_DATA = 0x000980C8
_FILE_BEGIN = 0
_FILE_ALLOCATION_INFO = 5  # FILE_INFO_BY_HANDLE_CLASS::FileAllocationInfo
_WIN_ERR_INVALID_FUNCTION = 1
_WIN_ERR_NOT_SUPPORTED = 50
_NTFS_RECLAIM_CHECK_STEP = 256 * 1024 * 1024  # Her 256 MB kırpmada gerçek disk tahsisini doğrula
_NTFS_RECLAIM_STUCK_THRESHOLD = 64 * 1024 * 1024  # 64 MB+ serbest kalmadıysa tutamacı yenile

_FALLOC_FL_KEEP_SIZE = 0x01
_FALLOC_FL_PUNCH_HOLE = 0x02


class _FileZeroDataInfo(ctypes.Structure):
    _fields_ = [
        ("FileOffset", ctypes.c_int64),
        ("BeyondFinalZero", ctypes.c_int64),
    ]


_KERNEL32: Any = None
if sys.platform == "win32":
    try:
        _KERNEL32 = ctypes.WinDLL("kernel32", use_last_error=True)
        _KERNEL32.DeviceIoControl.argtypes = [
            ctypes.c_void_p,
            ctypes.c_uint32,
            ctypes.c_void_p,
            ctypes.c_uint32,
            ctypes.c_void_p,
            ctypes.c_uint32,
            ctypes.POINTER(ctypes.c_uint32),
            ctypes.c_void_p,
        ]
        _KERNEL32.DeviceIoControl.restype = ctypes.c_int
        _KERNEL32.GetCompressedFileSizeW.argtypes = [
            ctypes.c_wchar_p,
            ctypes.POINTER(ctypes.c_uint32),
        ]
        _KERNEL32.GetCompressedFileSizeW.restype = ctypes.c_uint32
        _KERNEL32.GetVolumePathNameW.argtypes = [
            ctypes.c_wchar_p,
            ctypes.c_wchar_p,
            ctypes.c_uint32,
        ]
        _KERNEL32.GetVolumePathNameW.restype = ctypes.c_int
        _KERNEL32.GetDiskFreeSpaceW.argtypes = [
            ctypes.c_wchar_p,
            ctypes.POINTER(ctypes.c_uint32),
            ctypes.POINTER(ctypes.c_uint32),
            ctypes.POINTER(ctypes.c_uint32),
            ctypes.POINTER(ctypes.c_uint32),
        ]
        _KERNEL32.GetDiskFreeSpaceW.restype = ctypes.c_int
        _KERNEL32.SetFilePointerEx.argtypes = [
            ctypes.c_void_p,
            ctypes.c_int64,
            ctypes.POINTER(ctypes.c_int64),
            ctypes.c_uint32,
        ]
        _KERNEL32.SetFilePointerEx.restype = ctypes.c_int
        _KERNEL32.SetEndOfFile.argtypes = [ctypes.c_void_p]
        _KERNEL32.SetEndOfFile.restype = ctypes.c_int
        _KERNEL32.SetFileInformationByHandle.argtypes = [
            ctypes.c_void_p,
            ctypes.c_int,
            ctypes.c_void_p,
            ctypes.c_uint32,
        ]
        _KERNEL32.SetFileInformationByHandle.restype = ctypes.c_int
        _KERNEL32.FlushFileBuffers.argtypes = [ctypes.c_void_p]
        _KERNEL32.FlushFileBuffers.restype = ctypes.c_int
    except Exception:
        _KERNEL32 = None

_LIBC: Any = None
if sys.platform.startswith("linux"):
    try:
        _libc_name = ctypes.util.find_library("c") or "libc.so.6"
        _LIBC = ctypes.CDLL(_libc_name, use_errno=True)
        _LIBC.fallocate.argtypes = [
            ctypes.c_int,
            ctypes.c_int,
            ctypes.c_int64,
            ctypes.c_int64,
        ]
        _LIBC.fallocate.restype = ctypes.c_int
    except Exception:
        _LIBC = None


# ---------------------------------------------------------------------------
# Düşük seviye işletim sistemi ve atomik yazma yardımcıları
# ---------------------------------------------------------------------------



# ---------------------------------------------------------------------------
# Gerçek zamanlı hata ve adım günlüğü (YerindeZip_Log.txt)
# ---------------------------------------------------------------------------

_LOG_LOCK = threading.Lock()


def get_app_dir() -> Path:
    """EXE veya Python betiğinin bulunduğu klasörü döner."""
    return (
        Path(sys.executable).resolve().parent
        if getattr(sys, "frozen", False)
        else Path(__file__).resolve().parent
    )


def get_data_dir() -> Path:
    """Ayar ve log dosyalarını .exe yanını kirletmeden sistem uygulama verisi klasöründe saklar."""
    if sys.platform == "win32":
        appdata = os.environ.get("APPDATA") or os.environ.get("LOCALAPPDATA")
        if appdata:
            d = Path(appdata) / "ZipZip"
            d.mkdir(parents=True, exist_ok=True)
            return d
    else:
        d = Path.home() / ".config" / "ZipZip"
        d.mkdir(parents=True, exist_ok=True)
        return d
    return get_app_dir()


def get_log_path() -> Path:
    return get_data_dir() / "ZipZip_Log.txt"


def get_settings_path() -> Path:
    return get_data_dir() / "ZipZip_Settings.json"


def get_default_output_root(lang: Optional[str] = None) -> Path:
    active_lang = (lang or get_language()).lower()
    folder_name = "Cikarilanlar" if active_lang.startswith("tr") else "Extracted"
    return get_app_dir() / folder_name



# ---------------------------------------------------------------------------
# Uluslararasılaştırma / Internationalization (EN / TR)
# ---------------------------------------------------------------------------
_CURRENT_LANG = "en"

I18N: dict[str, dict[str, str]] = {
    "en": {
        "lang_btn": "🌐  EN / TR",
        "theme_light": "☀  Light Mode",
        "theme_dark": "☾  Dark Mode",
        "subtitle": "Shrinks archives back-to-front with no 2x disk space  •  Bi-directional drag & drop  •  Crash recovery",
        "drop_main": "Drag and drop archive file(s) here",
        "drop_sub": ".zip  •  .zip.001  •  .rar  —  or click to browse",
        "drop_sub_loaded": "Click or drop another archive to switch",
        "drop_sub_resume": "Incomplete extraction found — ready to resume",
        "info_empty": "No archive selected yet — drop a .zip or .rar file above to start.",
        "info_all_moved": "All files in the archive were moved and the original archive was deleted.",
        "preview_btn": "📂  Preview Contents / Drag & Move...",
        "custom_dir_chk": "Extract into a single dedicated folder",
        "open_folder_btn": "Open Folder",
        "change_btn": "Change...",
        "nested_chk": "Auto-extract nested archives (1 level — also convert inner .zip / .rar files)",
        "rust_chk_ready": "⚡ Use Rust Turbo Engine (hatchzip.exe embedded — maximum speed)",
        "rust_chk_missing": "⚡ Rust Turbo Engine (hatchzip.exe not found — built-in Python engine active)",
        "ready": "Ready.",
        "start_btn": "Convert to Folder",
        "resume_btn": "Resume Extraction",
        "pause_btn": "Pause",
        "rollback_btn": "Restore to ZIP",
        "cancel_rollback_btn": "Cancel (Restore)",
        "log_btn": "Log",
        "browse_btn": "Select File...",
        "choose_out_title": "Choose Output Folder for Extracted Files",
        "folder_loc_title": "Folder Location",
        "folder_loc_msg": "Folder path:\n{path}",
        "choose_files_title": "Select Archive Files",
        "filter_archives": "Archives",
        "filter_all": "All Files",
        "read_err_title": "Could Not Read Archive",
        "read_err_msg": "Failed to inspect archive:\n{err}",
        "mode_rar_normal": "RAR ({n} part(s) — back-to-front truncate + journal)",
        "mode_rar_solid_multi": "Solid Multi-Part RAR ({n} part(s) — finished parts deleted)",
        "mode_rar_solid_single": "Solid Single RAR ({n} part)",
        "mode_zip_single": "Single ZIP (back-to-front truncate + hole punch + journal)",
        "mode_zip_split": "Split ZIP ({n} part(s) — truncate + hole punch + journal)",
        "mode_zip_multi": "Multiple ZIPs ({n} archives -> single folder)",
        "warn_resume": "\n🔄 Incomplete job detected (journal verified): safe to resume from where it stopped.",
        "warn_no_rar_tool": "\n⚠ WinRAR (UnRAR.exe) or 7-Zip was not found on this PC to extract RAR.",
        "warn_encrypted": "\n⚠ Encrypted archive: in-place conversion is not supported.",
        "warn_low_space": "\n⚠ Insufficient free space: not enough temporary disk space available.",
        "more_parts": " (+{n} more)",
        "tool_sep": "   •   Tool: {tool}",
        "not_supported": "Not supported",
        "files_label": "Files",
        "remaining_files_label": "Remaining files",
        "ready_convert": "Ready to convert.",
        "ready_resume": "Ready to resume.",
        "selected_suffix": " (selected)",
        "selective_suffix": " (selective)",
        "lbl_mode": "Mode",
        "lbl_target": "Target",
        "lbl_archive": "Archive",
        "lbl_extract": "Extract",
        "lbl_free": "Free space",
        "lbl_methods": "Methods",
        "confirm_title": "Confirm",
        "confirm_nested_note": "\n(Nested .zip / .rar archives inside will also be converted to folders.)",
        "confirm_selective_note": "\n(Selective mode: only your {n} selected file(s) will be extracted; others will be skipped.)",
        "status_starting": "Starting conversion...",
        "status_pausing": "Saving current file and pausing safely...",
        "confirm_cancel_rb_title": "Cancel and Restore to ZIP",
        "status_stopping_rb": "Stopping extraction, then restoring files back to ZIP...",
        "status_restoring": "Restoring files back into ZIP...",
        "rb_err_title": "Restore Error",
        "rb_done_title": "Restored to ZIP",
        "rb_done_status": "Restore completed: {name}",
        "rb_done_msg": "Extracted files were restored back into the ZIP and the folder was cleaned up:\n\n{path}",
        "ui_err_title": "Interface Error",
        "ui_err_msg": "An unexpected error occurred (details in log):\n{err}",
        "log_loc_msg": "Log file:\n{path}",
        "paused_title": "Operation Paused",
        "conv_err_title": "Conversion Error",
        "metrics_fmt": "Remaining: {rem}  |  Freed: {freed}",
        "metrics_done": "Remaining: 0 B  |  Cleaned",
        "status_done_prefix": "Completed: {name}",
        "done_title": "Conversion Complete",
        "done_msg": "All files were extracted into a single folder:\n\n{path}",
        "pv_title": "ZipZip — Archive Contents & Drag-Move",
        "pv_select_match": "Select Matching",
        "pv_clear_match": "Clear Matching",
        "pv_select_all": "Select All",
        "pv_drop_root_hint": "📂 Drop target: / (Archive root — select a folder or drag onto one)",
        "pv_drop_root": "📂 Drop target: / (Archive root)",
        "pv_drop_sub": "📂 Drop target: /{folder}/",
        "pv_drop_hover_root": "📂 Will drop into: / (Archive root)",
        "pv_drop_hover_sub": "📂 Will drop into: /{folder}/",
        "pv_col_name": "Select / Folder or File (click to select, drag to move)",
        "pv_col_unp": "Uncompressed",
        "pv_col_comp": "Compressed",
        "pv_col_files": "Files",
        "pv_move_external": "Move dropped external files/folders into archive (delete source)",
        "pv_dnd_hint": "Drag & Move: Drag out → remove from archive  •  Drop into folder → add inside  •  Drag onto folder → move inside archive",
        "pv_no_dnd_hint": "Use the buttons below to move files out of the archive or add files from outside.",
        "pv_add_ext_btn": "Add External...",
        "pv_move_out_btn": "Move Selected to Folder...",
        "pv_apply_btn": "Apply Selection",
        "pv_close_btn": "Close",
        "pv_loading": "Loading...",
        "pv_sel_summary": "Selected: {sel} / {total} files   •   To extract: {size}",
        "pv_drag_err_title": "Drag Error",
        "pv_drag_err_msg": "Could not prepare item:\n{err}",
        "pv_move_in_err_title": "Internal Move Error",
        "pv_move_in_err_msg": "Could not move item into folder:\n{err}",
        "pv_empty_title": "Archive Emptied",
        "pv_empty_msg": "All items in the archive were moved and the original archive was cleaned up.",
        "pv_update_err_title": "Archive Update Error",
        "pv_update_err_msg": "Item was moved to target, but removing it from archive failed:\n{err}",
        "pv_add_err_title": "Add to Archive Error",
        "pv_add_err_msg": "Could not add file/folder to archive:\n{err}",
        "pv_add_dialog_title": "Select Files to Add / Move into Archive",
        "pv_none_sel_title": "No Files Selected",
        "pv_none_sel_move": "Select at least one file to move.",
        "pv_none_sel_apply": "You must select at least one file.",
        "pv_move_dest_title": "Choose Destination Folder for Selected Files",
        "pv_done_title": "Completed",
        "pv_all_moved_msg": "All files were moved to '{dest}' and the original archive was deleted.",
        "pv_moved_shrunk_title": "Moved & Archive Shrunk",
        "pv_moved_shrunk_msg": "{n} file(s) extracted to '{dest}' and removed from the archive.",
        "pv_move_err_title": "Move Error",
        "pv_move_err_msg": "Operation could not be completed:\n{err}",
        "err_paused_resume": "Operation paused. Select the archive again to resume from where it stopped.",
        "err_paused_multi": "Operation paused. You can resume with the remaining ZIP files.",
        "err_paused_untouched": "Operation paused. The archive was not modified.",
        "err_paused_nested": "Nested archive extraction paused.",
        "err_rar_paused": "RAR extraction paused by user.",
        "err_encrypted_not_supported": "Encrypted (password-protected) archives are not supported in in-place truncate mode.",
        "err_no_rar_tool": "WinRAR (UnRAR.exe) or 7-Zip (7z.exe) must be installed to extract RAR archives.",
        "err_no_winrar_delete": "WinRAR (Rar.exe) must be installed to delete files from a RAR archive.",
        "err_no_winrar_add": "WinRAR (Rar.exe) must be installed to add/move files into a RAR archive.",
        "err_no_winrar_move": "WinRAR (Rar.exe) must be installed to move files/folders inside a RAR archive.",
        "err_rust_low_space": "Insufficient disk space (archive untouched):\n{detail}",
        "err_rust_corrupt": "Corrupt archive detected (no files deleted):\n{detail}",
        "err_rust_encrypted": "Encrypted archive:\n{detail}",
        "err_rust_code": "Rust engine error (code {rc}): {detail}",
        "err_invalid_archive": "No valid archive file found.",
        "err_select_supported": "Please select a supported .zip, .zip.001, or .rar file.",
        "status_extracting": "Extracting: {name}",
        "status_restoring_item": "[Restoring to ZIP] {name}",
        "status_inner_prefix": "[Inner archive {i}/{n}] {name}",
        "pwd_title": "Archive Password",
        "tray_open": "Open ZipZip",
        "tray_exit": "Exit",
        "tray_exit_busy_title": "Extraction in Progress",
        "tray_exit_busy_msg": "An archive conversion is currently running. Stop it and exit ZipZip?",
        "pwd_prompt": "'{name}' is password-protected.\nEnter the password to extract:",
        "pwd_show": "Show password",
        "pwd_ok": "Unlock & Convert",
        "pwd_cancel": "Cancel",
        "pwd_required": "Please enter a password to extract this encrypted archive.",
        "pwd_wrong": "Incorrect password (archive was not modified).",
        "info_encrypted_prompt": "\n🔒 Encrypted archive: you will be prompted for the password when converting.",
        "lbl_unknown": "Unknown",
        "confirm_resume_prompt": "Resume incomplete extraction into '{name}'?{sel}{nested}\n\nDo you want to continue?",
        "confirm_start_prompt": "{count} archive file(s) will be converted into '{name}' and the original archive(s) will be truncated/deleted during and after extraction.{sel}{nested}\n\nDo you want to continue?",
    },
    "tr": {
        "lang_btn": "🌐  TR / EN",
        "theme_light": "☀  Açık Mod",
        "theme_dark": "☾  Koyu Mod",
        "subtitle": "2 kat disk alanı harcamadan sondan başa kırpar  •  Çift yönlü sürükle-taşı  •  Kesinti kurtarma",
        "drop_main": "Arşiv dosyasını buraya sürükleyip bırakın",
        "drop_sub": ".zip  •  .zip.001  •  .rar  —  veya seçmek için tıklayın",
        "drop_sub_loaded": "Başka bir arşiv seçmek için tıklayın veya sürükleyin",
        "drop_sub_resume": "Yarım kalmış işlem bulundu — kaldığı yerden devam etmeye hazır",
        "info_empty": "Henüz bir arşiv seçilmedi — başlamak için yukarıya bir .zip veya .rar bırakın.",
        "info_all_moved": "Arşivdeki tüm dosyalar taşındı ve orijinal arşiv silindi.",
        "preview_btn": "📂  İçeriği Önizle / Sürükle-Taşı...",
        "custom_dir_chk": "Çıkarılanları tek özel klasörde topla",
        "open_folder_btn": "Klasörü Aç",
        "change_btn": "Değiştir...",
        "nested_chk": "İç içe arşivleri de otomatik çıkart (1 katman — çıkan .zip / .rar dosyalarını da klasöre çevir)",
        "rust_chk_ready": "⚡ Rust Turbo Motoru kullan (hatchzip.exe gömülü — maksimum hız)",
        "rust_chk_missing": "⚡ Rust Turbo Motoru (hatchzip.exe bulunamadı — yerleşik Python motoru aktif)",
        "ready": "Hazır.",
        "start_btn": "Tek Klasöre Dönüştür",
        "resume_btn": "Kaldığı Yerden Devam Et",
        "pause_btn": "Durdur",
        "rollback_btn": "ZIP'e Geri Al",
        "cancel_rollback_btn": "İptal (Geri Al)",
        "log_btn": "Log",
        "browse_btn": "Dosya Seç...",
        "choose_out_title": "Çıkarılan Dosyalar İçin Özel Klasör Seç",
        "folder_loc_title": "Klasör Konumu",
        "folder_loc_msg": "Klasör yolu:\n{path}",
        "choose_files_title": "Arşiv Dosyalarını Seç",
        "filter_archives": "Arşivler",
        "filter_all": "Tüm Dosyalar",
        "read_err_title": "Arşiv Okunamadı",
        "read_err_msg": "Arşiv incelenemedi:\n{err}",
        "mode_rar_normal": "RAR ({n} parça — sondan başa kırpma + journal)",
        "mode_rar_solid_multi": "Katı (Solid) Çok Parçalı RAR ({n} parça — biten partlar silinir)",
        "mode_rar_solid_single": "Katı (Solid) Tekli RAR ({n} parça)",
        "mode_zip_single": "Tek ZIP (sondan başa kırpma + hole punch + journal)",
        "mode_zip_split": "Bölünmüş ZIP ({n} parça — kırpma + hole punch + journal)",
        "mode_zip_multi": "Çoklu ZIP ({n} arşiv -> tek klasör)",
        "warn_resume": "\n🔄 Yarım kalmış işlem tespit edildi (journal doğrulandı): kaldığı yerden güvenle devam edilebilir.",
        "warn_no_rar_tool": "\n⚠ RAR açmak için bilgisayarda WinRAR (UnRAR.exe) veya 7-Zip bulunamadı.",
        "warn_encrypted": "\n⚠ Şifreli arşiv: yerinde dönüştürme yapılamaz.",
        "warn_low_space": "\n⚠ Yetersiz boş alan: diskte gereken anlık boş yer bulunmuyor.",
        "more_parts": " (+{n} parça daha)",
        "tool_sep": "   •   Araç: {tool}",
        "not_supported": "Desteklenmiyor",
        "files_label": "Dosya sayısı",
        "remaining_files_label": "Kalan dosya",
        "ready_convert": "Dönüştürmeye hazır.",
        "ready_resume": "Kaldığı yerden devam etmeye hazır.",
        "selected_suffix": " (seçilen)",
        "selective_suffix": " (seçici)",
        "lbl_mode": "Mod",
        "lbl_target": "Hedef",
        "lbl_archive": "Arşiv",
        "lbl_extract": "Çıkartılacak",
        "lbl_free": "Boş alan",
        "lbl_methods": "Yöntem",
        "confirm_title": "Onayla",
        "confirm_nested_note": "\n(İç içe çıkan .zip / .rar arşivleri de otomatik klasöre çevrilecek.)",
        "confirm_selective_note": "\n(Seçici mod: yalnızca seçtiğiniz {n} dosya çıkarılacak, diğerleri atlanacaktır.)",
        "status_starting": "Dönüştürme başlatılıyor...",
        "status_pausing": "Mevcut dosya kaydedilip güvenli şekilde durduruluyor...",
        "confirm_cancel_rb_title": "İptal Et ve ZIP'e Geri Al",
        "status_stopping_rb": "İşlem durduruluyor, ardından dosyalar ZIP'e geri yüklenecek...",
        "status_restoring": "Dosyalar ZIP içine geri yükleniyor...",
        "rb_err_title": "Geri Alma Hatası",
        "rb_done_title": "ZIP'e Geri Alındı",
        "rb_done_status": "Geri alma tamamlandı: {name}",
        "rb_done_msg": "Çıkarılan dosyalar tekrar ZIP içine geri yüklendi ve klasör temizlendi:\n\n{path}",
        "ui_err_title": "Arayüz Hatası",
        "ui_err_msg": "Beklenmeyen hata oluştu (detaylar logda):\n{err}",
        "log_loc_msg": "Log dosyası:\n{path}",
        "paused_title": "İşlem Durduruldu",
        "conv_err_title": "Dönüştürme Hatası",
        "metrics_fmt": "Kalan: {rem}  |  Boşaltılan: {freed}",
        "metrics_done": "Kalan: 0 B  |  Temizlendi",
        "status_done_prefix": "Tamamlandı: {name}",
        "done_title": "Dönüştürme Tamamlandı",
        "done_msg": "Tüm parçalar tek klasörde birleştirildi:\n\n{path}",
        "pv_title": "ZipZip — Arşiv İçeriği ve Sürükle-Taşı",
        "pv_select_match": "Eşleşeni Seç",
        "pv_clear_match": "Eşleşeni Kaldır",
        "pv_select_all": "Tümünü Seç",
        "pv_drop_root_hint": "📂 Bırakma hedefi: / (Arşiv kökü — bir klasör seçin veya üzerine sürükleyin)",
        "pv_drop_root": "📂 Bırakma hedefi: / (Arşiv kökü)",
        "pv_drop_sub": "📂 Bırakma hedefi: /{folder}/",
        "pv_drop_hover_root": "📂 Buraya bırakılacak: / (Arşiv kökü)",
        "pv_drop_hover_sub": "📂 Buraya bırakılacak: /{folder}/",
        "pv_col_name": "Seçim / Klasör veya Dosya (tıklayarak seç, sürükleyerek taşı)",
        "pv_col_unp": "Açık Boyut",
        "pv_col_comp": "Sıkıştırılmış",
        "pv_col_files": "Dosya",
        "pv_move_external": "Dışarıdan bırakılan dosya/klasörleri arşive taşı (kaynaktan sil)",
        "pv_dnd_hint": "Sürükle-Taşı: Dışarı sürükle → arşivden sil  •  Dışarıdan klasöre bırak → içine ekle  •  Arşiv içinde klasöre sürükle → klasörün içine taşı",
        "pv_no_dnd_hint": "Alttaki düğmelerle arşivden dışarı taşıyabilir veya dışarıdan arşive dosya ekleyebilirsin.",
        "pv_add_ext_btn": "Dışarıdan Ekle...",
        "pv_move_out_btn": "Seçilenleri Klasöre Taşı...",
        "pv_apply_btn": "Seçimi Uygula",
        "pv_close_btn": "Kapat",
        "pv_loading": "Yükleniyor...",
        "pv_sel_summary": "Seçilen: {sel} / {total} dosya   •   Çıkarılacak: {size}",
        "pv_drag_err_title": "Sürükleme Hatası",
        "pv_drag_err_msg": "Öğe hazırlanamadı:\n{err}",
        "pv_move_in_err_title": "Arşiv İçi Taşıma Hatası",
        "pv_move_in_err_msg": "Öğe klasöre taşınamadı:\n{err}",
        "pv_empty_title": "Arşiv Boşaldı",
        "pv_empty_msg": "Arşivdeki tüm öğeler taşındı ve orijinal arşiv temizlendi.",
        "pv_update_err_title": "Arşiv Güncelleme Hatası",
        "pv_update_err_msg": "Öğe hedefe taşındı ancak arşivden silinirken hata oluştu:\n{err}",
        "pv_add_err_title": "Arşive Ekleme Hatası",
        "pv_add_err_msg": "Dosya/klasör arşive eklenemedi:\n{err}",
        "pv_add_dialog_title": "Arşive Eklenecek / Taşınacak Dosyaları Seç",
        "pv_none_sel_title": "Hiç Dosya Seçilmedi",
        "pv_none_sel_move": "Taşımak için en az bir dosya seçin.",
        "pv_none_sel_apply": "En az bir dosya seçmelisiniz.",
        "pv_move_dest_title": "Seçili Dosyaların Taşınacağı Klasörü Seç",
        "pv_done_title": "Tamamlandı",
        "pv_all_moved_msg": "Tüm dosyalar '{dest}' klasörüne taşındı ve orijinal arşiv silindi.",
        "pv_moved_shrunk_title": "Taşındı ve Arşiv Küçültüldü",
        "pv_moved_shrunk_msg": "{n} dosya '{dest}' klasörüne çıkarıldı ve arşivden silindi.",
        "pv_move_err_title": "Taşıma Hatası",
        "pv_move_err_msg": "İşlem tamamlanamadı:\n{err}",
        "err_paused_resume": "İşlem durduruldu. Arşivi tekrar seçtiğinizde kaldığı yerden devam edebilirsiniz.",
        "err_paused_multi": "İşlem durduruldu. Kalan ZIP dosyalarıyla devam edebilirsiniz.",
        "err_paused_untouched": "İşlem durduruldu. Arşive dokunulmadı.",
        "err_paused_nested": "İç içe arşiv çıkartma işlemi durduruldu.",
        "err_rar_paused": "RAR çıkartma işlemi kullanıcı tarafından durduruldu.",
        "err_encrypted_not_supported": "Şifreli (parolalı) arşivler yerinde kırpma modunda desteklenmiyor.",
        "err_no_rar_tool": "RAR açmak için bilgisayarda WinRAR (UnRAR.exe) veya 7-Zip (7z.exe) kurulu olmalı.",
        "err_no_winrar_delete": "RAR arşivinden dosya silmek için bilgisayarda WinRAR (Rar.exe) kurulu olmalıdır.",
        "err_no_winrar_add": "RAR arşivine dosya eklemek/taşımak için bilgisayarda WinRAR (Rar.exe) kurulu olmalıdır.",
        "err_no_winrar_move": "RAR içinde dosya/klasör taşımak için bilgisayarda WinRAR (Rar.exe) kurulu olmalıdır.",
        "err_rust_low_space": "Yetersiz disk alanı (arşive dokunulmadı):\n{detail}",
        "err_rust_corrupt": "Arşiv bozuk tespit edildi (hiçbir dosya silinmedi):\n{detail}",
        "err_rust_encrypted": "Şifreli arşiv:\n{detail}",
        "err_rust_code": "Rust motoru hatası (kod {rc}): {detail}",
        "err_invalid_archive": "Geçerli bir arşiv dosyası bulunamadı.",
        "err_select_supported": "Desteklenen bir .zip, .zip.001 veya .rar dosyası seçin.",
        "status_extracting": "Çıkartılıyor: {name}",
        "status_restoring_item": "[ZIP'e geri alınıyor] {name}",
        "status_inner_prefix": "[İç arşiv {i}/{n}] {name}",
        "pwd_title": "Arşiv Parolası",
        "tray_open": "ZipZip'i Aç",
        "tray_exit": "Çıkış",
        "tray_exit_busy_title": "İşlem Devam Ediyor",
        "tray_exit_busy_msg": "Şu anda devam eden bir dönüştürme işlemi var. Durdurup ZipZip'ten çıkılsın mı?",
        "pwd_prompt": "'{name}' parolalı (şifreli) bir arşiv.\nÇıkartmak için parolayı girin:",
        "pwd_show": "Parolayı göster",
        "pwd_ok": "Kilidi Aç ve Dönüştür",
        "pwd_cancel": "İptal",
        "pwd_required": "Bu şifreli arşivi açmak için parola girmeniz gerekiyor.",
        "pwd_wrong": "Yanlış parola (arşive dokunulmadı).",
        "info_encrypted_prompt": "\n🔒 Şifreli arşiv: dönüştürme başlatıldığında parola sorulacaktır.",
        "lbl_unknown": "Bilinmiyor",
        "confirm_resume_prompt": "'{name}' klasörüne yarım kalan dönüştürme işlemi kaldığı yerden devam ettirilecek.{sel}{nested}\n\nDevam etmek istiyor musunuz?",
        "confirm_start_prompt": "Toplam {count} arşiv dosyası tek bir '{name}' klasörüne dönüştürülecek ve işlem sırasında/sonunda orijinal arşiv dosyaları kırpılıp silinecektir.{sel}{nested}\n\nDevam etmek istiyor musunuz?",
    },
}


def set_language(lang: str) -> str:
    global _CURRENT_LANG
    _CURRENT_LANG = "tr" if str(lang).lower().startswith("tr") else "en"
    return _CURRENT_LANG


def get_language() -> str:
    return _CURRENT_LANG


def tr(key: str, **kwargs: Any) -> str:
    table = I18N.get(_CURRENT_LANG, I18N["en"])
    text = table.get(key, I18N["en"].get(key, key))
    if kwargs:
        try:
            return text.format(**kwargs)
        except Exception:
            return text
    return text


def load_settings() -> dict[str, Any]:
    """Kayıtlı kullanıcı ayarlarını okur; yoksa varsayılanları döner."""
    defaults: dict[str, Any] = {
        "use_custom_output_dir": True,
        "custom_output_dir": "",
        "extract_nested": False,
        "use_rust_engine": True,
        "theme": "dark",
        "language": "en",
    }
    sp = get_settings_path()
    if not sp.exists():
        legacy = get_app_dir() / "ZipZip_Ayarlar.json"
        if legacy.exists():
            sp = legacy
    if sp.exists():
        try:
            data = json.loads(sp.read_text(encoding="utf-8"))
            if isinstance(data, dict):
                defaults.update(data)
        except Exception:
            pass
    lang = set_language(str(defaults.get("language", "en")))
    defaults["language"] = lang
    cur_dir = str(defaults.get("custom_output_dir") or "").strip()
    if not cur_dir or cur_dir in (str(get_app_dir() / "Cikarilanlar"), str(get_app_dir() / "Extracted")):
        defaults["custom_output_dir"] = str(get_default_output_root(lang))
    return defaults


def save_settings(settings: dict[str, Any]) -> None:
    """Kullanıcı ayarlarını YerindeZip_Ayarlar.json dosyasına kaydeder."""
    try:
        sp = get_settings_path()
        raw = json.dumps(settings, ensure_ascii=False, indent=2).encode("utf-8")
        atomic_write_bytes(sp, raw)
    except OSError:
        pass


def open_folder_in_os(folder: Path) -> None:
    """Klasörü yoksa oluşturur ve işletim sisteminin dosya gezgininde açar."""
    folder.mkdir(parents=True, exist_ok=True)
    if sys.platform == "win32":
        os.startfile(str(folder))  # type: ignore[attr-defined]
    elif sys.platform == "darwin":
        subprocess.Popen(["open", str(folder)])
    else:
        subprocess.Popen(["xdg-open", str(folder)])


def _free_space_for(path: Path) -> int:
    """Hedef klasör (henüz yoksa en yakın üst klasörü) için boş disk alanını döner."""
    probe = path
    while not probe.exists() and probe != probe.parent:
        probe = probe.parent
    return shutil.disk_usage(probe).free


def log_event(message: str) -> None:
    """Her adımı milisaniye damgasıyla anında diske (flush) yazar."""
    now = time.strftime("%Y-%m-%d %H:%M:%S")
    ms = int((time.time() % 1) * 1000)
    line = f"[{now}.{ms:03d}] {message}\n"
    with _LOG_LOCK:
        try:
            with open(get_log_path(), "a", encoding="utf-8") as fp:
                fp.write(line)
                fp.flush()
        except OSError:
            pass


def atomic_write_bytes(target: Path, data: bytes) -> None:
    tmp = target.with_name(target.name + ".tmp")
    tmp.unlink(missing_ok=True)
    is_side_file = target.name.lower().endswith((JOURNAL_SUFFIX, TAIL_SUFFIX))
    with open(tmp, "wb") as fp:
        if is_side_file:
            _hide_path_windows(tmp)
        fp.write(data)
        fp.flush()
        os.fsync(fp.fileno())
    os.replace(tmp, target)
    if is_side_file:
        _hide_path_windows(target)


def journal_path_for(anchor_part: Path) -> Path:
    return anchor_part.with_name(anchor_part.name + JOURNAL_SUFFIX)


def tail_path_for(anchor_part: Path) -> Path:
    return anchor_part.with_name(anchor_part.name + TAIL_SUFFIX)


def save_journal(anchor_part: Path, payload: dict[str, Any]) -> None:
    raw = json.dumps(payload, ensure_ascii=False, indent=2).encode("utf-8")
    jp = journal_path_for(anchor_part)
    atomic_write_bytes(jp, raw)
    _hide_path_windows(jp)


def load_journal(anchor_part: Path) -> Optional[dict[str, Any]]:
    jp = journal_path_for(anchor_part)
    if not jp.exists() or not jp.is_file():
        return None
    data = json.loads(jp.read_text(encoding="utf-8"))
    if data.get("version") != JOURNAL_VERSION:
        raise ValueError(f"Desteklenmeyen journal sürümü: {data.get('version')}")
    return data


def cleanup_side_files(anchor_part: Path) -> None:
    for p in (
        journal_path_for(anchor_part),
        tail_path_for(anchor_part),
        journal_path_for(anchor_part).with_name(journal_path_for(anchor_part).name + ".tmp"),
        tail_path_for(anchor_part).with_name(tail_path_for(anchor_part).name + ".tmp"),
    ):
        p.unlink(missing_ok=True)


def _fs_path(p: Path) -> Path:
    """Windows'ta 240+ karakterlik uzun yollar için \\?\ önekini uygular (disk çağrısız)."""
    if sys.platform != "win32":
        return p
    s = os.path.abspath(str(p))
    if len(s) < 240 or s.startswith("\\\\?\\"):
        return p
    if s.startswith("\\\\"):
        return Path("\\\\?\\UNC\\" + s[2:])
    return Path("\\\\?\\" + s)


def get_punch_unit(directory: Path) -> int:
    if sys.platform == "win32" and _KERNEL32 is not None:
        try:
            root_buf = ctypes.create_unicode_buffer(261)
            ok = _KERNEL32.GetVolumePathNameW(str(directory), root_buf, 261)
            if ok:
                sectors = ctypes.c_uint32(0)
                bps = ctypes.c_uint32(0)
                free_c = ctypes.c_uint32(0)
                total_c = ctypes.c_uint32(0)
                ok2 = _KERNEL32.GetDiskFreeSpaceW(
                    root_buf.value,
                    ctypes.byref(sectors),
                    ctypes.byref(bps),
                    ctypes.byref(free_c),
                    ctypes.byref(total_c),
                )
                unit = sectors.value * bps.value * NTFS_PUNCH_UNIT_CLUSTERS
                if ok2 and unit >= 4096:
                    return unit
        except Exception:
            pass
        return NTFS_PUNCH_UNIT_FALLBACK

    try:
        st_vfs = os.statvfs(directory)
        return max(4096, int(st_vfs.f_bsize))
    except Exception:
        return 65536


def get_allocated_bytes(path: Path) -> int:
    if sys.platform == "win32" and _KERNEL32 is not None:
        try:
            high = ctypes.c_uint32(0)
            ctypes.set_last_error(0)
            low = _KERNEL32.GetCompressedFileSizeW(str(path), ctypes.byref(high))
            if low == 0xFFFFFFFF and ctypes.get_last_error() != 0:
                return path.stat().st_size
            return (high.value << 32) | low
        except Exception:
            return path.stat().st_size
    st = path.stat()
    if hasattr(st, "st_blocks"):
        return st.st_blocks * 512
    return st.st_size


_TRUNCATE_WARNED_CODES: set[int] = set()


def truncate_now(
    fp: Any,
    new_len: int,
    old_len: Optional[int] = None,
    sparse_ready: bool = False,
    punch_unit: int = NTFS_PUNCH_UNIT_FALLBACK,
) -> None:
    fp.flush()
    if sys.platform == "win32" and _KERNEL32 is not None:
        try:
            import msvcrt

            saved_pos = fp.tell()
            handle = ctypes.c_void_p(msvcrt.get_osfhandle(fp.fileno()))

            # 1) Sparse dosyada kesilecek kuyruk aralığını önce NTFS'den anında delerek boşalt
            if sparse_ready and old_len is not None and old_len > new_len:
                punch_hole_fd(fp, new_len, old_len - new_len, punch_unit)

            # 2) SetEndOfFile ile mantıksal sonu hemen kısalt
            ctypes.set_last_error(0)
            ok_ptr = _KERNEL32.SetFilePointerEx(handle, new_len, None, _FILE_BEGIN)
            ok_eof = _KERNEL32.SetEndOfFile(handle) if ok_ptr else 0
            eof_err = ctypes.get_last_error() if not ok_eof else 0

            # 3) FileAllocationInfo (5) ile NTFS fiziksel tahsisini (AllocationSize) anında düşür
            alloc_sz = ctypes.c_int64(new_len)
            ctypes.set_last_error(0)
            ok_alloc = _KERNEL32.SetFileInformationByHandle(
                handle,
                _FILE_ALLOCATION_INFO,
                ctypes.byref(alloc_sz),
                ctypes.sizeof(alloc_sz),
            )
            alloc_err = ctypes.get_last_error() if not ok_alloc else 0

            if ok_eof or ok_alloc:
                fp.seek(min(saved_pos, new_len))
                return

            err_code = eof_err or alloc_err
            if err_code and err_code not in _TRUNCATE_WARNED_CODES:
                _TRUNCATE_WARNED_CODES.add(err_code)
                log_event(
                    f"UYARI: Windows anlık truncate başarısız (SetEndOfFile={ok_eof}/err={eof_err}, "
                    f"FileAllocationInfo={ok_alloc}/err={alloc_err}, new_len={new_len}); "
                    "standart fp.truncate() kullanılıyor."
                )
        except Exception as exc:
            if -1 not in _TRUNCATE_WARNED_CODES:
                _TRUNCATE_WARNED_CODES.add(-1)
                log_event(f"UYARI: truncate_now Win32 istisnası: {exc}")
    fp.truncate(new_len)
    fp.flush()


def mark_file_sparse(fp: Any) -> bool:
    if sys.platform != "win32":
        return True
    if _KERNEL32 is None:
        return False
    try:
        import msvcrt

        handle = ctypes.c_void_p(msvcrt.get_osfhandle(fp.fileno()))
        returned = ctypes.c_uint32(0)
        ctypes.set_last_error(0)
        ok = _KERNEL32.DeviceIoControl(
            handle,
            _FSCTL_SET_SPARSE,
            None,
            0,
            None,
            0,
            ctypes.byref(returned),
            None,
        )
        return bool(ok)
    except Exception:
        return False


def punch_hole_fd(fp: Any, offset: int, length: int, unit: int) -> tuple[int, int]:
    if length <= 0:
        return 0, offset

    align = max(4096, unit)
    aligned_start = ((offset + align - 1) // align) * align
    aligned_end = ((offset + length) // align) * align
    aligned_len = aligned_end - aligned_start
    if aligned_len <= 0:
        return 0, offset

    if sys.platform == "win32":
        if _KERNEL32 is None:
            return 0, offset
        try:
            import msvcrt

            handle = ctypes.c_void_p(msvcrt.get_osfhandle(fp.fileno()))
            zinfo = _FileZeroDataInfo(aligned_start, aligned_end)
            returned = ctypes.c_uint32(0)
            ctypes.set_last_error(0)
            ok = _KERNEL32.DeviceIoControl(
                handle,
                _FSCTL_SET_ZERO_DATA,
                ctypes.byref(zinfo),
                ctypes.sizeof(zinfo),
                None,
                0,
                ctypes.byref(returned),
                None,
            )
            if ok:
                return aligned_len, aligned_end
            err = ctypes.get_last_error()
            if err in (_WIN_ERR_INVALID_FUNCTION, _WIN_ERR_NOT_SUPPORTED):
                return 0, offset
            if err and err not in _TRUNCATE_WARNED_CODES:
                _TRUNCATE_WARNED_CODES.add(err)
                log_event(f"UYARI: NTFS hole punch başarısız (err={err}, start={aligned_start}, end={aligned_end})")
            return 0, offset
        except Exception:
            return 0, offset

    if _LIBC is not None:
        try:
            while True:
                ctypes.set_errno(0)
                res = _LIBC.fallocate(
                    fp.fileno(),
                    _FALLOC_FL_PUNCH_HOLE | _FALLOC_FL_KEEP_SIZE,
                    aligned_start,
                    aligned_len,
                )
                if res == 0:
                    return aligned_len, aligned_end
                err = ctypes.get_errno()
                if err == errno.EINTR:
                    continue
                return 0, offset
        except Exception:
            return 0, offset

    return 0, offset


def probe_hole_punch_support(directory: Path) -> tuple[bool, int]:
    unit = get_punch_unit(directory)
    probe_size = max(1024 * 1024, unit * 2)
    probe_path = directory / f".hole_punch_probe_{os.getpid()}.tmp"
    try:
        with open(probe_path, "w+b") as fp:
            fp.write(b"\x5a" * probe_size)
            fp.flush()
            os.fsync(fp.fileno())
            before = get_allocated_bytes(probe_path)
            if not mark_file_sparse(fp):
                return False, unit
            freed, _ = punch_hole_fd(fp, 0, probe_size, unit)
            fp.flush()
            after = get_allocated_bytes(probe_path)
        return (freed > 0 and after < before), unit
    except Exception:
        return False, unit
    finally:
        probe_path.unlink(missing_ok=True)


# ---------------------------------------------------------------------------
# Saved-Tail Overlay Reader (önbellekli canlı uzunluk ile yüksek hız)
# ---------------------------------------------------------------------------


class TailOverlayReader(io.RawIOBase):
    """
    Yarım kırpılmış bir ZIP (veya MultiVolumeFile) dosyasını, kaydedilmiş
    kuyruk (.yzd-tail) ile sanal olarak birleştirir. Canlı uzunluğu önbellekte
    tuttuğu için her 4 KB okumada ekstra seek() sistem çağrısı yapmaz.
    """

    def __init__(
        self,
        live_fp: Any,
        tail_start: int,
        tail_bytes: bytes,
        original_total_size: int,
    ) -> None:
        self.live_fp = live_fp
        self.tail_start = tail_start
        self.tail_bytes = tail_bytes
        self.original_total_size = original_total_size
        self._pos = 0
        self.live_fp.seek(0, io.SEEK_END)
        self._cached_live_len = self.live_fp.tell()

    def set_live_len(self, new_len: int) -> None:
        self._cached_live_len = max(0, new_len)

    def readable(self) -> bool:
        return True

    def seekable(self) -> bool:
        return True

    def tell(self) -> int:
        return self._pos

    def seek(self, offset: int, whence: int = io.SEEK_SET) -> int:
        if whence == io.SEEK_SET:
            new_pos = offset
        elif whence == io.SEEK_CUR:
            new_pos = self._pos + offset
        elif whence == io.SEEK_END:
            new_pos = self.original_total_size + offset
        else:
            raise ValueError(f"Geçersiz whence: {whence}")
        if new_pos < 0:
            raise ValueError("Negatif konum geçersiz.")
        self._pos = new_pos
        return self._pos

    def read(self, size: int = -1) -> bytes:
        if self._pos >= self.original_total_size:
            return b""
        remaining = (
            self.original_total_size - self._pos
            if (size is None or size < 0)
            else min(size, self.original_total_size - self._pos)
        )
        chunks: list[bytes] = []
        live_len = self._cached_live_len

        while remaining > 0 and self._pos < self.original_total_size:
            if self._pos >= self.tail_start:
                rel = self._pos - self.tail_start
                avail = len(self.tail_bytes) - rel
                if avail <= 0:
                    break
                take = min(remaining, avail)
                chunks.append(self.tail_bytes[rel : rel + take])
                self._pos += take
                remaining -= take
            elif self._pos < live_len:
                take = min(remaining, live_len - self._pos, self.tail_start - self._pos)
                self.live_fp.seek(self._pos)
                data = self.live_fp.read(take)
                if not data:
                    break
                chunks.append(data)
                self._pos += len(data)
                remaining -= len(data)
            else:
                gap_end = min(self.tail_start, self.original_total_size)
                take = min(remaining, gap_end - self._pos)
                if take <= 0:
                    break
                chunks.append(b"\x00" * take)
                self._pos += take
                remaining -= take
        return b"".join(chunks)

    def readinto(self, b: bytearray | memoryview) -> int:  # type: ignore[override]
        data = self.read(len(b))
        n = len(data)
        b[:n] = data
        return n


# ---------------------------------------------------------------------------
# Veri modelleri ve arşiv tarama
# ---------------------------------------------------------------------------


@dataclass
class RarEntry:
    vol_idx: int
    offset: int
    name: str
    unpacked_size: int
    is_dir: bool


@dataclass
class PreviewEntry:
    name: str
    file_size: int
    compress_size: int


@dataclass
class ArchivePlan:
    mode: str  # "single_zip", "split_zip", "multi_zip", "rar"
    parts: list[Path]
    total_archive_size: int
    total_uncompressed: Optional[int]
    file_count: Optional[int]
    largest_entry_size: Optional[int]
    is_encrypted: bool
    free_disk_space: int
    target_dir: Path
    external_tool: Optional[Path] = None
    rar_is_solid: bool = False
    rar_entries: list[RarEntry] = field(default_factory=list)
    supports_hole_punch: bool = False
    punch_unit: int = NTFS_PUNCH_UNIT_FALLBACK
    resume_journal: Optional[dict[str, Any]] = None
    preview_entries: list[PreviewEntry] = field(default_factory=list)
    compression_methods: list[int] = field(default_factory=list)
    unsupported_methods: list[int] = field(default_factory=list)


@dataclass
class ProgressEvent:
    done_files: int
    total_files: int
    extracted_bytes: int
    total_uncompressed: int
    current_archive_size: int
    initial_archive_size: int
    current_name: str


def format_bytes(num_bytes: int) -> str:
    value = float(max(0, num_bytes))
    for unit in ("B", "KB", "MB", "GB", "TB"):
        if value < 1024.0 or unit == "TB":
            return f"{value:.2f} {unit}" if unit != "B" else f"{int(value)} B"
        value /= 1024.0
    return f"{value:.2f} TB"


def format_speed(bps: float) -> str:
    if bps <= 0:
        return "0 MB/s"
    if bps >= 1024 ** 3:
        return f"{bps / (1024 ** 3):.2f} GB/s"
    if bps >= 1024 ** 2:
        return f"{bps / (1024 ** 2):.1f} MB/s"
    if bps >= 1024:
        return f"{bps / 1024:.0f} KB/s"
    return f"{bps:.0f} B/s"


def format_eta(seconds: float) -> str:
    if seconds < 0 or seconds > 99 * 3600:
        return ""
    s = max(1, int(round(seconds)))
    h, rem = divmod(s, 3600)
    m, sec = divmod(rem, 60)
    if get_language() == "tr":
        if h > 0:
            return f"~{h}sa {m:02d}dk"
        if m > 0:
            return f"~{m}dk {sec:02d}sn"
        return f"~{sec}sn"
    if h > 0:
        return f"~{h}h {m:02d}m"
    if m > 0:
        return f"~{m}m {sec:02d}s"
    return f"~{sec}s"


def _read_vint_from_fp(fp: Any) -> int:
    val = 0
    shift = 0
    while True:
        raw = fp.read(1)
        if not raw:
            raise EOFError("RAR5 vint beklenmedik şekilde bitti.")
        b = raw[0]
        val |= (b & 0x7F) << shift
        if not (b & 0x80):
            return val
        shift += 7


def _read_vint_from_bytes(buf: bytes, pos: int) -> tuple[int, int]:
    val = 0
    shift = 0
    while pos < len(buf):
        b = buf[pos]
        pos += 1
        val |= (b & 0x7F) << shift
        if not (b & 0x80):
            return val, pos
        shift += 7
    raise EOFError("RAR5 vint beklenmedik şekilde bitti.")


def _scan_rar5_volume(path: Path, vol_idx: int) -> tuple[bool, bool, list[RarEntry]]:
    is_solid = False
    is_encrypted = False
    entries: list[RarEntry] = []
    file_len = path.stat().st_size

    with open(path, "rb") as fp:
        sig = fp.read(len(RAR5_SIG))
        if sig != RAR5_SIG:
            return False, False, []

        while fp.tell() + 5 <= file_len:
            block_start = fp.tell()
            fp.read(4)
            try:
                head_size = _read_vint_from_fp(fp)
            except EOFError:
                break
            head_start = fp.tell()
            head_end = head_start + head_size
            if head_end > file_len:
                break

            header_bytes = fp.read(head_size)
            pos = 0
            try:
                head_type, pos = _read_vint_from_bytes(header_bytes, pos)
                head_flags, pos = _read_vint_from_bytes(header_bytes, pos)
                if head_flags & 0x0001:
                    _extra_size, pos = _read_vint_from_bytes(header_bytes, pos)
                data_size = 0
                if head_flags & 0x0002:
                    data_size, pos = _read_vint_from_bytes(header_bytes, pos)

                if head_type == 1:
                    arc_flags, pos = _read_vint_from_bytes(header_bytes, pos)
                    if arc_flags & 0x0004:
                        is_solid = True
                elif head_type == 2:
                    file_flags, pos = _read_vint_from_bytes(header_bytes, pos)
                    unpacked_size, pos = _read_vint_from_bytes(header_bytes, pos)
                    _attrs, pos = _read_vint_from_bytes(header_bytes, pos)
                    if file_flags & 0x0002:
                        pos += 4
                    if file_flags & 0x0004:
                        pos += 4
                    comp_info, pos = _read_vint_from_bytes(header_bytes, pos)
                    if comp_info & 0x0040:
                        is_solid = True
                    _host_os, pos = _read_vint_from_bytes(header_bytes, pos)
                    name_len, pos = _read_vint_from_bytes(header_bytes, pos)
                    name = header_bytes[pos : pos + name_len].decode("utf-8", errors="replace")
                    is_dir = bool(file_flags & 0x0001)
                    is_split_before = bool(head_flags & 0x0008)
                    if not is_split_before:
                        entries.append(
                            RarEntry(
                                vol_idx=vol_idx,
                                offset=block_start,
                                name=name,
                                unpacked_size=unpacked_size,
                                is_dir=is_dir,
                            )
                        )
                elif head_type == 4:
                    is_encrypted = True
                    break
                elif head_type == 5:
                    break
            except (EOFError, IndexError):
                break

            next_pos = head_end + data_size
            if next_pos <= block_start or next_pos > file_len:
                break
            fp.seek(next_pos)

    return is_solid, is_encrypted, entries


def _scan_rar4_volume(path: Path, vol_idx: int) -> tuple[bool, bool, list[RarEntry]]:
    is_solid = False
    is_encrypted = False
    entries: list[RarEntry] = []
    file_len = path.stat().st_size

    with open(path, "rb") as fp:
        sig = fp.read(len(RAR4_SIG))
        if sig != RAR4_SIG:
            return False, False, []

        while fp.tell() + 7 <= file_len:
            block_start = fp.tell()
            base = fp.read(7)
            if len(base) < 7:
                break
            _crc, btype, flags, hsize = struct.unpack("<HBHH", base)
            if hsize < 7 or block_start + hsize > file_len:
                break
            rest = fp.read(hsize - 7)
            add_size = 0
            if flags & 0x8000 and len(rest) >= 4:
                add_size = struct.unpack_from("<I", rest, 0)[0]

            if btype == 0x73:
                if flags & 0x0008:
                    is_solid = True
                if flags & 0x0080:
                    is_encrypted = True
                    break
            elif btype == 0x74 and len(rest) >= 25:
                (
                    pack_size,
                    unp_size,
                    _host_os,
                    _fcrc,
                    _ftime,
                    _unp_ver,
                    _method,
                    name_size,
                    _attr,
                ) = struct.unpack_from("<IIBIIBBHI", rest, 0)
                add_size = pack_size
                cursor = 25
                if flags & 0x0100 and len(rest) >= cursor + 8:
                    hi_pack, hi_unp = struct.unpack_from("<II", rest, cursor)
                    add_size |= hi_pack << 32
                    unp_size |= hi_unp << 32
                    cursor += 8
                raw_name = rest[cursor : cursor + name_size]
                if flags & 0x0200:
                    name = raw_name.split(b"\x00", 1)[0].decode("utf-8", errors="replace")
                else:
                    name = raw_name.decode("utf-8", errors="replace")
                is_dir = (flags & 0x00E0) == 0x00E0
                is_split_before = bool(flags & 0x0001)
                if flags & 0x0010:
                    is_solid = True
                if flags & 0x0004:
                    is_encrypted = True
                if not is_split_before:
                    entries.append(
                        RarEntry(
                            vol_idx=vol_idx,
                            offset=block_start,
                            name=name,
                            unpacked_size=unp_size,
                            is_dir=is_dir,
                        )
                    )
            elif btype == 0x7B:
                break

            next_pos = block_start + hsize + add_size
            if next_pos <= block_start or next_pos > file_len:
                break
            fp.seek(next_pos)

    return is_solid, is_encrypted, entries


def scan_rar_archive(parts: list[Path]) -> tuple[bool, bool, list[RarEntry]]:
    is_solid = False
    is_encrypted = False
    all_entries: list[RarEntry] = []

    for idx, part in enumerate(parts):
        if not part.exists():
            continue
        with open(part, "rb") as fp:
            head = fp.read(8)
        if head.startswith(RAR5_SIG):
            sol, enc, ents = _scan_rar5_volume(part, idx)
        elif head.startswith(RAR4_SIG):
            sol, enc, ents = _scan_rar4_volume(part, idx)
        else:
            continue
        is_solid = is_solid or sol
        is_encrypted = is_encrypted or enc
        all_entries.extend(ents)
        if is_encrypted:
            break

    return is_solid, is_encrypted, all_entries


class MultiVolumeFile(io.RawIOBase):
    def __init__(
        self,
        part_paths: list[Path],
        expected_orig_sizes: Optional[list[int]] = None,
    ) -> None:
        if not part_paths:
            raise ValueError("En az bir part dosyası gerekli.")
        self.part_paths = [p.resolve() for p in part_paths]
        self.handles: list[Optional[Any]] = []
        self.starts: list[int] = []
        self.sizes: list[int] = []
        self._sparse_marked: list[bool] = []

        offset = 0
        for idx, p in enumerate(self.part_paths):
            self.starts.append(offset)
            if p.exists():
                size = p.stat().st_size
                self.sizes.append(size)
                self.handles.append(open(p, "r+b"))
            else:
                size = 0
                self.sizes.append(0)
                self.handles.append(None)
            self._sparse_marked.append(False)
            if expected_orig_sizes and idx < len(expected_orig_sizes):
                offset += expected_orig_sizes[idx]
            else:
                offset += size

        live_total = 0
        for idx, sz in enumerate(self.sizes):
            if sz > 0:
                live_total = self.starts[idx] + sz
        self.total_size = live_total
        self._pos = 0

    def readable(self) -> bool:
        return True

    def seekable(self) -> bool:
        return True

    def writable(self) -> bool:
        return True

    def tell(self) -> int:
        return self._pos

    def seek(self, offset: int, whence: int = io.SEEK_SET) -> int:
        if whence == io.SEEK_SET:
            new_pos = offset
        elif whence == io.SEEK_CUR:
            new_pos = self._pos + offset
        elif whence == io.SEEK_END:
            new_pos = self.total_size + offset
        else:
            raise ValueError(f"Geçersiz whence: {whence}")
        if new_pos < 0:
            raise ValueError("Negatif dosya konumu desteklenmiyor.")
        self._pos = new_pos
        return self._pos

    def read(self, size: int = -1) -> bytes:
        if self._pos >= self.total_size:
            return b""
        remaining = (
            self.total_size - self._pos
            if (size is None or size < 0)
            else min(size, self.total_size - self._pos)
        )
        chunks: list[bytes] = []
        while remaining > 0 and self._pos < self.total_size:
            idx = self._find_part_index(self._pos)
            handle = self.handles[idx]
            if handle is None:
                break
            local_off = self._pos - self.starts[idx]
            avail = self.sizes[idx] - local_off
            if avail <= 0:
                break
            to_read = min(remaining, avail)
            handle.seek(local_off)
            data = handle.read(to_read)
            if not data:
                break
            chunks.append(data)
            self._pos += len(data)
            remaining -= len(data)
        return b"".join(chunks)

    def readinto(self, b: bytearray | memoryview) -> int:  # type: ignore[override]
        data = self.read(len(b))
        n = len(data)
        b[:n] = data
        return n

    def punch_hole(self, global_offset: int, length: int, unit: int) -> tuple[int, int]:
        if length <= 0:
            return 0, global_offset
        total_freed = 0
        highest_end = global_offset
        end_pos = min(global_offset + length, self.total_size)
        for idx, handle in enumerate(self.handles):
            if handle is None or self.sizes[idx] <= 0:
                continue
            part_start = self.starts[idx]
            part_end = part_start + self.sizes[idx]
            ov_start = max(global_offset, part_start)
            ov_end = min(end_pos, part_end)
            if ov_end > ov_start:
                if not self._sparse_marked[idx]:
                    self._sparse_marked[idx] = mark_file_sparse(handle)
                if self._sparse_marked[idx]:
                    freed, local_end = punch_hole_fd(
                        handle, ov_start - part_start, ov_end - ov_start, unit
                    )
                    if freed > 0:
                        total_freed += freed
                        highest_end = max(highest_end, part_start + local_end)
        return total_freed, highest_end

    def truncate(self, size: Optional[int] = None) -> int:
        target = self._pos if size is None else size
        if target < 0:
            raise ValueError("Negatif truncate boyutu geçersiz.")
        if target >= self.total_size:
            return self.total_size

        for idx in range(len(self.part_paths) - 1, -1, -1):
            part_start = self.starts[idx]
            handle = self.handles[idx]
            if part_start >= target:
                if handle is not None:
                    handle.close()
                    self.handles[idx] = None
                self.sizes[idx] = 0
                self.part_paths[idx].unlink(missing_ok=True)
            elif part_start + self.sizes[idx] > target:
                new_local = target - part_start
                if handle is not None:
                    truncate_now(handle, new_local)
                self.sizes[idx] = new_local
                break

        self.total_size = target
        if self._pos > self.total_size:
            self._pos = self.total_size
        return self.total_size

    def flush(self) -> None:
        for handle in self.handles:
            if handle is not None:
                handle.flush()

    def close(self) -> None:
        for idx, handle in enumerate(self.handles):
            if handle is not None:
                try:
                    handle.close()
                finally:
                    self.handles[idx] = None
        super().close()

    def _find_part_index(self, global_pos: int) -> int:
        for idx, start in enumerate(self.starts):
            if start <= global_pos < start + self.sizes[idx]:
                return idx
        return len(self.part_paths) - 1


def find_rar_extractor() -> Optional[Path]:
    candidates: list[str] = []
    for cmd in ("unrar", "UnRAR"):
        found = shutil.which(cmd)
        if found:
            candidates.append(found)
    candidates.extend(
        [
            r"C:\Program Files\WinRAR\UnRAR.exe",
            r"C:\Program Files (x86)\WinRAR\UnRAR.exe",
        ]
    )
    for cmd in ("7z", "7zz"):
        found = shutil.which(cmd)
        if found:
            candidates.append(found)
    candidates.extend(
        [
            r"C:\Program Files\7-Zip\7z.exe",
            r"C:\Program Files (x86)\7-Zip\7z.exe",
        ]
    )
    for raw in candidates:
        p = Path(raw)
        if p.exists() and p.is_file():
            return p
    return None


def find_rar_writer() -> Optional[Path]:
    """RAR içine dosya eklemek / silmek için WinRAR'ın Rar.exe aracını bulur."""
    candidates: list[str] = []
    for cmd in ("rar", "Rar"):
        found = shutil.which(cmd)
        if found:
            candidates.append(found)
    candidates.extend(
        [
            r"C:\Program Files\WinRAR\Rar.exe",
            r"C:\Program Files (x86)\WinRAR\Rar.exe",
        ]
    )
    for raw in candidates:
        p = Path(raw)
        if p.exists() and p.is_file():
            return p
    return None


def find_7z_extractor() -> Optional[Path]:
    """Nadir ZIP sıkıştırma yöntemleri (ör. PPMd) için yedek 7-Zip (7z.exe) aracını bulur."""
    candidates: list[str] = []
    for cmd in ("7z", "7zz"):
        found = shutil.which(cmd)
        if found:
            candidates.append(found)
    candidates.extend(
        [
            r"C:\Program Files\7-Zip\7z.exe",
            r"C:\Program Files (x86)\7-Zip\7z.exe",
        ]
    )
    for raw in candidates:
        p = Path(raw)
        if p.exists() and p.is_file():
            return p
    return None


def find_hatchzip_engine() -> Optional[Path]:
    """ZipZip.exe içine gömülü (_MEIPASS) veya yanındaki hatchzip.exe Rust motorunu bulur."""
    candidates: list[Path] = []
    meipass = getattr(sys, "_MEIPASS", None)
    if meipass:
        candidates.append(Path(meipass) / "hatchzip.exe")
        candidates.append(Path(meipass) / "hatchzip")
    app_dir = get_app_dir()
    candidates.append(app_dir / "hatchzip.exe")
    candidates.append(app_dir / "hatchzip")
    for cmd in ("hatchzip.exe", "hatchzip"):
        found = shutil.which(cmd)
        if found:
            candidates.append(Path(found))
    for p in candidates:
        if p.exists() and p.is_file():
            return p
    return None


def get_supported_zip_methods() -> set[int]:
    """Yerleşik (Python + inflate64 + zstandard) desteklenen ZIP sıkıştırma yöntem kodları."""
    supported = {zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED, zipfile.ZIP_BZIP2, zipfile.ZIP_LZMA}
    if HAS_DEFLATE64:
        supported.add(9)
    if HAS_ZSTD:
        supported.add(93)
    return supported


def format_zip_methods(methods: list[int]) -> str:
    if not methods:
        return "Bilinmiyor"
    return ", ".join(ZIP_METHOD_NAMES.get(m, f"Kod {m}") for m in sorted(set(methods)))


def discover_split_zip_parts(sample_path: Path) -> list[Path]:
    match = SPLIT_ZIP_RE.match(sample_path.name)
    if not match:
        return []
    prefix = match.group(1).lower()
    found: list[tuple[int, Path]] = []
    for item in sample_path.parent.iterdir():
        if not item.is_file():
            continue
        m = SPLIT_ZIP_RE.match(item.name)
        if m and m.group(1).lower() == prefix:
            found.append((int(m.group(2)), item))
    found.sort(key=lambda pair: pair[0])
    return [p for _, p in found]


def discover_rar_parts(sample_path: Path) -> list[Path]:
    parent = sample_path.parent
    name = sample_path.name

    m_part = PART_RAR_RE.match(name)
    if m_part:
        stem_lower = m_part.group(1).lower()
        parts: list[tuple[int, Path]] = []
        for item in parent.iterdir():
            if not item.is_file():
                continue
            m = PART_RAR_RE.match(item.name)
            if m and m.group(1).lower() == stem_lower:
                parts.append((int(m.group(2)), item))
        parts.sort(key=lambda pair: pair[0])
        return [p for _, p in parts]

    m_old = OLD_RAR_VOL_RE.match(name)
    base_lower = m_old.group(1).lower() if m_old else sample_path.stem.lower()
    result: list[Path] = []
    main_rar = [
        p
        for p in parent.iterdir()
        if p.is_file() and p.suffix.lower() == ".rar" and p.stem.lower() == base_lower
    ]
    result.extend(main_rar)

    old_vols: list[tuple[int, Path]] = []
    for item in parent.iterdir():
        if not item.is_file():
            continue
        m = OLD_RAR_VOL_RE.match(item.name)
        if m and m.group(1).lower() == base_lower:
            old_vols.append((int(m.group(2)), item))
    old_vols.sort(key=lambda pair: pair[0])
    result.extend(p for _, p in old_vols)

    return result if result else [sample_path]


def discover_nested_archives(
    root_dir: Path,
    allowed_paths: Optional[set[Path]] = None,
) -> list[list[Path]]:
    """
    HatchZip nested.rs kurallarına uygun olarak yalnızca bu işlemde çıkartılan
    alt arşivleri bulur; yanında mevcut journal/tail bulunan veya önceden
    klasörde duran ilgisiz arşivlere dokunmaz.
    """
    seen: set[Path] = set()
    groups: list[list[Path]] = []

    for item in sorted(root_dir.rglob("*")):
        if not item.is_file():
            continue
        resolved = item.resolve()
        if resolved in seen:
            continue
        if allowed_paths is not None and resolved not in allowed_paths:
            continue
        name = item.name

        if SPLIT_ZIP_RE.match(name):
            parts = [p.resolve() for p in discover_split_zip_parts(item)]
            if not parts or parts[0] in seen:
                continue
            if allowed_paths is not None and not all(p in allowed_paths for p in parts):
                continue
            if journal_path_for(parts[0]).exists() or tail_path_for(parts[0]).exists():
                continue
            seen.update(parts)
            groups.append(parts)
        elif item.suffix.lower() == ".rar" or OLD_RAR_VOL_RE.match(name):
            parts = [p.resolve() for p in discover_rar_parts(item)]
            if not parts or parts[0] in seen:
                continue
            if allowed_paths is not None and not all(p in allowed_paths for p in parts):
                continue
            if journal_path_for(parts[0]).exists() or tail_path_for(parts[0]).exists():
                continue
            seen.update(parts)
            groups.append(parts)
        elif item.suffix.lower() == ".zip":
            if journal_path_for(resolved).exists() or tail_path_for(resolved).exists():
                continue
            seen.add(resolved)
            groups.append([resolved])

    return groups


def resolve_output_dir(base_parent: Path, base_name: str) -> Path:
    clean_name = re.sub(r"[._ -]?part\d+$", "", base_name, flags=re.IGNORECASE).strip()
    if not clean_name:
        clean_name = base_name
    base_dir = base_parent / clean_name
    if not base_dir.exists():
        return base_dir
    counter = 1
    while True:
        candidate = base_parent / f"{clean_name} ({counter})"
        if not candidate.exists():
            return candidate
        counter += 1


_WIN_RESERVED_NAMES = {
    "CON", "PRN", "AUX", "NUL",
    "COM1", "COM2", "COM3", "COM4", "COM5", "COM6", "COM7", "COM8", "COM9",
    "LPT1", "LPT2", "LPT3", "LPT4", "LPT5", "LPT6", "LPT7", "LPT8", "LPT9",
    "CONIN$", "CONOUT$", "CLOCK$", "CONFIG$",
}
_WIN_ILLEGAL_CHARS = set('<>:"|?*')


def _safe_target_path(output_dir: Path, member_name: str) -> Path:
    """
    HatchZip güvenlik kontrolleri (windows.rs + nested.rs):
    - Zip-Slip (hedef klasör dışına çıkma) engeli
    - Sahte/ekilmiş .yzd-journal.json / .yzd-tail / .yzd-part dosya engeli
    - Windows yasaklı aygıt adları (CON, NUL, COM1...) ve geçersiz karakter kontrolü
    """
    normalized = member_name.replace("\\", "/")
    lower_norm = normalized.rstrip("/").lower()
    if lower_norm.endswith((JOURNAL_SUFFIX, TAIL_SUFFIX, PART_TMP_SUFFIX)):
        raise ValueError(
            f"Güvenlik uyarısı: Arşiv '{member_name}' adlı uygulama durum dosyası içeriyor."
        )

    for seg in normalized.strip("/").split("/"):
        if not seg or seg in (".", ".."):
            continue
        if sys.platform == "win32":
            stem = seg.split(".", 1)[0].rstrip(" ").upper()
            if stem in _WIN_RESERVED_NAMES:
                raise ValueError(
                    f"Windows uyumluluk hatası: '{member_name}' yasaklı aygıt adı içeriyor ({stem})."
                )
            if seg.endswith((".", " ")) or any(ch in _WIN_ILLEGAL_CHARS or ord(ch) < 32 for ch in seg):
                raise ValueError(
                    f"Windows uyumluluk hatası: '{member_name}' geçersiz dosya adı karakteri içeriyor."
                )

    # Path.resolve() Windows'ta her dosya için disk sistem çağrısı yapar (19.000 dosyada ~90 sn);
    # os.path.abspath + normpath saf bellek işlemidir ve aynı Zip-Slip güvenliğini milisaniyede sağlar.
    root_str = os.path.normpath(os.path.abspath(str(output_dir)))
    rel_clean = normalized.lstrip("/")
    target_str = os.path.normpath(os.path.join(root_str, rel_clean))
    root_prefix = root_str if root_str.endswith(os.sep) else root_str + os.sep
    if target_str != root_str and not target_str.startswith(root_prefix):
        raise ValueError(
            f"Güvenlik uyarısı: Arşivdeki '{member_name}' hedef klasör dışına çıkıyor."
        )
    return Path(target_str)


def _load_verified_tail(anchor_part: Path, journal: dict[str, Any]) -> bytes:
    tp = tail_path_for(anchor_part)
    if not tp.exists():
        raise FileNotFoundError(
            f"Kurtarma dizin dosyası eksik: {tp.name}. Yarım kalmış ZIP açılamıyor."
        )
    tail_bytes = tp.read_bytes()
    actual_crc = zlib.crc32(tail_bytes) & 0xFFFFFFFF
    expected_crc = int(journal["tail_crc"])
    if actual_crc != expected_crc:
        raise IOError(
            f"Kurtarma dizin dosyası bozulmuş ({tp.name}): CRC uyuşmuyor."
        )
    return tail_bytes


def _find_zip_tail_start(raw_fp: Any) -> int:
    """Central Directory'nin gerçek başlangıç konumunu (start_dir) bulur."""
    with zipfile.ZipFile(raw_fp, "r") as zf:
        start_dir = getattr(zf, "start_dir", None)
        if isinstance(start_dir, int) and start_dir >= 0:
            return start_dir
        raw_fp.seek(0, io.SEEK_END)
        total_len = raw_fp.tell()
        entries = zf.infolist()
        if not entries:
            return 0
        last = max(entries, key=lambda e: e.header_offset)
        data_start = _local_data_start(raw_fp, last.header_offset)
        tail_start = min(total_len, data_start + last.compress_size)
        raw_fp.seek(tail_start)
        probe = raw_fp.read(min(128, total_len - tail_start))
        idx = probe.find(b"PK\x01\x02")
        if idx >= 0:
            return tail_start + idx
        return tail_start


def build_archive_plan(
    selected_paths: list[Path],
    custom_output_root: Optional[Path] = None,
) -> ArchivePlan:
    paths = [p.resolve() for p in selected_paths if p.exists() and p.is_file()]
    if not paths:
        raise FileNotFoundError(tr("err_invalid_archive"))

    can_punch, punch_unit = probe_hole_punch_support(paths[0].parent)

    # 1) Bölünmüş .zip.001, .zip.002 ...
    if any(SPLIT_ZIP_RE.match(p.name) for p in paths):
        sample = next(p for p in paths if SPLIT_ZIP_RE.match(p.name))
        parts = discover_split_zip_parts(sample)
        anchor = parts[0]
        journal = load_journal(anchor)

        if journal is not None and journal.get("mode") == "split_zip":
            orig_parts = [anchor.parent / item["name"] for item in journal["parts"]]
            orig_sizes = [int(item["orig_size"]) for item in journal["parts"]]
            live_size = sum(p.stat().st_size for p in orig_parts if p.exists())
            if journal.get("done"):
                return ArchivePlan(
                    mode="split_zip",
                    parts=orig_parts,
                    total_archive_size=live_size,
                    total_uncompressed=0,
                    file_count=0,
                    largest_entry_size=0,
                    is_encrypted=False,
                    free_disk_space=shutil.disk_usage(anchor.parent).free,
                    target_dir=Path(journal["output_dir"]),
                    supports_hole_punch=can_punch,
                    punch_unit=punch_unit,
                    resume_journal=journal,
                )
            tail_bytes = _load_verified_tail(anchor, journal)
            orig_total = sum(orig_sizes)
            committed_len = int(journal["committed_len"])
            live_size = sum(p.stat().st_size for p in orig_parts if p.exists())

            rem_files = 0
            rem_unp = 0
            largest = 0
            preview: list[PreviewEntry] = []
            with MultiVolumeFile(orig_parts, expected_orig_sizes=orig_sizes) as mv:
                overlay = TailOverlayReader(mv, int(journal["tail_start"]), tail_bytes, orig_total)
                with zipfile.ZipFile(overlay, "r") as zf:
                    for info in zf.infolist():
                        if not info.is_dir() and info.header_offset < committed_len:
                            rem_files += 1
                            rem_unp += info.file_size
                            largest = max(largest, info.file_size)
                            preview.append(PreviewEntry(info.filename, info.file_size, info.compress_size))

            return ArchivePlan(
                mode="split_zip",
                parts=orig_parts,
                total_archive_size=live_size,
                total_uncompressed=rem_unp,
                file_count=rem_files,
                largest_entry_size=largest,
                is_encrypted=False,
                free_disk_space=shutil.disk_usage(anchor.parent).free,
                target_dir=Path(journal["output_dir"]),
                supports_hole_punch=can_punch,
                punch_unit=punch_unit,
                resume_journal=journal,
                preview_entries=preview,
            )

        total_zip_size = sum(p.stat().st_size for p in parts)
        m = SPLIT_ZIP_RE.match(parts[0].name)
        base_stem = Path(m.group(1)).stem if m else parts[0].stem

        total_uncompressed = 0
        file_count = 0
        largest = 0
        is_encrypted = False
        preview: list[PreviewEntry] = []
        methods_set: set[int] = set()
        with MultiVolumeFile(parts) as mv:
            with zipfile.ZipFile(mv, "r") as zf:
                for info in zf.infolist():
                    if info.flag_bits & 0x1:
                        is_encrypted = True
                    if not info.is_dir():
                        file_count += 1
                        total_uncompressed += info.file_size
                        largest = max(largest, info.file_size)
                        methods_set.add(info.compress_type)
                        preview.append(PreviewEntry(info.filename, info.file_size, info.compress_size))

        supported_m = get_supported_zip_methods()
        unsupported_m = sorted(m for m in methods_set if m not in supported_m)
        fallback_7z = find_7z_extractor() if unsupported_m else None
        return ArchivePlan(
            mode="split_zip",
            parts=parts,
            total_archive_size=total_zip_size,
            total_uncompressed=total_uncompressed,
            file_count=file_count,
            largest_entry_size=largest,
            is_encrypted=is_encrypted,
            free_disk_space=_free_space_for(custom_output_root or parts[0].parent),
            target_dir=resolve_output_dir(custom_output_root or parts[0].parent, base_stem),
            external_tool=fallback_7z,
            supports_hole_punch=can_punch,
            punch_unit=punch_unit,
            preview_entries=preview,
            compression_methods=sorted(methods_set),
            unsupported_methods=unsupported_m,
        )

    # 2) RAR / Çok parçalı RAR
    if any(p.suffix.lower() == ".rar" or OLD_RAR_VOL_RE.match(p.name) for p in paths):
        sample = next(
            p for p in paths if p.suffix.lower() == ".rar" or OLD_RAR_VOL_RE.match(p.name)
        )
        parts = discover_rar_parts(sample)
        anchor = parts[0]
        journal = load_journal(anchor)
        tool = find_rar_extractor()

        if journal is not None and journal.get("mode") == "rar":
            orig_parts = [anchor.parent / item["name"] for item in journal["parts"]]
            rar_is_solid, rar_is_encrypted, rar_entries = scan_rar_archive(orig_parts)
            committed_vol = int(journal.get("committed_vol", len(orig_parts)))
            committed_off = int(journal.get("committed_off", 1 << 62))
            rem_entries = [
                e for e in rar_entries
                if (e.vol_idx, e.offset) < (committed_vol, committed_off)
            ]
            non_dir = [e for e in rem_entries if not e.is_dir]
            live_size = sum(p.stat().st_size for p in orig_parts if p.exists())
            return ArchivePlan(
                mode="rar",
                parts=orig_parts,
                total_archive_size=live_size,
                total_uncompressed=sum(e.unpacked_size for e in non_dir) if non_dir else 0,
                file_count=len(non_dir),
                largest_entry_size=max((e.unpacked_size for e in non_dir), default=0),
                is_encrypted=rar_is_encrypted,
                free_disk_space=shutil.disk_usage(anchor.parent).free,
                target_dir=Path(journal["output_dir"]),
                external_tool=tool,
                rar_is_solid=rar_is_solid,
                rar_entries=rem_entries,
                supports_hole_punch=can_punch,
                punch_unit=punch_unit,
                resume_journal=journal,
                preview_entries=[PreviewEntry(e.name, e.unpacked_size, e.unpacked_size) for e in non_dir],
            )

        total_size = sum(p.stat().st_size for p in parts)
        m_part = PART_RAR_RE.match(parts[0].name)
        base_stem = m_part.group(1) if m_part else parts[0].stem
        rar_is_solid, rar_is_encrypted, rar_entries = scan_rar_archive(parts)
        non_dir = [e for e in rar_entries if not e.is_dir]
        total_unp = sum(e.unpacked_size for e in non_dir) if non_dir else None
        largest = max((e.unpacked_size for e in non_dir), default=0) if non_dir else None

        return ArchivePlan(
            mode="rar",
            parts=parts,
            total_archive_size=total_size,
            total_uncompressed=total_unp,
            file_count=len(non_dir) if non_dir else len(parts),
            largest_entry_size=largest,
            is_encrypted=rar_is_encrypted,
            free_disk_space=_free_space_for(custom_output_root or parts[0].parent),
            target_dir=resolve_output_dir(custom_output_root or parts[0].parent, base_stem),
            external_tool=tool,
            rar_is_solid=rar_is_solid,
            rar_entries=rar_entries,
            supports_hole_punch=can_punch,
            punch_unit=punch_unit,
            preview_entries=[PreviewEntry(e.name, e.unpacked_size, e.unpacked_size) for e in non_dir],
        )

    # 3) Tek veya birden fazla bağımsız .zip dosyası
    zip_paths = sorted(
        {p for p in paths if p.suffix.lower() == ".zip"},
        key=lambda p: p.name.lower(),
    )
    if not zip_paths:
        raise ValueError(tr("err_select_supported"))

    if len(zip_paths) == 1:
        anchor = zip_paths[0]
        journal = load_journal(anchor)
        if journal is not None and journal.get("mode") == "single_zip":
            live_size = anchor.stat().st_size
            if journal.get("done"):
                return ArchivePlan(
                    mode="single_zip",
                    parts=[anchor],
                    total_archive_size=live_size,
                    total_uncompressed=0,
                    file_count=0,
                    largest_entry_size=0,
                    is_encrypted=False,
                    free_disk_space=shutil.disk_usage(anchor.parent).free,
                    target_dir=Path(journal["output_dir"]),
                    supports_hole_punch=can_punch,
                    punch_unit=punch_unit,
                    resume_journal=journal,
                )
            tail_bytes = _load_verified_tail(anchor, journal)
            orig_total = int(journal["parts"][0]["orig_size"])
            committed_len = int(journal["committed_len"])
            live_size = anchor.stat().st_size

            rem_files = 0
            rem_unp = 0
            largest = 0
            preview: list[PreviewEntry] = []
            with open(anchor, "rb") as raw_fp:
                overlay = TailOverlayReader(raw_fp, int(journal["tail_start"]), tail_bytes, orig_total)
                with zipfile.ZipFile(overlay, "r") as zf:
                    for info in zf.infolist():
                        if not info.is_dir() and info.header_offset < committed_len:
                            rem_files += 1
                            rem_unp += info.file_size
                            largest = max(largest, info.file_size)
                            preview.append(PreviewEntry(info.filename, info.file_size, info.compress_size))

            return ArchivePlan(
                mode="single_zip",
                parts=[anchor],
                total_archive_size=live_size,
                total_uncompressed=rem_unp,
                file_count=rem_files,
                largest_entry_size=largest,
                is_encrypted=False,
                free_disk_space=shutil.disk_usage(anchor.parent).free,
                target_dir=Path(journal["output_dir"]),
                supports_hole_punch=can_punch,
                punch_unit=punch_unit,
                resume_journal=journal,
                preview_entries=preview,
            )

    total_zip_size = sum(p.stat().st_size for p in zip_paths)
    total_uncompressed = 0
    file_count = 0
    largest = 0
    is_encrypted = False
    resumed_target: Optional[Path] = None
    first_resume_journal: Optional[dict[str, Any]] = None
    preview: list[PreviewEntry] = []
    methods_set: set[int] = set()

    for zp in zip_paths:
        zj = load_journal(zp)
        if zj is not None and zj.get("mode") == "single_zip":
            if first_resume_journal is None:
                first_resume_journal = zj
                resumed_target = Path(zj["output_dir"])
            if zj.get("done"):
                continue
            tail_bytes = _load_verified_tail(zp, zj)
            orig_total = int(zj["parts"][0]["orig_size"])
            committed_len = int(zj["committed_len"])
            with open(zp, "rb") as raw_fp:
                overlay = TailOverlayReader(raw_fp, int(zj["tail_start"]), tail_bytes, orig_total)
                with zipfile.ZipFile(overlay, "r") as zf:
                    for info in zf.infolist():
                        if not info.is_dir() and info.header_offset < committed_len:
                            file_count += 1
                            total_uncompressed += info.file_size
                            largest = max(largest, info.file_size)
                            methods_set.add(info.compress_type)
                            preview.append(PreviewEntry(info.filename, info.file_size, info.compress_size))
        else:
            with zipfile.ZipFile(zp, "r") as zf:
                for info in zf.infolist():
                    if info.flag_bits & 0x1:
                        is_encrypted = True
                    if not info.is_dir():
                        file_count += 1
                        total_uncompressed += info.file_size
                        largest = max(largest, info.file_size)
                        methods_set.add(info.compress_type)
                        preview.append(PreviewEntry(info.filename, info.file_size, info.compress_size))

    supported_m = get_supported_zip_methods()
    unsupported_m = sorted(m for m in methods_set if m not in supported_m)
    fallback_7z = find_7z_extractor() if unsupported_m else None
    mode = "single_zip" if len(zip_paths) == 1 else "multi_zip"
    return ArchivePlan(
        mode=mode,
        parts=zip_paths,
        total_archive_size=total_zip_size,
        total_uncompressed=total_uncompressed,
        file_count=file_count,
        largest_entry_size=largest,
        is_encrypted=is_encrypted,
        free_disk_space=_free_space_for(resumed_target or custom_output_root or zip_paths[0].parent),
        target_dir=resumed_target or resolve_output_dir(custom_output_root or zip_paths[0].parent, zip_paths[0].stem),
        external_tool=fallback_7z,
        supports_hole_punch=can_punch,
        punch_unit=punch_unit,
        resume_journal=first_resume_journal if mode == "multi_zip" else None,
        preview_entries=preview,
        compression_methods=sorted(methods_set),
        unsupported_methods=unsupported_m,
    )


def _try_delete_unlocked(path: Path) -> bool:
    if not path.exists():
        return True
    try:
        path.unlink()
        return True
    except OSError:
        return False


def _build_reverse_rar_batches(entries: list[RarEntry]) -> list[list[RarEntry]]:
    ordered = sorted(entries, key=lambda e: (e.vol_idx, e.offset), reverse=True)
    batches: list[list[RarEntry]] = []
    current: list[RarEntry] = []
    current_bytes = 0

    for entry in ordered:
        if current and (
            len(current) >= RAR_BATCH_MAX_FILES
            or current_bytes + entry.unpacked_size > RAR_BATCH_MAX_BYTES
        ):
            batches.append(current)
            current = []
            current_bytes = 0
        current.append(entry)
        current_bytes += entry.unpacked_size

    if current:
        batches.append(current)
    return batches


def _extract_rar_reverse_batches(
    plan: ArchivePlan,
    target_dir: Path,
    on_progress: Optional[Callable[[ProgressEvent], None]] = None,
    cancel_event: Optional[threading.Event] = None,
    selected_members: Optional[set[str]] = None,
    password: Optional[str] = None,
) -> Path:
    tool = plan.external_tool or find_rar_extractor()
    if tool is None:
        raise RuntimeError(
            tr("err_no_rar_tool")
        )

    anchor = plan.parts[0]
    journal = plan.resume_journal
    if journal is None:
        journal = {
            "version": JOURNAL_VERSION,
            "mode": "rar",
            "parts": [{"name": p.name, "orig_size": p.stat().st_size} for p in plan.parts],
            "output_dir": str(target_dir),
            "committed_vol": len(plan.parts),
            "committed_off": 1 << 62,
            "done": False,
        }
        save_journal(anchor, journal)
    else:
        c_vol = int(journal["committed_vol"])
        c_off = int(journal["committed_off"])
        for later_idx in range(len(plan.parts) - 1, c_vol, -1):
            plan.parts[later_idx].unlink(missing_ok=True)
        if 0 <= c_vol < len(plan.parts) and plan.parts[c_vol].exists():
            if plan.parts[c_vol].stat().st_size > c_off:
                with open(plan.parts[c_vol], "r+b") as fp:
                    truncate_now(fp, c_off)

    for entry in plan.rar_entries:
        _safe_target_path(target_dir, entry.name)

    batches = _build_reverse_rar_batches(plan.rar_entries)
    total_files = sum(1 for e in plan.rar_entries if not e.is_dir)
    total_uncompressed = sum(e.unpacked_size for e in plan.rar_entries if not e.is_dir)
    part_sizes = [p.stat().st_size if p.exists() else 0 for p in plan.parts]
    initial_archive_size = sum(part_sizes)
    done_files = 0
    extracted_bytes = 0
    tool_is_7z = "7z" in tool.name.lower()
    creation_flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)

    for batch in batches:
        if cancel_event is not None and cancel_event.is_set():
            raise InterruptedError(
                tr("err_paused_resume")
            )

        lowest = min(batch, key=lambda e: (e.vol_idx, e.offset))
        start_vol = plan.parts[lowest.vol_idx]

        if on_progress is not None:
            on_progress(
                ProgressEvent(
                    done_files=done_files,
                    total_files=total_files,
                    extracted_bytes=extracted_bytes,
                    total_uncompressed=total_uncompressed,
                    current_archive_size=sum(part_sizes),
                    initial_archive_size=initial_archive_size,
                    current_name=f"Çıkartılıyor: {lowest.name}",
                )
            )

        non_dir_batch = [
            e for e in batch
            if not e.is_dir and (selected_members is None or e.name in selected_members)
        ]
        if selected_members is None:
            for d in batch:
                if d.is_dir:
                    _safe_target_path(target_dir, d.name).mkdir(parents=True, exist_ok=True)

        if non_dir_batch:
            with tempfile.NamedTemporaryFile(
                mode="w",
                encoding="utf-8",
                suffix=".txt",
                delete=False,
            ) as lf:
                list_path = Path(lf.name)
                for e in non_dir_batch:
                    lf.write(e.name + "\n")

            try:
                if tool_is_7z:
                    cmd = [
                        str(tool),
                        "x",
                        "-y",
                        f"-p{password}" if password else "-p",
                        "-scsUTF-8",
                        f"-o{target_dir}",
                        str(start_vol),
                        f"@{list_path}",
                    ]
                else:
                    cmd = [
                        str(tool),
                        "x",
                        "-o+",
                        "-y",
                        f"-p{password}" if password else "-p-",
                        "-scul",
                        str(start_vol),
                        f"@{list_path}",
                        str(target_dir) + os.sep,
                    ]

                log_event(f"RAR batch komutu: {[('-p***' if a.startswith('-p') and len(a) > 2 else a) for a in cmd]}")
                proc = subprocess.run(
                    cmd,
                    stdin=subprocess.DEVNULL,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    creationflags=creation_flags,
                )
                log_event(f"RAR batch bitti: rc={proc.returncode}")
            finally:
                list_path.unlink(missing_ok=True)

            for e in non_dir_batch:
                dest = _safe_target_path(target_dir, e.name)
                if not dest.exists() or dest.stat().st_size != e.unpacked_size:
                    err = (proc.stderr or proc.stdout or "").strip()
                    raise IOError(
                        f"RAR grubu doğrulanamadı: '{e.name}' eksik veya boyutu uyuşmuyor.\n{err}"
                    )

            done_files += len(non_dir_batch)
            extracted_bytes += sum(e.unpacked_size for e in non_dir_batch)

        journal["committed_vol"] = lowest.vol_idx
        journal["committed_off"] = lowest.offset
        save_journal(anchor, journal)

        for later_idx in range(len(plan.parts) - 1, lowest.vol_idx, -1):
            if part_sizes[later_idx] > 0:
                plan.parts[later_idx].unlink(missing_ok=True)
                part_sizes[later_idx] = 0

        if lowest.offset < part_sizes[lowest.vol_idx]:
            with open(start_vol, "r+b") as fp:
                truncate_now(fp, lowest.offset)
            part_sizes[lowest.vol_idx] = lowest.offset

        if on_progress is not None:
            on_progress(
                ProgressEvent(
                    done_files=done_files,
                    total_files=total_files,
                    extracted_bytes=extracted_bytes,
                    total_uncompressed=total_uncompressed,
                    current_archive_size=sum(part_sizes),
                    initial_archive_size=initial_archive_size,
                    current_name=lowest.name,
                )
            )

    journal["done"] = True
    save_journal(anchor, journal)
    for part in plan.parts:
        part.unlink(missing_ok=True)
    cleanup_side_files(anchor)
    return target_dir


def _extract_rar_streaming(
    plan: ArchivePlan,
    target_dir: Path,
    on_progress: Optional[Callable[[ProgressEvent], None]] = None,
    cancel_event: Optional[threading.Event] = None,
    password: Optional[str] = None,
) -> Path:
    tool = plan.external_tool or find_rar_extractor()
    if tool is None:
        raise RuntimeError(
            tr("err_no_rar_tool")
        )

    first_part = plan.parts[0]
    tool_lower = tool.name.lower()
    if "7z" in tool_lower:
        cmd = [str(tool), "x", "-y", f"-p{password}" if password else "-p", "-bb1", f"-o{target_dir}", str(first_part)]
    else:
        cmd = [str(tool), "x", "-o+", "-y", f"-p{password}" if password else "-p-", str(first_part), str(target_dir) + os.sep]

    part_sizes = [p.stat().st_size for p in plan.parts]
    part_names_lower = [p.name.lower() for p in plan.parts]
    deleted = [False] * len(plan.parts)
    initial_total = sum(part_sizes)
    remaining_bytes = initial_total
    active_part_idx = 0
    error_tail: list[str] = []

    def emit_progress(label: str) -> None:
        if on_progress is None:
            return
        deleted_count = sum(1 for d in deleted if d)
        freed = initial_total - remaining_bytes
        on_progress(
            ProgressEvent(
                done_files=deleted_count,
                total_files=len(plan.parts),
                extracted_bytes=freed,
                total_uncompressed=initial_total,
                current_archive_size=remaining_bytes,
                initial_archive_size=initial_total,
                current_name=label,
            )
        )

    def purge_finished_parts(up_to_exclusive: int) -> None:
        nonlocal remaining_bytes
        for idx in range(min(up_to_exclusive, len(plan.parts))):
            if not deleted[idx]:
                if _try_delete_unlocked(plan.parts[idx]):
                    deleted[idx] = True
                    remaining_bytes = max(0, remaining_bytes - part_sizes[idx])
                    emit_progress(f"Silindi: {plan.parts[idx].name}")

    creation_flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
    proc = subprocess.Popen(
        cmd,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        encoding="utf-8",
        errors="replace",
        bufsize=1,
        creationflags=creation_flags,
    )

    emit_progress(f"Okunuyor: {plan.parts[0].name}")

    try:
        assert proc.stdout is not None
        line_buf: list[str] = []
        while True:
            if cancel_event is not None and cancel_event.is_set():
                proc.terminate()
                try:
                    proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    proc.kill()
                raise InterruptedError(
                    tr("err_rar_paused")
                )

            ch = proc.stdout.read(1)
            if ch == "":
                break
            if ch in ("\n", "\r"):
                line = "".join(line_buf).strip()
                line_buf.clear()
                if not line:
                    continue

                error_tail.append(line)
                if len(error_tail) > 25:
                    error_tail.pop(0)

                m_vol = UNRAR_VOLUME_RE.search(line)
                if m_vol:
                    vol_name = Path(m_vol.group(1).strip()).name.lower()
                    if vol_name in part_names_lower:
                        new_idx = part_names_lower.index(vol_name)
                        if new_idx > active_part_idx:
                            active_part_idx = new_idx
                            purge_finished_parts(active_part_idx)
                        emit_progress(f"Okunuyor: {plan.parts[active_part_idx].name}")
                else:
                    if active_part_idx > 0:
                        purge_finished_parts(active_part_idx)
                    if line.lower().startswith(("extracting ", "- ")):
                        emit_progress(line[:80])
            else:
                line_buf.append(ch)

        returncode = proc.wait()
    except Exception:
        if proc.poll() is None:
            proc.kill()
        raise

    if returncode != 0:
        detail = "\n".join(error_tail[-8:]) if error_tail else "Bilinmeyen hata"
        raise RuntimeError(f"RAR çıkartma hatası (kod {returncode}):\n{detail}")

    purge_finished_parts(len(plan.parts))
    for idx, part in enumerate(plan.parts):
        if not deleted[idx]:
            part.unlink(missing_ok=True)
            deleted[idx] = True
            remaining_bytes = max(0, remaining_bytes - part_sizes[idx])
    emit_progress("Tüm RAR partları temizlendi.")
    return target_dir


def _local_data_start(raw_fp: Any, header_offset: int) -> int:
    saved = raw_fp.tell()
    try:
        raw_fp.seek(header_offset)
        hdr = raw_fp.read(30)
        if len(hdr) < 30 or hdr[:4] != b"PK\x03\x04":
            return header_offset + 30
        fname_len, extra_len = struct.unpack("<HH", hdr[26:30])
        return header_offset + 30 + fname_len + extra_len
    finally:
        raw_fp.seek(saved)


class _PosProxy:
    __slots__ = ("_pos",)

    def __init__(self, pos: int) -> None:
        self._pos = pos


class _CustomZipEntryReader:
    """
    Python stdlib zipfile'ın desteklemediği Deflate64 (method 9) ve Zstandard (method 93)
    ZIP girdilerini doğrudan akış halinde açar ve NTFS Hole Punching için _fileobj._pos sunar.
    """

    def __init__(
        self,
        raw_fp: Any,
        data_start: int,
        compress_size: int,
        method: int,
    ) -> None:
        self._raw_fp = raw_fp
        self._fileobj = _PosProxy(data_start)
        self._remaining = max(0, int(compress_size))
        self._method = method
        self._buf = bytearray()
        self._flushed = False

        if method == 9:
            if not HAS_DEFLATE64 or inflate64 is None:
                raise NotImplementedError(
                    "Bu ZIP arşivi Deflate64 (yöntem 9) sıkıştırması kullanıyor. "
                    "EXE_Olustur.bat ile yeniden derleyerek (pip install inflate64) destek ekleyebilirsiniz."
                )
            self._decompressor = inflate64.Inflater()
            self._mode = "inflate64"
        elif method == 93:
            if not HAS_ZSTD or zstandard is None:
                raise NotImplementedError(
                    "Bu ZIP arşivi Zstandard (yöntem 93) sıkıştırması kullanıyor. "
                    "EXE_Olustur.bat ile yeniden derleyerek (pip install zstandard) destek ekleyebilirsiniz."
                )
            self._decompressor = zstandard.ZstdDecompressor().decompressobj()
            self._mode = "zstd"
        else:
            mname = ZIP_METHOD_NAMES.get(method, f"Kod {method}")
            raise NotImplementedError(
                f"Desteklenmeyen ZIP sıkıştırma yöntemi: {mname} (kod {method})."
            )

    def __enter__(self) -> "_CustomZipEntryReader":
        return self

    def __exit__(self, _exc_type: Any, _exc: Any, _tb: Any) -> None:
        self.close()

    def close(self) -> None:
        self._buf.clear()

    def read(self, size: int = CHUNK_SIZE) -> bytes:
        want = CHUNK_SIZE if (size is None or size < 0) else size
        while len(self._buf) < want and self._remaining > 0:
            to_read = min(self._remaining, 256 * 1024)
            self._raw_fp.seek(self._fileobj._pos)
            raw_chunk = self._raw_fp.read(to_read)
            if not raw_chunk:
                self._remaining = 0
                break
            self._fileobj._pos += len(raw_chunk)
            self._remaining -= len(raw_chunk)
            if self._mode == "inflate64":
                out = self._decompressor.inflate(raw_chunk)
            else:
                out = self._decompressor.decompress(raw_chunk)
            if out:
                self._buf.extend(out)
            if self._mode == "inflate64" and getattr(self._decompressor, "eof", False):
                self._remaining = 0
                break

        if not self._buf and self._remaining == 0 and not self._flushed:
            self._flushed = True
            flush_fn = getattr(self._decompressor, "flush", None)
            if callable(flush_fn):
                tail = flush_fn()
                if tail:
                    self._buf.extend(tail)

        if not self._buf:
            return b""
        take = min(want, len(self._buf))
        res = bytes(self._buf[:take])
        del self._buf[:take]
        return res


def _open_zip_entry_stream(
    zf: zipfile.ZipFile,
    raw_fp: Any,
    info: zipfile.ZipInfo,
    pwd: Optional[bytes] = None,
) -> Any:
    """Standart ZIP yöntemleri için zf.open, Deflate64 (9) ve Zstd (93) için özel akış okuyucusu döner."""
    if info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED, zipfile.ZIP_BZIP2, zipfile.ZIP_LZMA):
        return zf.open(info, "r", pwd=pwd)
    data_start = _local_data_start(raw_fp, info.header_offset)
    return _CustomZipEntryReader(raw_fp, data_start, info.compress_size, info.compress_type)


def _punch_stream(raw_fp: Any, offset: int, length: int, unit: int) -> tuple[int, int]:
    if isinstance(raw_fp, MultiVolumeFile):
        return raw_fp.punch_hole(offset, length, unit)
    return punch_hole_fd(raw_fp, offset, length, unit)


def _extract_single_entry_from_file(
    archive_path: Path,
    info: zipfile.ZipInfo,
    target_dir: Path,
    cancel_event: Optional[threading.Event] = None,
) -> int:
    """
    ThreadPoolExecutor çalışanı: kendi salt-okunur dosya tutamacıyla tek bir ZIP
    girdisini (C eklentileri GIL bırakarak) doğrudan hedefe açar ve CRC32 doğrular.
    """
    if cancel_event is not None and cancel_event.is_set():
        return 0
    dest_path = _fs_path(_safe_target_path(target_dir, info.filename))
    part_tmp = _fs_path(dest_path.with_name(dest_path.name + PART_TMP_SUFFIX))
    part_tmp.unlink(missing_ok=True)

    with open(archive_path, "rb") as rf:
        data_start = _local_data_start(rf, info.header_offset)
        method = info.compress_type
        rf.seek(data_start)
        remaining = info.compress_size
        running_crc = 0
        written_size = 0

        if method == zipfile.ZIP_STORED:
            with open(part_tmp, "wb", buffering=WRITE_BUF_SIZE) as dst:
                while remaining > 0:
                    if cancel_event is not None and cancel_event.is_set():
                        dst.close()
                        part_tmp.unlink(missing_ok=True)
                        return 0
                    chunk = rf.read(min(CHUNK_SIZE, remaining))
                    if not chunk:
                        break
                    dst.write(chunk)
                    running_crc = zlib.crc32(chunk, running_crc)
                    written_size += len(chunk)
                    remaining -= len(chunk)
        elif method in (zipfile.ZIP_DEFLATED, zipfile.ZIP_BZIP2, zipfile.ZIP_LZMA, 9, 93):
            if method == zipfile.ZIP_DEFLATED:
                dec: Any = zlib.decompressobj(-15)
                dec_mode = "zlib"
            elif method == zipfile.ZIP_BZIP2:
                dec = bz2.BZ2Decompressor()
                dec_mode = "bz2"
            elif method == zipfile.ZIP_LZMA:
                lz_hdr = rf.read(4)
                if len(lz_hdr) < 4:
                    raise IOError(f"LZMA başlığı eksik: {info.filename}")
                prop_len = struct.unpack("<H", lz_hdr[2:4])[0]
                props = rf.read(prop_len)
                remaining -= (4 + prop_len)
                filters = [lzma._decode_filter_properties(lzma.FILTER_LZMA1, props)]
                dec = lzma.LZMADecompressor(format=lzma.FORMAT_RAW, filters=filters)
                dec_mode = "lzma"
            elif method == 9:
                if not HAS_DEFLATE64 or inflate64 is None:
                    raise NotImplementedError("Deflate64 (yöntem 9) için inflate64 paketi gerekli.")
                dec = inflate64.Inflater()
                dec_mode = "inflate64"
            else:
                if not HAS_ZSTD or zstandard is None:
                    raise NotImplementedError("Zstandard (yöntem 93) için zstandard paketi gerekli.")
                dec = zstandard.ZstdDecompressor().decompressobj()
                dec_mode = "zstd"

            with open(part_tmp, "wb", buffering=WRITE_BUF_SIZE) as dst:
                while remaining > 0:
                    if cancel_event is not None and cancel_event.is_set():
                        dst.close()
                        part_tmp.unlink(missing_ok=True)
                        return 0
                    raw = rf.read(min(256 * 1024, remaining))
                    if not raw:
                        break
                    remaining -= len(raw)
                    out = dec.inflate(raw) if dec_mode == "inflate64" else dec.decompress(raw)
                    if out:
                        dst.write(out)
                        running_crc = zlib.crc32(out, running_crc)
                        written_size += len(out)
                flush_fn = getattr(dec, "flush", None)
                if callable(flush_fn):
                    tail_out = flush_fn()
                    if tail_out:
                        dst.write(tail_out)
                        running_crc = zlib.crc32(tail_out, running_crc)
                        written_size += len(tail_out)
        else:
            raise NotImplementedError(f"Desteklenmeyen sıkıştırma yöntemi: {method}")

    if (running_crc & 0xFFFFFFFF) != info.CRC or written_size != info.file_size:
        part_tmp.unlink(missing_ok=True)
        raise IOError(f"CRC doğrulama hatası: {info.filename}")

    os.replace(part_tmp, dest_path)
    return written_size


def _extract_stream_in_place(
    raw_fp: Any,
    target_dir: Path,
    total_files_overall: int,
    total_uncompressed_overall: int,
    initial_archive_overall: int,
    state: dict[str, int],
    anchor_part: Optional[Path] = None,
    journal: Optional[dict[str, Any]] = None,
    tail_bytes: Optional[bytes] = None,
    enable_hole_punch: bool = False,
    punch_unit: int = NTFS_PUNCH_UNIT_FALLBACK,
    on_progress: Optional[Callable[[ProgressEvent], None]] = None,
    cancel_event: Optional[threading.Event] = None,
    selected_members: Optional[set[str]] = None,
    live_fp_ref: Optional[list[Any]] = None,
    password: Optional[str] = None,
) -> bool:
    sparse_ready = False
    if enable_hole_punch:
        if isinstance(raw_fp, MultiVolumeFile):
            sparse_ready = True
        else:
            sparse_ready = mark_file_sparse(raw_fp)

    overlay_reader: Optional[TailOverlayReader] = None
    if journal is not None and tail_bytes is not None:
        if anchor_part is not None and journal.get("restoring"):
            _recover_interrupted_restore(anchor_part, journal)
        orig_total = sum(int(item["orig_size"]) for item in journal["parts"])
        committed_len = int(journal["committed_len"])
        raw_fp.seek(0, io.SEEK_END)
        cur_live = raw_fp.tell()
        if cur_live > committed_len:
            if isinstance(raw_fp, MultiVolumeFile):
                raw_fp.truncate(committed_len)
            else:
                truncate_now(raw_fp, committed_len)
        overlay_reader = TailOverlayReader(
            raw_fp, int(journal["tail_start"]), tail_bytes, orig_total
        )
        reader_fp: Any = overlay_reader
    else:
        raw_fp.seek(0, io.SEEK_END)
        committed_len = raw_fp.tell()
        reader_fp = raw_fp

    last_ui_tick = 0.0

    with zipfile.ZipFile(reader_fp, mode="r") as zf:
        all_entries = sorted(
            zf.infolist(),
            key=lambda item: item.header_offset,
            reverse=True,
        )
        for info in all_entries:
            _safe_target_path(target_dir, info.filename)

        pending_entries = [e for e in all_entries if e.header_offset < committed_len]

        raw_fp.seek(0, io.SEEK_END)
        stream_size = raw_fp.tell()
        methods_seen = sorted({e.compress_type for e in pending_entries if not e.is_dir()})
        methods_str = ", ".join(f"{m}({ZIP_METHOD_NAMES.get(m, '?')})" for m in methods_seen)
        log_event(
            f"ZIP akışı açıldı: toplam={len(all_entries)}, bekleyen={len(pending_entries)}, "
            f"stream_size={stream_size}, committed_len={committed_len}, sparse_ready={sparse_ready}, "
            f"yöntemler=[{methods_str}]"
        )

        batch_files = 0
        batch_comp_bytes = 0
        batch_punched_bytes = 0
        last_completed_offset = stream_size
        last_alloc_check_offset = stream_size
        last_disk_log_offset = stream_size
        total_pending = len(pending_entries)

        def _reopen_single_archive_handle() -> None:
            nonlocal raw_fp, sparse_ready
            if anchor_part is None or isinstance(raw_fp, MultiVolumeFile):
                return
            try:
                raw_fp.flush()
            except Exception:
                pass
            try:
                raw_fp.close()
            except Exception:
                pass
            raw_fp = open(anchor_part, "r+b")
            if live_fp_ref is not None:
                live_fp_ref[0] = raw_fp
            if overlay_reader is not None:
                overlay_reader.live_fp = raw_fp
            else:
                zf.fp = raw_fp
            if enable_hole_punch:
                sparse_ready = mark_file_sparse(raw_fp)

        def _commit_and_truncate(cut_offset: int, label: str) -> None:
            nonlocal stream_size, batch_files, batch_comp_bytes, batch_punched_bytes
            nonlocal last_alloc_check_offset, last_disk_log_offset
            if anchor_part is not None and journal is not None:
                journal["committed_len"] = cut_offset
                save_journal(anchor_part, journal)
            disk_info_str = ""
            if 0 <= cut_offset < stream_size:
                old_stream_size = stream_size
                freed_now = max(0, (old_stream_size - cut_offset) - batch_punched_bytes)
                if isinstance(raw_fp, MultiVolumeFile):
                    raw_fp.truncate(cut_offset)
                else:
                    truncate_now(
                        raw_fp,
                        cut_offset,
                        old_len=old_stream_size,
                        sparse_ready=sparse_ready,
                        punch_unit=punch_unit,
                    )
                stream_size = cut_offset
                if overlay_reader is not None:
                    overlay_reader.set_live_len(stream_size)
                state["current_archive_size"] = max(
                    0, state["current_archive_size"] - freed_now
                )

                # Windows NTFS gerçek alan tahsisi doğrulaması:
                # Eğer açık tutamaç yüzünden NTFS kümeleri hemen serbest bırakmadıysa
                # tutamacı kapatıp yeniden açarak disk alanını ANINDA sisteme iade et.
                if (
                    anchor_part is not None
                    and not isinstance(raw_fp, MultiVolumeFile)
                    and (
                        (last_alloc_check_offset - cut_offset) >= _NTFS_RECLAIM_CHECK_STEP
                        or cut_offset == 0
                    )
                ):
                    last_alloc_check_offset = cut_offset
                    try:
                        actual_alloc = get_allocated_bytes(anchor_part)
                        if actual_alloc > cut_offset + _NTFS_RECLAIM_STUCK_THRESHOLD:
                            _reopen_single_archive_handle()
                            # Reopen sonrası gerekirse bir kez daha kesin kes
                            if anchor_part.exists() and anchor_part.stat().st_size > cut_offset:
                                truncate_now(
                                    raw_fp,
                                    cut_offset,
                                    old_len=anchor_part.stat().st_size,
                                    sparse_ready=sparse_ready,
                                    punch_unit=punch_unit,
                                )
                            after_alloc = get_allocated_bytes(anchor_part)
                            log_event(
                                f"NTFS alan iadesi (tutamaç yenilendi): offset={cut_offset}, "
                                f"önceki_tahsis={actual_alloc}, sonraki_tahsis={after_alloc}"
                            )
                            actual_alloc = after_alloc
                        if (last_disk_log_offset - cut_offset) >= 1024 * 1024 * 1024 or cut_offset == 0:
                            last_disk_log_offset = cut_offset
                            free_now = shutil.disk_usage(anchor_part.parent).free
                            disk_info_str = f", disk_tahsis={actual_alloc}, disk_bos={free_now}"
                    except Exception:
                        pass
            log_event(
                f"Grup commit & truncate ({batch_files} dosya): offset={cut_offset}, "
                f"kalan={state['current_archive_size']}{disk_info_str} ({label})"
            )
            batch_files = 0
            batch_comp_bytes = 0
            batch_punched_bytes = 0

        pwd_bytes = password.encode("utf-8") if password else None
        if pwd_bytes is not None:
            for probe_e in pending_entries:
                if not probe_e.is_dir() and (probe_e.flag_bits & 0x1):
                    try:
                        with _open_zip_entry_stream(zf, raw_fp, probe_e, pwd=pwd_bytes) as p_src:
                            p_src.read(16)
                    except RuntimeError as pwd_exc:
                        raise ValueError(tr("pwd_wrong")) from pwd_exc
                    break

        can_parallel = (
            anchor_part is not None
            and not isinstance(raw_fp, MultiVolumeFile)
            and anchor_part.exists()
            and PARALLEL_WORKERS > 1
            and pwd_bytes is None
        )
        idx_entry = 0
        while idx_entry < total_pending:
            if can_parallel:
                par_group: list[zipfile.ZipInfo] = []
                par_comp = 0
                scan_idx = idx_entry
                while scan_idx < total_pending and len(par_group) < ZIP_COMMIT_BATCH_FILES and par_comp < ZIP_COMMIT_BATCH_BYTES:
                    cand = pending_entries[scan_idx]
                    if not cand.is_dir() and cand.compress_size >= HOLE_PUNCH_MIN_ENTRY:
                        break
                    par_group.append(cand)
                    par_comp += cand.compress_size
                    scan_idx += 1

                file_jobs = [
                    e for e in par_group
                    if not e.is_dir() and (selected_members is None or e.filename in selected_members)
                ]
                if len(file_jobs) >= 8:
                    if cancel_event is not None and cancel_event.is_set():
                        if batch_files > 0:
                            _commit_and_truncate(last_completed_offset, "durduruldu")
                        return True

                    dirs_to_make: set[Path] = set()
                    for e in par_group:
                        if e.is_dir():
                            if selected_members is None:
                                dirs_to_make.add(_fs_path(_safe_target_path(target_dir, e.filename)))
                        elif selected_members is None or e.filename in selected_members:
                            dirs_to_make.add(_fs_path(_safe_target_path(target_dir, e.filename)).parent)
                    for d_path in dirs_to_make:
                        d_path.mkdir(parents=True, exist_ok=True)

                    with concurrent.futures.ThreadPoolExecutor(max_workers=PARALLEL_WORKERS) as pool:
                        futures = [
                            pool.submit(_extract_single_entry_from_file, anchor_part, e, target_dir, cancel_event)
                            for e in file_jobs
                        ]
                        for fut in concurrent.futures.as_completed(futures):
                            written_sz = fut.result()
                            if written_sz > 0 or (cancel_event is None or not cancel_event.is_set()):
                                state["done_files"] += 1
                                state["extracted_bytes"] += written_sz

                    if cancel_event is not None and cancel_event.is_set():
                        return True

                    last_e = par_group[-1]
                    batch_files += len(par_group)
                    batch_comp_bytes += par_comp
                    last_completed_offset = last_e.header_offset
                    _commit_and_truncate(last_e.header_offset, f"paralel({PARALLEL_WORKERS}x): {last_e.filename}")
                    idx_entry = scan_idx

                    now = time.monotonic()
                    if on_progress is not None and (idx_entry >= total_pending or (now - last_ui_tick) >= PROGRESS_INTERVAL_SEC):
                        last_ui_tick = now
                        on_progress(
                            ProgressEvent(
                                done_files=state["done_files"],
                                total_files=total_files_overall,
                                extracted_bytes=state["extracted_bytes"],
                                total_uncompressed=total_uncompressed_overall,
                                current_archive_size=state["current_archive_size"],
                                initial_archive_size=initial_archive_overall,
                                current_name=last_e.filename,
                            )
                        )
                    continue

            info = pending_entries[idx_entry]
            idx_entry += 1
            if cancel_event is not None and cancel_event.is_set():
                if batch_files > 0:
                    _commit_and_truncate(last_completed_offset, "durduruldu")
                return True

            punched_for_entry = 0
            if selected_members is not None:
                if info.is_dir():
                    batch_files += 1
                    batch_comp_bytes += info.compress_size
                    last_completed_offset = info.header_offset
                    is_last = (idx_entry >= total_pending)
                    if is_last or batch_files >= ZIP_COMMIT_BATCH_FILES or batch_comp_bytes >= ZIP_COMMIT_BATCH_BYTES:
                        _commit_and_truncate(info.header_offset, info.filename)
                    continue
                if info.filename not in selected_members:
                    batch_files += 1
                    batch_comp_bytes += info.compress_size
                    last_completed_offset = info.header_offset
                    is_last = (idx_entry >= total_pending)
                    if is_last or batch_files >= ZIP_COMMIT_BATCH_FILES or batch_comp_bytes >= ZIP_COMMIT_BATCH_BYTES:
                        _commit_and_truncate(info.header_offset, f"atlandı: {info.filename}")
                    continue

            dest_path = _fs_path(_safe_target_path(target_dir, info.filename))
            part_tmp = _fs_path(dest_path.with_name(dest_path.name + PART_TMP_SUFFIX))

            if info.is_dir():
                dest_path.mkdir(parents=True, exist_ok=True)
            else:
                dest_path.parent.mkdir(parents=True, exist_ok=True)
                part_tmp.unlink(missing_ok=True)
                running_crc = 0
                written_size = 0

                use_punch = (
                    sparse_ready
                    and info.compress_size >= HOLE_PUNCH_MIN_ENTRY
                )
                data_start = (
                    _local_data_start(raw_fp, info.header_offset)
                    if use_punch
                    else 0
                )
                punched_up_to = data_start

                if use_punch:
                    log_event(
                        f"Büyük girdi (hole punch): {info.filename!r} "
                        f"(comp={info.compress_size}, unp={info.file_size})"
                    )

                need_manual_crc = info.compress_type not in (
                    zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED, zipfile.ZIP_BZIP2, zipfile.ZIP_LZMA
                )
                with _open_zip_entry_stream(zf, raw_fp, info, pwd=pwd_bytes) as src, open(part_tmp, "wb", buffering=WRITE_BUF_SIZE) as dst:
                    shared_fp = getattr(src, "_fileobj", None)
                    while True:
                        if cancel_event is not None and cancel_event.is_set() and punched_for_entry == 0:
                            dst.close()
                            part_tmp.unlink(missing_ok=True)
                            if batch_files > 0:
                                _commit_and_truncate(last_completed_offset, "durduruldu")
                            return True
                        chunk = src.read(CHUNK_SIZE)
                        if not chunk:
                            break
                        dst.write(chunk)
                        if need_manual_crc:
                            running_crc = zlib.crc32(chunk, running_crc)
                        written_size += len(chunk)

                        if use_punch and shared_fp is not None:
                            read_pos = getattr(shared_fp, "_pos", 0)
                            safe_end = read_pos - HOLE_PUNCH_GUARD
                            if safe_end - punched_up_to >= HOLE_PUNCH_STEP:
                                dst.flush()
                                freed_hole, new_end = _punch_stream(
                                    raw_fp,
                                    punched_up_to,
                                    safe_end - punched_up_to,
                                    punch_unit,
                                )
                                if freed_hole > 0:
                                    punched_up_to = new_end
                                    punched_for_entry += freed_hole
                                    state["current_archive_size"] = max(
                                        0, state["current_archive_size"] - freed_hole
                                    )

                        now = time.monotonic()
                        if on_progress is not None and (now - last_ui_tick) >= PROGRESS_INTERVAL_SEC:
                            last_ui_tick = now
                            on_progress(
                                ProgressEvent(
                                    done_files=state["done_files"],
                                    total_files=total_files_overall,
                                    extracted_bytes=state["extracted_bytes"] + written_size,
                                    total_uncompressed=total_uncompressed_overall,
                                    current_archive_size=state["current_archive_size"],
                                    initial_archive_size=initial_archive_overall,
                                    current_name=info.filename,
                                )
                            )

                    dst.flush()
                    if info.file_size >= 4 * 1024 * 1024:
                        os.fsync(dst.fileno())

                computed_crc = (running_crc & 0xFFFFFFFF) if need_manual_crc else info.CRC
                if (need_manual_crc and computed_crc != info.CRC) or written_size != info.file_size:
                    part_tmp.unlink(missing_ok=True)
                    raise IOError(
                        f"Bütünlük doğrulaması başarısız: '{info.filename}' "
                        f"(beklenen CRC={info.CRC:#x}, hesaplanan={computed_crc:#x})"
                    )

                os.replace(part_tmp, dest_path)

                try:
                    dt = info.date_time
                    mtime = time.mktime(
                        (dt[0], dt[1], dt[2], dt[3], dt[4], dt[5], 0, 0, -1)
                    )
                    os.utime(dest_path, (mtime, mtime))
                except (OverflowError, OSError, ValueError):
                    pass

                state["extracted_bytes"] += written_size
                state["done_files"] += 1

            batch_files += 1
            batch_comp_bytes += info.compress_size
            batch_punched_bytes += punched_for_entry
            last_completed_offset = info.header_offset

            # Grup eşiği dolduğunda veya son girdide journal commit + truncate yap
            is_last = (idx_entry >= total_pending)
            if (
                is_last
                or batch_files >= ZIP_COMMIT_BATCH_FILES
                or batch_comp_bytes >= ZIP_COMMIT_BATCH_BYTES
                or punched_for_entry > 0
            ):
                _commit_and_truncate(info.header_offset, info.filename)

            now = time.monotonic()
            if on_progress is not None and (is_last or (now - last_ui_tick) >= PROGRESS_INTERVAL_SEC):
                last_ui_tick = now
                on_progress(
                    ProgressEvent(
                        done_files=state["done_files"],
                        total_files=total_files_overall,
                        extracted_bytes=state["extracted_bytes"],
                        total_uncompressed=total_uncompressed_overall,
                        current_archive_size=state["current_archive_size"],
                        initial_archive_size=initial_archive_overall,
                        current_name=info.filename,
                    )
                )
    return False


def _prepare_zip_journal(
    anchor: Path,
    mode: str,
    parts: list[Path],
    raw_fp: Any,
    target_dir: Path,
    existing_journal: Optional[dict[str, Any]],
    selected_members: Optional[set[str]] = None,
) -> tuple[dict[str, Any], bytes]:
    if existing_journal is not None:
        tail_bytes = _load_verified_tail(anchor, existing_journal)
        return existing_journal, tail_bytes

    tail_start = _find_zip_tail_start(raw_fp)
    raw_fp.seek(tail_start)
    tail_bytes = raw_fp.read()
    tail_crc = zlib.crc32(tail_bytes) & 0xFFFFFFFF
    tp = tail_path_for(anchor)
    atomic_write_bytes(tp, tail_bytes)
    _hide_path_windows(tp)

    part_records = [{"name": p.name, "orig_size": p.stat().st_size} for p in parts]
    orig_total = sum(int(item["orig_size"]) for item in part_records)
    journal: dict[str, Any] = {
        "version": JOURNAL_VERSION,
        "mode": mode,
        "parts": part_records,
        "output_dir": str(target_dir),
        "tail_start": tail_start,
        "tail_crc": tail_crc,
        "committed_len": orig_total,
        "done": False,
        "selective": selected_members is not None,
        "selected_members": sorted(selected_members) if selected_members is not None else None,
    }
    save_journal(anchor, journal)
    return journal, tail_bytes


def _extract_via_hatchzip_rust(
    rust_bin: Path,
    plan: ArchivePlan,
    target_dir: Path,
    on_progress: Optional[Callable[[ProgressEvent], None]] = None,
    cancel_event: Optional[threading.Event] = None,
    password: Optional[str] = None,
) -> Path:
    """
    Gömülü hatchzip.exe (Rust: rayon + zlib-rs + crc32fast) motorunu çalıştırır;
    arşiv boyutunun diskte gerçek zamanlı küçülmesini izleyerek ilerleme çubuğunu günceller.
    """
    anchor = plan.parts[0]
    initial_size = max(1, plan.total_archive_size)
    total_files = plan.file_count or 1
    total_unp = plan.total_uncompressed or initial_size
    cmd = [str(rust_bin), "extract", str(anchor), "-o", str(target_dir), "--replace"]
    creation_flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
    log_event(f"Rust Turbo Motoru başlatıldı: {' '.join(cmd)}")

    proc_env = os.environ.copy()
    if password:
        proc_env["HATCHZIP_PASSWORD"] = password
    proc = subprocess.Popen(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        encoding="utf-8",
        errors="replace",
        creationflags=creation_flags,
        env=proc_env,
    )

    try:
        while proc.poll() is None:
            if cancel_event is not None and cancel_event.is_set():
                proc.terminate()
                try:
                    proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    proc.kill()
                raise InterruptedError(
                    tr("err_paused_resume")
                )
            live_size = sum(p.stat().st_size for p in plan.parts if p.exists())
            freed = max(0, initial_size - live_size)
            est_ratio = min(0.99, freed / initial_size)
            if on_progress is not None:
                on_progress(
                    ProgressEvent(
                        done_files=int(total_files * est_ratio),
                        total_files=total_files,
                        extracted_bytes=int(total_unp * est_ratio),
                        total_uncompressed=total_unp,
                        current_archive_size=live_size,
                        initial_archive_size=initial_size,
                        current_name=f"⚡ Rust Turbo: {anchor.name}",
                    )
                )
            time.sleep(0.25)

        stdout_txt, stderr_txt = proc.communicate()
        rc = proc.returncode
    except Exception:
        if proc.poll() is None:
            proc.kill()
        raise

    if rc != 0:
        detail = (stderr_txt or stdout_txt or "").strip()
        if rc == 3:
            raise IOError(tr("err_rust_low_space", detail=detail))
        if rc == 4:
            raise IOError(tr("err_rust_corrupt", detail=detail))
        if rc == 5:
            raise ValueError(tr("err_rust_encrypted", detail=detail))
        if rc == 130:
            raise InterruptedError("İşlem durduruldu.")
        raise RuntimeError(f"Rust motoru hatası (kod {rc}):\n{detail[-600:]}")

    log_event(f"Rust Turbo Motoru başarıyla tamamlandı: {target_dir}")
    return target_dir


def execute_plan(
    plan: ArchivePlan,
    on_progress: Optional[Callable[[ProgressEvent], None]] = None,
    cancel_event: Optional[threading.Event] = None,
    extract_nested: bool = False,
    selected_members: Optional[set[str]] = None,
    use_rust_engine: bool = True,
    password: Optional[str] = None,
) -> Path:
    """
    Hazırlanan ArchivePlan'ı yürütür. extract_nested=True ise çıkartılan
    klasör içindeki alt arşivleri de (1 katman derinliğinde) sırayla dönüştürür.
    """
    if plan.is_encrypted and not password:
        raise ValueError(tr("pwd_required"))
    if plan.mode != "rar" and plan.unsupported_methods and plan.external_tool is None:
        m_str = format_zip_methods(plan.unsupported_methods)
        raise NotImplementedError(
            f"Bu ZIP arşivi desteklenmeyen sıkıştırma yöntemi içeriyor ({m_str}). "
            "Hiçbir dosya değiştirilmedi. Bilgisayara 7-Zip (7z.exe) kurarsanız otomatik açılabilir."
        )

    if selected_members is None and plan.resume_journal is not None:
        saved_sel = plan.resume_journal.get("selected_members")
        if isinstance(saved_sel, list):
            selected_members = set(saved_sel)
    log_event(
        f"execute_plan başladı: mode={plan.mode}, parts={[p.name for p in plan.parts]}, "
        f"files={plan.file_count}, selected={len(selected_members) if selected_members is not None else 'ALL'}, "
        f"nested={extract_nested}, resume={plan.resume_journal is not None}, "
        f"hole_punch={plan.supports_hole_punch} (unit={plan.punch_unit}), target={plan.target_dir}"
    )
    target_dir = plan.target_dir.resolve()
    target_dir.mkdir(parents=True, exist_ok=True)
    preexisting_files: set[Path] = (
        {p.resolve() for p in target_dir.rglob("*") if p.is_file()}
        if extract_nested
        else set()
    )

    if plan.resume_journal is not None and plan.resume_journal.get("done") and plan.mode != "multi_zip":
        for part in plan.parts:
            part.unlink(missing_ok=True)
        cleanup_side_files(plan.parts[0])
        return target_dir

    rust_bin = find_hatchzip_engine() if use_rust_engine else None
    can_use_rust = (
        rust_bin is not None
        and selected_members is None
        and plan.resume_journal is None
        and plan.mode in ("single_zip", "split_zip", "rar")
        and not (plan.mode == "rar" and plan.rar_is_solid)
    )
    if can_use_rust and rust_bin is not None:
        out = _extract_via_hatchzip_rust(
            rust_bin=rust_bin,
            plan=plan,
            target_dir=target_dir,
            on_progress=on_progress,
            cancel_event=cancel_event,
            password=password,
        )
    elif plan.mode != "rar" and plan.unsupported_methods and plan.external_tool is not None:
        log_event(
            f"Nadir ZIP yöntemi ({format_zip_methods(plan.unsupported_methods)}) algılandı; "
            f"7-Zip yedeği ({plan.external_tool.name}) ile açılıyor..."
        )
        creation_flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
        for zp in plan.parts:
            if cancel_event is not None and cancel_event.is_set():
                raise InterruptedError(tr("err_paused_untouched"))
            cmd = [str(plan.external_tool), "x", "-y", f"-p{password}" if password else "-p", f"-o{target_dir}", str(zp)]
            if selected_members is not None:
                with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", suffix=".lst", delete=False) as lf:
                    lst = Path(lf.name)
                    for nm in sorted(selected_members):
                        lf.write(nm + "\n")
                try:
                    res = subprocess.run(cmd + [f"@{lst}"], capture_output=True, text=True, creationflags=creation_flags)
                finally:
                    lst.unlink(missing_ok=True)
            else:
                res = subprocess.run(cmd, capture_output=True, text=True, creationflags=creation_flags)
            if res.returncode != 0:
                raise RuntimeError(
                    f"7-Zip çıkartma hatası (kod {res.returncode}): {res.stderr.strip() or res.stdout.strip()}"
                )
            zp.unlink(missing_ok=True)
        out = target_dir
    elif plan.mode == "rar":
        if not plan.rar_is_solid and plan.rar_entries:
            out = _extract_rar_reverse_batches(
                plan=plan,
                target_dir=target_dir,
                on_progress=on_progress,
                cancel_event=cancel_event,
                selected_members=selected_members,
                password=password,
            )
        else:
            out = _extract_rar_streaming(
                plan=plan,
                target_dir=target_dir,
                on_progress=on_progress,
                cancel_event=cancel_event,
                password=password,
            )
    else:
        if selected_members is not None and plan.preview_entries:
            total_files = sum(1 for e in plan.preview_entries if e.name in selected_members)
            total_uncompressed = sum(e.file_size for e in plan.preview_entries if e.name in selected_members)
        else:
            total_files = plan.file_count or 0
            total_uncompressed = plan.total_uncompressed or 0
        state = {
            "done_files": 0,
            "extracted_bytes": 0,
            "current_archive_size": plan.total_archive_size,
        }

        if plan.mode == "split_zip":
            anchor = plan.parts[0]
            orig_sizes = (
                [int(item["orig_size"]) for item in plan.resume_journal["parts"]]
                if plan.resume_journal is not None
                else None
            )
            with MultiVolumeFile(plan.parts, expected_orig_sizes=orig_sizes) as mv:
                journal, tail_bytes = _prepare_zip_journal(
                    anchor, "split_zip", plan.parts, mv, target_dir, plan.resume_journal, selected_members=selected_members
                )
                canceled = _extract_stream_in_place(
                    raw_fp=mv,
                    target_dir=target_dir,
                    total_files_overall=total_files,
                    total_uncompressed_overall=total_uncompressed,
                    initial_archive_overall=plan.total_archive_size,
                    state=state,
                    anchor_part=anchor,
                    journal=journal,
                    tail_bytes=tail_bytes,
                    enable_hole_punch=plan.supports_hole_punch,
                    punch_unit=plan.punch_unit,
                    on_progress=on_progress,
                    cancel_event=cancel_event,
                    selected_members=selected_members,
                    password=password,
                )
            if canceled:
                raise InterruptedError(
                    tr("err_paused_resume")
                )
            journal["done"] = True
            save_journal(anchor, journal)
            for part in plan.parts:
                part.unlink(missing_ok=True)
            cleanup_side_files(anchor)
            out = target_dir

        elif plan.mode == "single_zip":
            anchor = plan.parts[0]
            live_fp_ref: list[Any] = [open(anchor, "r+b")]
            try:
                journal, tail_bytes = _prepare_zip_journal(
                    anchor, "single_zip", [anchor], live_fp_ref[0], target_dir, plan.resume_journal, selected_members=selected_members
                )
                canceled = _extract_stream_in_place(
                    raw_fp=live_fp_ref[0],
                    target_dir=target_dir,
                    total_files_overall=total_files,
                    total_uncompressed_overall=total_uncompressed,
                    initial_archive_overall=plan.total_archive_size,
                    state=state,
                    anchor_part=anchor,
                    journal=journal,
                    tail_bytes=tail_bytes,
                    enable_hole_punch=plan.supports_hole_punch,
                    punch_unit=plan.punch_unit,
                    on_progress=on_progress,
                    cancel_event=cancel_event,
                    selected_members=selected_members,
                    live_fp_ref=live_fp_ref,
                    password=password,
                )
            finally:
                try:
                    live_fp_ref[0].close()
                except Exception:
                    pass
            if canceled:
                raise InterruptedError(
                    tr("err_paused_resume")
                )
            journal["done"] = True
            save_journal(anchor, journal)
            anchor.unlink(missing_ok=True)
            cleanup_side_files(anchor)
            out = target_dir

        else:
            for zp in plan.parts:
                if cancel_event is not None and cancel_event.is_set():
                    raise InterruptedError(
                        tr("err_paused_multi")
                    )
                existing_j = load_journal(zp)
                if existing_j is not None and existing_j.get("done"):
                    zp.unlink(missing_ok=True)
                    cleanup_side_files(zp)
                    continue
                live_fp_ref_m: list[Any] = [open(zp, "r+b")]
                try:
                    journal, tail_bytes = _prepare_zip_journal(
                        zp, "single_zip", [zp], live_fp_ref_m[0], target_dir, existing_j, selected_members=selected_members
                    )
                    canceled = _extract_stream_in_place(
                        raw_fp=live_fp_ref_m[0],
                        target_dir=target_dir,
                        total_files_overall=total_files,
                        total_uncompressed_overall=total_uncompressed,
                        initial_archive_overall=plan.total_archive_size,
                        state=state,
                        anchor_part=zp,
                        journal=journal,
                        tail_bytes=tail_bytes,
                        enable_hole_punch=plan.supports_hole_punch,
                        punch_unit=plan.punch_unit,
                        on_progress=on_progress,
                        cancel_event=cancel_event,
                        selected_members=selected_members,
                        live_fp_ref=live_fp_ref_m,
                        password=password,
                    )
                finally:
                    try:
                        live_fp_ref_m[0].close()
                    except Exception:
                        pass
                if canceled:
                    raise InterruptedError(
                        tr("err_paused_resume")
                    )
                journal["done"] = True
                save_journal(zp, journal)
                zp.unlink(missing_ok=True)
                cleanup_side_files(zp)
            out = target_dir

    # İsteğe bağlı: İç içe arşivleri 1 katman derinliğinde otomatik çıkart
    if extract_nested:
        newly_written = {
            p.resolve() for p in out.rglob("*") if p.is_file()
        } - preexisting_files
        nested_groups = discover_nested_archives(out, allowed_paths=newly_written)
        for idx, group in enumerate(nested_groups, 1):
            if cancel_event is not None and cancel_event.is_set():
                raise InterruptedError(tr("err_paused_nested"))
            try:
                sub_plan = build_archive_plan(group)
            except Exception:
                continue
            if sub_plan.is_encrypted:
                continue
            if sub_plan.mode == "rar" and sub_plan.external_tool is None:
                continue

            prefix = f"[İç arşiv {idx}/{len(nested_groups)}] "

            def _wrapped_progress(ev: ProgressEvent, pfx: str = prefix) -> None:
                if on_progress is not None:
                    on_progress(
                        ProgressEvent(
                            done_files=ev.done_files,
                            total_files=ev.total_files,
                            extracted_bytes=ev.extracted_bytes,
                            total_uncompressed=ev.total_uncompressed,
                            current_archive_size=ev.current_archive_size,
                            initial_archive_size=ev.initial_archive_size,
                            current_name=pfx + ev.current_name,
                        )
                    )

            execute_plan(
                sub_plan,
                on_progress=_wrapped_progress,
                cancel_event=cancel_event,
                extract_nested=False,  # Yalnızca 1 katman derinlik
            )

    return out



ROLLBACK_BATCH_FILES = 256
ROLLBACK_BATCH_BYTES = 64 * 1024 * 1024


def _split_central_directory_records(tail_bytes: bytes) -> list[bytes]:
    """tail_bytes içindeki tüm PK\x01\x02 Central Directory kayıtlarını sırayla ayırır."""
    start = tail_bytes.find(b"PK\x01\x02")
    if start < 0:
        return []
    records: list[bytes] = []
    pos = start
    n = len(tail_bytes)
    while pos + 46 <= n and tail_bytes[pos : pos + 4] == b"PK\x01\x02":
        fname_len, extra_len, comment_len = struct.unpack("<HHH", tail_bytes[pos + 28 : pos + 34])
        rec_len = 46 + fname_len + extra_len + comment_len
        if pos + rec_len > n:
            break
        records.append(tail_bytes[pos : pos + rec_len])
        pos += rec_len
    return records


def _build_eocd_bytes(num_entries: int, cd_size: int, cd_offset: int) -> bytes:
    """Standart EOCD (gerekiyorsa ZIP64 EOCD + Locator) baytlarını üretir."""
    need_zip64 = (
        num_entries >= 0xFFFF
        or cd_size >= 0xFFFFFFFF
        or cd_offset >= 0xFFFFFFFF
    )
    out = bytearray()
    if need_zip64:
        zip64_eocd_offset = cd_offset + cd_size
        out += struct.pack(
            "<4sQHHIIQQQQ",
            b"PK\x06\x06",
            44,
            45,
            45,
            0,
            0,
            num_entries,
            num_entries,
            cd_size,
            cd_offset,
        )
        out += struct.pack("<4sIQI", b"PK\x06\x07", 0, zip64_eocd_offset, 1)
    out += struct.pack(
        "<4sHHHHIIH",
        b"PK\x05\x06",
        0,
        0,
        min(num_entries, 0xFFFF),
        min(num_entries, 0xFFFF),
        min(cd_size, 0xFFFFFFFF),
        min(cd_offset, 0xFFFFFFFF),
        0,
    )
    return bytes(out)


def _remove_empty_dirs(root_dir: Path) -> None:
    """Boş alt klasörleri ve boşsa kök klasörü temizler."""
    if not root_dir.exists():
        return
    for dirpath, _dirnames, _filenames in os.walk(str(root_dir), topdown=False):
        try:
            os.rmdir(dirpath)
        except OSError:
            pass


def _recover_interrupted_restore(anchor: Path, journal: dict[str, Any]) -> None:
    """
    HatchZip restore.rs::recover mantığı:
    Önceki bir geri alma (restore/rollback) yarıda kesildiyse, arşivi
    güvenle committed_len boyutuna geri keser ve restoring bayrağını temizler.
    """
    if not journal.get("restoring"):
        return
    committed_len = int(journal["committed_len"])
    if anchor.exists() and anchor.stat().st_size > committed_len:
        with open(anchor, "r+b") as raw_fp:
            truncate_now(raw_fp, committed_len)
    journal["restoring"] = False
    save_journal(anchor, journal)
    log_event(f"Yarım kalmış geri alma kurtarıldı: {anchor.name} -> {committed_len} bayt")


def _hide_path_windows(path: Path) -> None:
    """Windows'ta geçici sürükleme klasörünü gizli (HIDDEN) olarak işaretler."""
    if sys.platform != "win32" or _KERNEL32 is None:
        return
    try:
        # FILE_ATTRIBUTE_HIDDEN (0x02) | FILE_ATTRIBUTE_TEMPORARY (0x100)
        _KERNEL32.SetFileAttributesW(ctypes.c_wchar_p(str(path)), ctypes.c_uint32(0x102))
    except Exception:
        pass


def _cleanup_part_tmps(root_dir: Path) -> None:
    """Hedef klasörde yarım kalmış .yzd-part geçici dosyalarını temizler."""
    if not root_dir.exists():
        return
    for p in root_dir.rglob(f"*{PART_TMP_SUFFIX}"):
        if p.is_file():
            p.unlink(missing_ok=True)


def rollback_zip_archive(
    anchor: Path,
    on_progress: Optional[Callable[[ProgressEvent], None]] = None,
) -> Path:
    """
    HatchZip restore.rs güvenlik sırasıyla yarım kalmış tekli ZIP dönüştürmesini iptal eder:
    1. Önceki yarıda kalmış geri alma varsa kurtarır (committed_len'e keser).
    2. Arşive henüz dokunulmadıysa (committed_len == orig_total) arşive hiç yazmadan temizler.
    3. Journal'a restoring=True yazar, kalan gövdeye yeni Central Directory ekler.
    4. Arşivi sıfırdan açıp kalan kayıt listesini doğrular; uyuşmazsa geri alır (veri kaybı olmaz).
    5. Çıkarılmış dosyaları 64 MB'lık güvenli gruplar halinde ZIP'e geri paketler ve
       her grup ZIP'e yazıldıktan sonra diskteki kopyasını siler.
    6. Önce journal, sonra tail dosyasını ve boş kalan hedef klasörü temizler.
    """
    journal = load_journal(anchor)
    if journal is None or journal.get("mode") != "single_zip":
        raise ValueError("Geri alınabilecek yarım kalmış bir tekli ZIP işlemi bulunamadı.")
    if journal.get("selective"):
        raise ValueError(
            "Seçici çıkartma işleminde atlanan dosyalar arşivden kırpıldığı için "
            "ZIP'e geri alma yapılamaz. Kalan seçili dosyalar için 'Devam Et' kullanabilirsiniz."
        )

    _recover_interrupted_restore(anchor, journal)

    target_dir = Path(journal["output_dir"])
    committed_len = int(journal["committed_len"])
    orig_total = int(journal["parts"][0]["orig_size"])
    tail_bytes = _load_verified_tail(anchor, journal)
    log_event(
        f"rollback_zip_archive başladı: anchor={anchor.name}, committed_len={committed_len}, "
        f"orig_total={orig_total}, target_dir={target_dir}"
    )

    _cleanup_part_tmps(target_dir)

    if committed_len >= orig_total and anchor.exists() and anchor.stat().st_size == orig_total:
        _remove_empty_dirs(target_dir)
        cleanup_side_files(anchor)
        log_event(f"rollback_zip_archive: arşiv hiç kırpılmamıştı, doğrudan temizlendi: {anchor.name}")
        return anchor

    with open(anchor, "rb") as raw_fp:
        overlay = TailOverlayReader(raw_fp, int(journal["tail_start"]), tail_bytes, orig_total)
        with zipfile.ZipFile(overlay, "r") as zf:
            infolist = zf.infolist()

    cd_records = _split_central_directory_records(tail_bytes)
    if len(cd_records) != len(infolist):
        raise IOError(
            "ZIP dizin kayıtları eşleşmedi; güvenlik nedeniyle otomatik geri alma durduruldu."
        )

    kept_records: list[bytes] = []
    kept_names: list[str] = []
    extracted_entries: list[zipfile.ZipInfo] = []
    for info, rec in zip(infolist, cd_records):
        if info.header_offset < committed_len:
            kept_records.append(rec)
            kept_names.append(info.filename)
        else:
            extracted_entries.append(info)

    journal["restoring"] = True
    save_journal(anchor, journal)

    cd_blob = b"".join(kept_records)
    eocd_blob = _build_eocd_bytes(len(kept_records), len(cd_blob), committed_len)
    with open(anchor, "r+b") as raw_fp:
        raw_fp.seek(committed_len)
        raw_fp.write(cd_blob)
        raw_fp.write(eocd_blob)
        truncate_now(raw_fp, committed_len + len(cd_blob) + len(eocd_blob))

    try:
        with zipfile.ZipFile(anchor, "r") as zf_check:
            found_names = [item.filename for item in zf_check.infolist()]
        if found_names != kept_names:
            raise IOError("Kalan ZIP kayıt listesi beklenenle uyuşmadı.")
    except Exception as verify_exc:
        _recover_interrupted_restore(anchor, journal)
        raise IOError(
            f"Geri yüklenen ZIP doğrulamadan geçemedi ({verify_exc}); değişiklik geri alındı, veri kaybı yok."
        ) from verify_exc

    total_files = sum(1 for e in extracted_entries if not e.is_dir())
    total_bytes = sum(e.file_size for e in extracted_entries if not e.is_dir())
    done_files = 0
    done_bytes = 0
    last_ui_tick = 0.0

    idx = 0
    total_entries = len(extracted_entries)
    while idx < total_entries:
        batch_deleted_paths: list[Path] = []
        batch_count = 0
        batch_bytes = 0
        with zipfile.ZipFile(anchor, mode="a", compression=zipfile.ZIP_DEFLATED, allowZip64=True) as zf_out:
            while idx < total_entries and (
                batch_count == 0
                or (batch_count < ROLLBACK_BATCH_FILES and batch_bytes < ROLLBACK_BATCH_BYTES)
            ):
                info = extracted_entries[idx]
                idx += 1
                src_path = _fs_path(_safe_target_path(target_dir, info.filename))
                comp_type = (
                    zipfile.ZIP_STORED
                    if info.compress_type == zipfile.ZIP_STORED
                    else zipfile.ZIP_DEFLATED
                )
                if info.is_dir():
                    zinfo = zipfile.ZipInfo(info.filename, date_time=info.date_time)
                    zinfo.external_attr = info.external_attr
                    zf_out.writestr(zinfo, b"")
                elif src_path.exists() and src_path.is_file():
                    zinfo = zipfile.ZipInfo(info.filename, date_time=info.date_time)
                    zinfo.compress_type = comp_type
                    zinfo.external_attr = info.external_attr
                    with open(src_path, "rb") as src_fp, zf_out.open(zinfo, "w") as dst_fp:
                        while True:
                            chunk = src_fp.read(CHUNK_SIZE)
                            if not chunk:
                                break
                            dst_fp.write(chunk)
                    batch_deleted_paths.append(src_path)
                    done_files += 1
                    done_bytes += info.file_size
                    batch_count += 1
                    batch_bytes += info.file_size

                now = time.monotonic()
                if on_progress is not None and (idx == total_entries or (now - last_ui_tick) >= PROGRESS_INTERVAL_SEC):
                    last_ui_tick = now
                    on_progress(
                        ProgressEvent(
                            done_files=done_files,
                            total_files=max(1, total_files),
                            extracted_bytes=done_bytes,
                            total_uncompressed=max(1, total_bytes),
                            current_archive_size=anchor.stat().st_size if anchor.exists() else 0,
                            initial_archive_size=orig_total,
                            current_name=tr("status_restoring_item", name=info.filename),
                        )
                    )

        for fp_del in batch_deleted_paths:
            fp_del.unlink(missing_ok=True)

    _remove_empty_dirs(target_dir)
    cleanup_side_files(anchor)
    log_event(f"rollback_zip_archive tamamlandı: {anchor} ({anchor.stat().st_size} bayt)")
    return anchor


def repack_folder_to_zip(
    folder: Path,
    dest_zip: Path,
    on_progress: Optional[Callable[[ProgressEvent], None]] = None,
) -> Path:
    """
    Tamamlanmış bir klasörü tekrar ZIP dosyasına geri paketler; her 64 MB'lık
    grup ZIP'e güvenle yazıldıktan sonra diskteki kaynak dosyaları siler.
    """
    if not folder.exists() or not folder.is_dir():
        raise FileNotFoundError(f"Geri alınacak klasör bulunamadı: {folder}")

    all_files = sorted(p for p in folder.rglob("*") if p.is_file())
    total_files = len(all_files)
    total_bytes = sum(p.stat().st_size for p in all_files)
    done_files = 0
    done_bytes = 0
    last_ui_tick = 0.0

    log_event(f"repack_folder_to_zip başladı: {folder} -> {dest_zip} ({total_files} dosya)")
    dest_zip.parent.mkdir(parents=True, exist_ok=True)
    if not dest_zip.exists():
        with zipfile.ZipFile(dest_zip, mode="w", compression=zipfile.ZIP_DEFLATED, allowZip64=True):
            pass

    idx = 0
    while idx < total_files:
        batch_deleted: list[Path] = []
        batch_count = 0
        batch_bytes = 0
        with zipfile.ZipFile(dest_zip, mode="a", compression=zipfile.ZIP_DEFLATED, allowZip64=True) as zf_out:
            while idx < total_files and (
                batch_count == 0
                or (batch_count < ROLLBACK_BATCH_FILES and batch_bytes < ROLLBACK_BATCH_BYTES)
            ):
                fp = all_files[idx]
                idx += 1
                arcname = fp.relative_to(folder).as_posix()
                fsize = fp.stat().st_size
                zf_out.write(fp, arcname=arcname)
                batch_deleted.append(fp)
                done_files += 1
                done_bytes += fsize
                batch_count += 1
                batch_bytes += fsize

                now = time.monotonic()
                if on_progress is not None and (idx == total_files or (now - last_ui_tick) >= PROGRESS_INTERVAL_SEC):
                    last_ui_tick = now
                    on_progress(
                        ProgressEvent(
                            done_files=done_files,
                            total_files=max(1, total_files),
                            extracted_bytes=done_bytes,
                            total_uncompressed=max(1, total_bytes),
                            current_archive_size=dest_zip.stat().st_size if dest_zip.exists() else 0,
                            initial_archive_size=max(1, total_bytes),
                            current_name=f"[ZIP'e geri alınıyor] {arcname}",
                        )
                    )

        for fp_del in batch_deleted:
            fp_del.unlink(missing_ok=True)

    _remove_empty_dirs(folder)
    log_event(f"repack_folder_to_zip tamamlandı: {dest_zip} ({dest_zip.stat().st_size} bayt)")
    return dest_zip

def _patch_cd_record_offset(rec: bytes, new_offset: int) -> bytes:
    """Central Directory (PK\x01\x02) kaydındaki local header offset değerini günceller (ZIP64 dahil)."""
    buf = bytearray(rec)
    old_off = struct.unpack_from("<I", buf, 42)[0]
    if old_off != 0xFFFFFFFF and new_offset < 0xFFFFFFFF:
        struct.pack_into("<I", buf, 42, new_offset)
        return bytes(buf)

    # ZIP64 extra field (header_id == 0x0001) içindeki offset alanını güncelle
    fname_len, extra_len = struct.unpack_from("<HH", buf, 28)
    extra_start = 46 + fname_len
    extra_end = extra_start + extra_len
    comp_32, unp_32 = struct.unpack_from("<II", buf, 20)
    pos = extra_start
    while pos + 4 <= extra_end:
        hid, hlen = struct.unpack_from("<HH", buf, pos)
        data_start = pos + 4
        if hid == 0x0001 and data_start + hlen <= extra_end:
            cursor = data_start
            if unp_32 == 0xFFFFFFFF:
                cursor += 8
            if comp_32 == 0xFFFFFFFF:
                cursor += 8
            if old_off == 0xFFFFFFFF and cursor + 8 <= data_start + hlen:
                struct.pack_into("<Q", buf, cursor, new_offset)
                return bytes(buf)
        pos = data_start + hlen

    if new_offset < 0xFFFFFFFF:
        struct.pack_into("<I", buf, 42, new_offset)
        return bytes(buf)
    raise OverflowError("ZIP64 offset güncellemesi için ek alan bulunamadı.")


def remove_members_from_zip_inplace(
    zip_path: Path,
    members_to_remove: set[str],
) -> bool:
    """
    Tekli .zip dosyasından belirtilen öğeleri 2 kat disk alanı harcamadan
    YERİNDE (sola kaydırarak sıkıştırma + truncate) siler.
    Arşiv tamamen boşalırsa .zip dosyasını siler ve False döner;
    kalan dosya varsa arşivi küçültüp True döner.
    """
    if not members_to_remove or not zip_path.exists():
        return zip_path.exists()

    with open(zip_path, "rb") as rf:
        tail_start = _find_zip_tail_start(rf)
        rf.seek(tail_start)
        tail_bytes = rf.read()
        rf.seek(0)
        with zipfile.ZipFile(rf, "r") as zf:
            infolist = zf.infolist()

    cd_records = _split_central_directory_records(tail_bytes)
    if len(cd_records) != len(infolist):
        raise IOError("ZIP dizin kayıtları okunamadı; yerinde silme güvenlik nedeniyle durduruldu.")

    # Her girdinin dosya içindeki [start, end) aralığını header_offset sırasına göre bul
    indexed = list(enumerate(infolist))
    by_offset = sorted(indexed, key=lambda pair: pair[1].header_offset)
    span_by_idx: dict[int, tuple[int, int]] = {}
    for pos, (orig_idx, info) in enumerate(by_offset):
        start = info.header_offset
        end = by_offset[pos + 1][1].header_offset if (pos + 1) < len(by_offset) else tail_start
        span_by_idx[orig_idx] = (start, end)

    # Kalan kayıtları belirle (boş kalan klasör kayıtlarını da ayıkla)
    kept_file_prefixes: set[str] = set()
    for info in infolist:
        if not info.is_dir() and info.filename not in members_to_remove:
            parts = info.filename.replace("\\", "/").split("/")
            for k in range(1, len(parts)):
                kept_file_prefixes.add("/".join(parts[:k]))

    kept_indices: list[int] = []
    for orig_idx, info in enumerate(infolist):
        if info.filename in members_to_remove:
            continue
        if info.is_dir():
            norm_d = info.filename.replace("\\", "/").rstrip("/")
            if norm_d not in kept_file_prefixes:
                continue
        kept_indices.append(orig_idx)

    if not kept_indices:
        zip_path.unlink(missing_ok=True)
        cleanup_side_files(zip_path)
        log_event(f"remove_members_from_zip_inplace: tüm öğeler çıkarıldı, ZIP silindi: {zip_path.name}")
        return False

    # Kalan kayıtları offset sırasına göre yerinde sola kaydır (write_pos <= read_pos garantili)
    kept_by_offset = sorted(kept_indices, key=lambda idx: infolist[idx].header_offset)
    new_offset_by_idx: dict[int, int] = {}

    with open(zip_path, "r+b") as fp:
        write_pos = 0
        for orig_idx in kept_by_offset:
            src_start, src_end = span_by_idx[orig_idx]
            length = src_end - src_start
            new_offset_by_idx[orig_idx] = write_pos
            if write_pos != src_start:
                remaining = length
                r_pos = src_start
                w_pos = write_pos
                while remaining > 0:
                    take = min(CHUNK_SIZE, remaining)
                    fp.seek(r_pos)
                    chunk = fp.read(take)
                    if not chunk:
                        break
                    fp.seek(w_pos)
                    fp.write(chunk)
                    r_pos += len(chunk)
                    w_pos += len(chunk)
                    remaining -= len(chunk)
            write_pos += length

        # Güncel Central Directory + EOCD yaz ve dosyayı kırp
        patched_records = [
            _patch_cd_record_offset(cd_records[orig_idx], new_offset_by_idx[orig_idx])
            for orig_idx in kept_indices
        ]
        cd_blob = b"".join(patched_records)
        eocd_blob = _build_eocd_bytes(len(patched_records), len(cd_blob), write_pos)
        fp.seek(write_pos)
        fp.write(cd_blob)
        fp.write(eocd_blob)
        truncate_now(fp, write_pos + len(cd_blob) + len(eocd_blob))

    log_event(
        f"remove_members_from_zip_inplace: {len(members_to_remove)} öğe silindi, "
        f"{len(kept_indices)} kayıt kaldı -> {zip_path.name} ({zip_path.stat().st_size} bayt)"
    )
    return True


def extract_members_to_dir(
    zip_path: Path,
    member_names: set[str],
    dest_dir: Path,
    strip_prefix: str = "",
) -> list[Path]:
    """
    Belirtilen ZIP öğelerini CRC32 doğrulamasıyla hedef klasöre çıkartır.
    strip_prefix verilirse (ör. sürüklenen bir alt klasörün üst yolu), hedef klasörde
    yalnızca sürüklenen öğenin kendi adı/yapısı oluşturulur.
    """
    dest_dir.mkdir(parents=True, exist_ok=True)
    written_paths: list[Path] = []
    prefix_clean = strip_prefix.replace("\\", "/").strip("/")
    prefix_slash = (prefix_clean + "/") if prefix_clean else ""

    with open(zip_path, "rb") as raw_fp, zipfile.ZipFile(raw_fp, "r") as zf:
        for info in zf.infolist():
            if info.is_dir() or info.filename not in member_names:
                continue
            rel_name = info.filename.replace("\\", "/")
            if prefix_slash and rel_name.startswith(prefix_slash):
                rel_name = rel_name[len(prefix_slash):]
            target = _fs_path(_safe_target_path(dest_dir, rel_name))
            target.parent.mkdir(parents=True, exist_ok=True)
            part_tmp = _fs_path(target.with_name(target.name + PART_TMP_SUFFIX))
            part_tmp.unlink(missing_ok=True)
            running_crc = 0
            written_size = 0
            with _open_zip_entry_stream(zf, raw_fp, info) as src_fp, open(part_tmp, "wb") as dst_fp:
                while True:
                    chunk = src_fp.read(CHUNK_SIZE)
                    if not chunk:
                        break
                    dst_fp.write(chunk)
                    running_crc = zlib.crc32(chunk, running_crc)
                    written_size += len(chunk)
            if (running_crc & 0xFFFFFFFF) != info.CRC or written_size != info.file_size:
                part_tmp.unlink(missing_ok=True)
                raise IOError(f"CRC doğrulama hatası: {info.filename}")
            os.replace(part_tmp, target)
            written_paths.append(target)

    return written_paths

def add_paths_to_zip_inplace(
    zip_path: Path,
    source_paths: list[Path],
    target_prefix: str = "",
    delete_source: bool = True,
) -> int:
    """
    Dışarıdan sürüklenen dosya veya klasörleri 64 MB'lık güvenli gruplar halinde
    ZIP içine ekler; delete_source=True ise her grup ZIP'e güvenle yazıldıktan
    sonra kaynaktaki dosyaları/boş klasörleri siler (yerinde taşıma).
    Aynı adlı eski bir girdi varsa önce yerinde silinerek güncellenir.
    """
    prefix_clean = target_prefix.replace("\\", "/").strip("/")
    prefix_slash = (prefix_clean + "/") if prefix_clean else ""

    items_to_add: list[tuple[Path, str]] = []
    source_dirs: list[Path] = []
    for sp in source_paths:
        sp_res = sp.resolve()
        if not sp_res.exists() or sp_res == zip_path.resolve():
            continue
        if sp_res.is_file():
            items_to_add.append((sp_res, prefix_slash + sp_res.name))
        elif sp_res.is_dir():
            source_dirs.append(sp_res)
            for child in sorted(sp_res.rglob("*")):
                if child.is_file():
                    rel = child.relative_to(sp_res.parent).as_posix()
                    items_to_add.append((child, prefix_slash + rel))

    if not items_to_add:
        return 0

    # Aynı arcname ile çakışan eski girdiler varsa önce ZIP'ten yerinde kaldır
    new_names = {arcname for _, arcname in items_to_add}
    if zip_path.exists():
        with zipfile.ZipFile(zip_path, "r") as zf:
            existing = {info.filename for info in zf.infolist()}
        overlap = existing & new_names
        if overlap:
            remove_members_from_zip_inplace(zip_path, overlap)

    if not zip_path.exists():
        with zipfile.ZipFile(zip_path, "w", compression=zipfile.ZIP_DEFLATED, allowZip64=True):
            pass

    added_count = 0
    idx = 0
    total = len(items_to_add)
    while idx < total:
        batch_files_del: list[Path] = []
        batch_cnt = 0
        batch_bytes = 0
        with zipfile.ZipFile(zip_path, "a", compression=zipfile.ZIP_DEFLATED, allowZip64=True) as zf_out:
            while idx < total and (
                batch_cnt == 0
                or (batch_cnt < ROLLBACK_BATCH_FILES and batch_bytes < ROLLBACK_BATCH_BYTES)
            ):
                fp, arcname = items_to_add[idx]
                idx += 1
                fsize = fp.stat().st_size
                zf_out.write(fp, arcname=arcname)
                batch_files_del.append(fp)
                added_count += 1
                batch_cnt += 1
                batch_bytes += fsize

        if delete_source:
            for fp_del in batch_files_del:
                fp_del.unlink(missing_ok=True)

    if delete_source:
        for sd in source_dirs:
            _remove_empty_dirs(sd)

    log_event(
        f"add_paths_to_zip_inplace: {added_count} dosya eklendi (delete_source={delete_source}) -> {zip_path.name}"
    )
    return added_count


def extract_rar_members_to_dir(
    rar_path: Path,
    member_names: set[str],
    dest_dir: Path,
    strip_prefix: str = "",
) -> list[Path]:
    """RAR içinden seçili öğeleri UnRAR/7z ile hedef klasöre çıkartır."""
    tool = find_rar_extractor()
    if tool is None:
        raise RuntimeError(tr("err_no_rar_tool"))
    dest_dir.mkdir(parents=True, exist_ok=True)
    tool_is_7z = "7z" in tool.name.lower()
    creation_flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)

    tmp_extract = dest_dir / f".yzd_rar_tmp_{os.getpid()}_{int(time.time() * 1000)}"
    tmp_extract.mkdir(parents=True, exist_ok=True)
    try:
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", suffix=".lst", delete=False) as lf:
            list_path = Path(lf.name)
            for name in sorted(member_names):
                lf.write(name + "\n")
        try:
            if tool_is_7z:
                cmd = [str(tool), "x", "-y", f"-o{tmp_extract}", str(rar_path), f"@{list_path}"]
            else:
                cmd = [str(tool), "x", "-o+", "-y", "-idq", str(rar_path), f"@{list_path}", str(tmp_extract) + os.sep]
            res = subprocess.run(cmd, capture_output=True, text=True, creationflags=creation_flags)
            if res.returncode != 0:
                raise RuntimeError(res.stderr.strip() or res.stdout.strip() or f"RAR çıkartma hatası ({res.returncode})")
        finally:
            list_path.unlink(missing_ok=True)

        prefix_clean = strip_prefix.replace("\\", "/").strip("/")
        prefix_slash = (prefix_clean + "/") if prefix_clean else ""
        written: list[Path] = []
        for f in sorted(tmp_extract.rglob("*")):
            if not f.is_file():
                continue
            rel = f.relative_to(tmp_extract).as_posix()
            if prefix_slash and rel.startswith(prefix_slash):
                rel = rel[len(prefix_slash):]
            target = _fs_path(_safe_target_path(dest_dir, rel))
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.move(str(f), str(target))
            written.append(target)
        return written
    finally:
        shutil.rmtree(tmp_extract, ignore_errors=True)


def remove_members_from_rar(rar_path: Path, members_to_remove: set[str]) -> bool:
    """WinRAR (Rar.exe) kullanarak belirtilen öğeleri .rar arşivinden siler."""
    rar_bin = find_rar_writer()
    if rar_bin is None:
        raise RuntimeError(
            tr("err_no_winrar_delete")
        )
    creation_flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", suffix=".lst", delete=False) as lf:
        list_path = Path(lf.name)
        for name in sorted(members_to_remove):
            lf.write(name + "\n")
    try:
        cmd = [str(rar_bin), "d", "-y", "-idq", str(rar_path), f"@{list_path}"]
        res = subprocess.run(cmd, capture_output=True, text=True, creationflags=creation_flags)
        if res.returncode != 0:
            raise RuntimeError(res.stderr.strip() or res.stdout.strip() or f"Rar.exe silme hatası ({res.returncode})")
    finally:
        list_path.unlink(missing_ok=True)
    return rar_path.exists()


def add_paths_to_rar(
    rar_path: Path,
    source_paths: list[Path],
    target_prefix: str = "",
    delete_source: bool = True,
) -> int:
    """WinRAR (Rar.exe) kullanarak dosya/klasörleri .rar arşivine ekler veya taşır."""
    rar_bin = find_rar_writer()
    if rar_bin is None:
        raise RuntimeError(
            tr("err_no_winrar_add")
        )
    valid = [p.resolve() for p in source_paths if p.exists() and p.resolve() != rar_path.resolve()]
    if not valid:
        return 0
    creation_flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
    mode_flag = "m" if delete_source else "a"
    prefix_clean = target_prefix.replace("\\", "/").strip("/")
    cmd = [str(rar_bin), mode_flag, "-ep1", "-r", "-y", "-idq"]
    if prefix_clean:
        cmd.append(f"-ap{prefix_clean}")
    cmd.append(str(rar_path))
    cmd.extend(str(p) for p in valid)
    res = subprocess.run(cmd, capture_output=True, text=True, creationflags=creation_flags)
    if res.returncode != 0:
        raise RuntimeError(res.stderr.strip() or res.stdout.strip() or f"Rar.exe ekleme hatası ({res.returncode})")
    return len(valid)


THEMES: dict[str, dict[str, str]] = {
    "dark": {
        "bg": "#111216",
        "card": "#1a1c23",
        "card_border": "#2a2d37",
        "drop_bg": "#15171e",
        "drop_hover": "#1b1f2a",
        "drop_border": "#363b49",
        "drop_active": "#3b82f6",
        "fg": "#f4f4f5",
        "fg_muted": "#a1a1aa",
        "accent": "#3b82f6",
        "accent_hover": "#2563eb",
        "accent_fg": "#ffffff",
        "accent_soft": "#1e293b",
        "accent_soft_hover": "#273549",
        "accent_soft_fg": "#93c5fd",
        "success": "#10b981",
        "success_hover": "#059669",
        "danger": "#ef4444",
        "danger_hover": "#dc2626",
        "danger_soft": "#2c1618",
        "danger_soft_hover": "#3f1d20",
        "danger_fg": "#fca5a5",
        "btn_bg": "#252833",
        "btn_fg": "#e4e4e7",
        "btn_hover": "#323646",
        "disabled_bg": "#1e2028",
        "disabled_fg": "#71717a",
        "entry_bg": "#111216",
        "entry_fg": "#f4f4f5",
        "tree_bg": "#181a21",
        "tree_fg": "#f4f4f5",
        "tree_head_bg": "#111216",
        "tree_head_fg": "#d4d4d8",
        "tree_sel": "#2563eb",
        "trough": "#252833",
        "link": "#60a5fa",
        "toggle_label": "☀  Açık Mod",
    },
    "light": {
        "bg": "#f4f5f7",
        "card": "#ffffff",
        "card_border": "#e4e4e7",
        "drop_bg": "#ffffff",
        "drop_hover": "#f8fafc",
        "drop_border": "#cbd5e1",
        "drop_active": "#2563eb",
        "fg": "#18181b",
        "fg_muted": "#52525b",
        "accent": "#2563eb",
        "accent_hover": "#1d4ed8",
        "accent_fg": "#ffffff",
        "accent_soft": "#eff6ff",
        "accent_soft_hover": "#dbeafe",
        "accent_soft_fg": "#1d4ed8",
        "success": "#16a34a",
        "success_hover": "#15803d",
        "danger": "#dc2626",
        "danger_hover": "#b91c1c",
        "danger_soft": "#fef2f2",
        "danger_soft_hover": "#fee2e2",
        "danger_fg": "#b91c1c",
        "btn_bg": "#e4e4e7",
        "btn_fg": "#18181b",
        "btn_hover": "#d4d4d8",
        "disabled_bg": "#eceef2",
        "disabled_fg": "#9ca3af",
        "entry_bg": "#ffffff",
        "entry_fg": "#18181b",
        "tree_bg": "#ffffff",
        "tree_fg": "#18181b",
        "tree_head_bg": "#f4f5f7",
        "tree_head_fg": "#3f3f46",
        "tree_sel": "#2563eb",
        "trough": "#e4e4e7",
        "link": "#2563eb",
        "toggle_label": "☾  Koyu Mod",
    },
}


def _enable_windows_hidpi() -> None:
    """Windows'ta bulanık yazı tipini önlemek için High-DPI modunu açar."""
    if sys.platform != "win32":
        return
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        try:
            ctypes.windll.user32.SetProcessDPIAware()
        except Exception:
            pass


def _apply_win_titlebar_theme(window: Any, dark: bool) -> None:
    """Windows 10/11 başlık çubuğunu koyu/açık temaya uyarlar ve beyaz kalma hatasını önler."""
    if sys.platform != "win32":
        return

    def _apply_now() -> None:
        try:
            window.update_idletasks()
            # GA_ROOT (2) hem ana pencere (Tk) hem alt pencere (Toplevel) için kesin çerçeve HWND'sini verir
            hwnd = ctypes.windll.user32.GetAncestor(ctypes.c_void_p(window.winfo_id()), 2)
            if not hwnd:
                hwnd = ctypes.windll.user32.GetParent(ctypes.c_void_p(window.winfo_id())) or window.winfo_id()
            val = ctypes.c_int(1 if dark else 0)
            for attr in (20, 19):  # DWMWA_USE_IMMERSIVE_DARK_MODE
                ctypes.windll.dwmapi.DwmSetWindowAttribute(
                    ctypes.c_void_p(hwnd),
                    ctypes.c_uint(attr),
                    ctypes.byref(val),
                    ctypes.sizeof(val),
                )
            # Windows 11 için birebir başlık çubuğu rengi (COLORREF = 0x00BBGGRR)
            caption_color = ctypes.c_uint(0x00161211 if dark else 0x00F7F5F4)
            ctypes.windll.dwmapi.DwmSetWindowAttribute(
                ctypes.c_void_p(hwnd),
                ctypes.c_uint(35),  # DWMWA_CAPTION_COLOR
                ctypes.byref(caption_color),
                ctypes.sizeof(caption_color),
            )
            # Windows 10'da başlık çubuğunun beyaz kalmasını önlemek için çerçeveyi yeniden çizdir
            SWP_NOSIZE = 0x0001
            SWP_NOMOVE = 0x0002
            SWP_NOZORDER = 0x0004
            SWP_FRAMECHANGED = 0x0020
            ctypes.windll.user32.SetWindowPos(
                ctypes.c_void_p(hwnd),
                None, 0, 0, 0, 0,
                SWP_NOMOVE | SWP_NOSIZE | SWP_NOZORDER | SWP_FRAMECHANGED,
            )
            WM_NCACTIVATE = 0x0086
            ctypes.windll.user32.SendMessageW(ctypes.c_void_p(hwnd), WM_NCACTIVATE, 0, 0)
            ctypes.windll.user32.SendMessageW(ctypes.c_void_p(hwnd), WM_NCACTIVATE, 1, 0)
        except Exception:
            pass

    _apply_now()
    try:
        window.after(30, _apply_now)
        window.after(120, _apply_now)
    except Exception:
        pass


def find_app_icon_path() -> Optional[Path]:
    """Gömülü veya uygulama klasöründeki zipzip.ico dosyasını bulur."""
    candidates: list[Path] = []
    meipass = getattr(sys, "_MEIPASS", None)
    if meipass:
        candidates.append(Path(meipass) / "zipzip.ico")
    candidates.append(get_app_dir() / "zipzip.ico")
    try:
        candidates.append(Path(__file__).resolve().parent / "zipzip.ico")
    except Exception:
        pass
    for c in candidates:
        if c.is_file():
            return c
    return None


def _set_modern_app_icon(window: Any) -> None:
    """Varsayılan Tk tüy simgesi yerine sade modern mavi arşiv simgesi atar."""
    ico = find_app_icon_path()
    if ico is not None and sys.platform == "win32":
        try:
            window.iconbitmap(default=str(ico))
            return
        except Exception:
            pass
    try:
        img = tk.PhotoImage(width=32, height=32)
        # Mavi yuvarlatılmış arka plan + beyaz arşiv şeridi
        img.put("#2563eb", to=(2, 2, 30, 30))
        img.put("#3b82f6", to=(4, 4, 28, 12))
        img.put("#ffffff", to=(13, 6, 19, 26))
        img.put("#2563eb", to=(15, 9, 17, 11))
        img.put("#2563eb", to=(15, 13, 17, 15))
        img.put("#2563eb", to=(15, 17, 17, 19))
        img.put("#93c5fd", to=(13, 21, 19, 25))
        window.iconphoto(True, img)
        window._app_icon_ref = img
    except Exception:
        pass


def _draw_round_rect(canvas: Any, x1: int, y1: int, x2: int, y2: int, r: int, **kwargs: Any) -> int:
    """Canvas üzerinde yumuşak yuvarlatılmış dikdörtgen çizer."""
    r = max(1, min(r, (x2 - x1) // 2, (y2 - y1) // 2))
    points = [
        x1 + r, y1,
        x2 - r, y1,
        x2, y1, x2, y1 + r,
        x2, y2 - r,
        x2, y2, x2 - r, y2,
        x1 + r, y2,
        x1, y2, x1, y2 - r,
        x1, y1 + r,
        x1, y1,
    ]
    return canvas.create_polygon(points, smooth=True, **kwargs)


class RoundedButton(tk.Canvas if HAS_TK and tk is not None else object):
    """Modern yuvarlatılmış köşeli, hover efektli ve yüksek kontrastlı özel düğme."""

    def __init__(
        self,
        parent: Any,
        text: str,
        command: Callable[[], None],
        height: int = 36,
        radius: int = 9,
        font: tuple[Any, ...] = ("Segoe UI", 9, "bold"),
        padx: int = 16,
        state: str = "normal",
    ) -> None:
        super().__init__(parent, height=height, highlightthickness=0, bd=0)
        self._text = text
        self._command = command
        self._height = height
        self._radius = radius
        self._font = font
        self._padx = padx
        self._state = state
        self._hover = False

        self._parent_bg = "#111216"
        self._bg = "#3b82f6"
        self._hover_bg = "#2563eb"
        self._fg = "#ffffff"
        self._disabled_bg = "#1e2028"
        self._disabled_fg = "#71717a"
        self._border = ""

        self._recalc_width()
        self.bind("<Enter>", self._on_enter)
        self.bind("<Leave>", self._on_leave)
        self.bind("<ButtonRelease-1>", self._on_click)
        self.bind("<Configure>", lambda _e: self._redraw())
        self._redraw()

    def _recalc_width(self) -> None:
        # Metin genişliğine göre temiz buton genişliği hesapla
        est = max(72, int(len(self._text) * 7.6) + self._padx * 2)
        super().configure(width=est)

    def set_colors(
        self,
        parent_bg: str,
        bg: str,
        hover_bg: str,
        fg: str,
        disabled_bg: str,
        disabled_fg: str,
        border: str = "",
    ) -> None:
        self._parent_bg = parent_bg
        self._bg = bg
        self._hover_bg = hover_bg
        self._fg = fg
        self._disabled_bg = disabled_bg
        self._disabled_fg = disabled_fg
        self._border = border
        super().configure(bg=parent_bg)
        self._redraw()

    def config(self, **kwargs: Any) -> None:  # type: ignore[override]
        if "text" in kwargs:
            self._text = str(kwargs.pop("text"))
            self._recalc_width()
        if "state" in kwargs:
            self._state = str(kwargs.pop("state"))
            if self._state == "disabled":
                self._hover = False
        if kwargs:
            super().configure(**kwargs)
        self._redraw()

    configure = config

    def _on_enter(self, _e: Any) -> None:
        if self._state != "disabled":
            self._hover = True
            self._redraw()

    def _on_leave(self, _e: Any) -> None:
        if self._hover:
            self._hover = False
            self._redraw()

    def _on_click(self, _e: Any) -> None:
        if self._state != "disabled" and self._command is not None:
            self._command()

    def _redraw(self) -> None:
        self.delete("all")
        w = max(int(self.winfo_width()), int(self.cget("width")))
        h = self._height
        if self._state == "disabled":
            fill = self._disabled_bg
            fg = self._disabled_fg
            outline = self._border
            super().configure(cursor="arrow")
        else:
            fill = self._hover_bg if self._hover else self._bg
            fg = self._fg
            outline = self._border
            super().configure(cursor="hand2")
        _draw_round_rect(
            self, 1, 1, w - 1, h - 1, self._radius,
            fill=fill, outline=outline if outline else fill, width=1,
        )
        self.create_text(w // 2, h // 2, text=self._text, fill=fg, font=self._font)


def move_members_inside_zip(
    zip_path: Path,
    members: set[str],
    source_parent_prefix: str,
    target_folder_prefix: str,
) -> int:
    """
    Aynı ZIP arşivi içinde seçili dosya/klasörleri başka bir alt klasöre
    (veya köke) yerinde taşır.
    """
    src_p = source_parent_prefix.replace("\\", "/").strip("/")
    dst_p = target_folder_prefix.replace("\\", "/").strip("/")
    if src_p == dst_p or not members:
        return 0

    with tempfile.TemporaryDirectory(prefix=".yzd_mv_") as tmp:
        tmp_dir = Path(tmp)
        extract_members_to_dir(zip_path, members, tmp_dir, strip_prefix=src_p)
        remove_members_from_zip_inplace(zip_path, members)
        top_items = list(tmp_dir.iterdir())
        moved = add_paths_to_zip_inplace(
            zip_path,
            top_items,
            target_prefix=dst_p,
            delete_source=True,
        )
    log_event(
        f"move_members_inside_zip: {moved} öğe '{src_p or '/'}' -> '{dst_p or '/'}' taşındı ({zip_path.name})"
    )
    return moved


def move_members_inside_rar(
    rar_path: Path,
    members: set[str],
    source_parent_prefix: str,
    target_folder_prefix: str,
) -> int:
    """WinRAR (Rar.exe rn) ile aynı RAR arşivi içinde dosya/klasörleri başka klasöre taşır."""
    rar_bin = find_rar_writer()
    if rar_bin is None:
        raise RuntimeError(
            tr("err_no_winrar_move")
        )
    src_p = source_parent_prefix.replace("\\", "/").strip("/")
    dst_p = target_folder_prefix.replace("\\", "/").strip("/")
    if src_p == dst_p or not members:
        return 0
    src_slash = (src_p + "/") if src_p else ""
    dst_slash = (dst_p + "/") if dst_p else ""
    creation_flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
    moved = 0
    for old_name in sorted(members):
        rel = old_name.replace("\\", "/")
        if src_slash and rel.startswith(src_slash):
            rel = rel[len(src_slash):]
        new_name = dst_slash + rel
        if new_name == old_name:
            continue
        cmd = [str(rar_bin), "rn", "-idq", str(rar_path), old_name, new_name]
        res = subprocess.run(cmd, capture_output=True, text=True, creationflags=creation_flags)
        if res.returncode != 0:
            raise RuntimeError(res.stderr.strip() or res.stdout.strip() or f"Rar.exe rn hatası ({res.returncode})")
        moved += 1
    log_event(
        f"move_members_inside_rar: {moved} öğe '{src_p or '/'}' -> '{dst_p or '/'}' taşındı ({rar_path.name})"
    )
    return moved




def _parse_dnd_paths(raw_data: str) -> list[Path]:
    paths: list[Path] = []
    token: list[str] = []
    in_braces = False

    for ch in raw_data.strip():
        if ch == "{":
            in_braces = True
        elif ch == "}":
            in_braces = False
            if token:
                paths.append(Path("".join(token)))
                token = []
        elif ch.isspace() and not in_braces:
            if token:
                paths.append(Path("".join(token)))
                token = []
        else:
            token.append(ch)

    if token:
        paths.append(Path("".join(token)))
    return paths



class _TreeNode:
    __slots__ = ("name", "full_path", "is_dir", "file_size", "compress_size", "children", "files")

    def __init__(self, name: str, full_path: str, is_dir: bool) -> None:
        self.name = name
        self.full_path = full_path
        self.is_dir = is_dir
        self.file_size = 0
        self.compress_size = 0
        self.children: dict[str, _TreeNode] = {}
        self.files: list[str] = []


def _build_preview_tree(entries: list[PreviewEntry]) -> _TreeNode:
    root = _TreeNode("", "", True)
    for e in entries:
        parts = [p for p in e.name.replace("\\", "/").split("/") if p]
        if not parts:
            continue
        cur = root
        cur.file_size += e.file_size
        cur.compress_size += e.compress_size
        cur.files.append(e.name)
        for idx, part in enumerate(parts):
            is_last = (idx == len(parts) - 1)
            child = cur.children.get(part)
            if child is None:
                full = e.name if is_last else "/".join(parts[: idx + 1])
                child = _TreeNode(part, full, not is_last)
                cur.children[part] = child
            child.file_size += e.file_size
            child.compress_size += e.compress_size
            child.files.append(e.name)
            cur = child
    return root


class ContentPreviewDialog:
    """Modern temalı, yüksek kontrastlı, çift yönlü + arşiv içi klasöre taşıma destekli önizleme penceresi."""

    def __init__(
        self,
        parent: Any,
        entries: list[PreviewEntry],
        initial_selected: Optional[set[str]] = None,
        archive_path: Optional[Path] = None,
        archive_mode: str = "single_zip",
        theme_name: str = "dark",
    ) -> None:
        self.archive_path = archive_path
        self.archive_mode = archive_mode
        self.theme_name = theme_name if theme_name in THEMES else "dark"
        self.t = THEMES[self.theme_name]

        self.archive_modified = False
        self.archive_deleted = False
        self._drag_stage_dir: Optional[Path] = None
        self._drag_staged_item: Optional[Path] = None
        self._drag_members: set[str] = set()
        self._drag_source_parent: str = ""
        self._press_xy: tuple[int, int] = (0, 0)

        self.entries = list(entries)
        self.all_names = {e.name for e in self.entries}
        self.entry_sizes = {e.name: e.file_size for e in self.entries}
        self.selected: set[str] = (
            set(self.all_names) if initial_selected is None else (set(initial_selected) & self.all_names)
        )
        self.tree_root = _build_preview_tree(self.entries)
        self.result: Optional[Optional[set[str]]] = None
        self.confirmed = False

        self.iid_to_node: dict[str, _TreeNode] = {}
        self.node_to_iid: dict[int, str] = {}
        self.populated_iids: set[str] = set()

        self.win = tk.Toplevel(parent)
        self.win.title(tr("pv_title"))
        self.win.geometry("820x600")
        self.win.minsize(680, 480)
        self.win.configure(bg=self.t["bg"])
        self.win.transient(parent)
        _apply_win_titlebar_theme(self.win, self.theme_name == "dark")

        self._build_ui()
        self._populate_children("", self.tree_root)
        self._update_summary()
        self.win.wait_window()

    def _glyph_for(self, node: _TreeNode) -> str:
        if not node.is_dir:
            return "☑" if node.full_path in self.selected else "☐"
        total = len(node.files)
        if total == 0:
            return "☐"
        sel_cnt = sum(1 for f in node.files if f in self.selected)
        if sel_cnt == total:
            return "☑"
        if sel_cnt == 0:
            return "☐"
        return "◪"

    def _make_btn(
        self, parent: Any, text: str, cmd: Callable[[], None],
        bg_key: str, hover_key: str, fg_key: str, height: int = 32, padx: int = 12,
        font: tuple[Any, ...] = ("Segoe UI", 9, "bold"),
    ) -> RoundedButton:
        t = self.t
        b = RoundedButton(parent, text=text, command=cmd, height=height, radius=8, font=font, padx=padx)
        b.set_colors(
            parent_bg=t["bg"],
            bg=t[bg_key],
            hover_bg=t[hover_key],
            fg=t[fg_key] if fg_key in t else fg_key,
            disabled_bg=t["disabled_bg"],
            disabled_fg=t["disabled_fg"],
        )
        return b

    def _build_ui(self) -> None:
        t = self.t
        style = ttk.Style(self.win)
        style.layout("Modern.Treeview", [("Modern.Treeview.treearea", {"sticky": "nswe"})])
        style.configure(
            "Modern.Treeview",
            background=t["tree_bg"],
            foreground=t["tree_fg"],
            fieldbackground=t["tree_bg"],
            bordercolor=t["card_border"],
            lightcolor=t["tree_bg"],
            darkcolor=t["tree_bg"],
            borderwidth=0,
            relief="flat",
            rowheight=28,
            font=("Segoe UI", 9),
        )
        style.map(
            "Modern.Treeview",
            background=[("selected", t["tree_sel"])],
            foreground=[("selected", "#ffffff")],
        )
        style.configure(
            "Modern.Treeview.Heading",
            background=t["tree_head_bg"],
            foreground=t["tree_head_fg"],
            bordercolor=t["card_border"],
            lightcolor=t["tree_head_bg"],
            darkcolor=t["tree_head_bg"],
            relief="flat",
            font=("Segoe UI", 9, "bold"),
        )
        style.map(
            "Modern.Treeview.Heading",
            background=[("active", t["btn_bg"])],
        )
        style.configure(
            "Modern.Vertical.TScrollbar",
            gripcount=0,
            background=t["btn_bg"],
            darkcolor=t["btn_bg"],
            lightcolor=t["btn_bg"],
            troughcolor=t["tree_bg"],
            bordercolor=t["tree_bg"],
            arrowcolor=t["fg_muted"],
            relief="flat",
        )
        style.map(
            "Modern.Vertical.TScrollbar",
            background=[("active", t["btn_hover"])],
        )

        top = tk.Frame(self.win, bg=t["bg"], padx=18, pady=12)
        top.pack(fill="x")

        tk.Label(
            top,
            text="Filtrele",
            font=("Segoe UI", 9, "bold"),
            bg=t["bg"],
            fg=t["fg"],
        ).pack(side="left")

        self.filter_var = tk.StringVar(value="")
        ent = tk.Entry(
            top,
            textvariable=self.filter_var,
            font=("Segoe UI", 9),
            width=24,
            bg=t["card"],
            fg=t["entry_fg"],
            insertbackground=t["fg"],
            relief="flat",
            highlightthickness=1,
            highlightbackground=t["card_border"],
            highlightcolor=t["accent"],
        )
        ent.pack(side="left", padx=(8, 8), ipady=5)

        self._make_btn(
            top, tr("pv_select_match"), lambda: self._apply_filter(True),
            "accent_soft", "accent_soft_hover", "accent_soft_fg", height=30, padx=10, font=("Segoe UI", 8, "bold")
        ).pack(side="left", padx=(0, 6))
        self._make_btn(
            top, tr("pv_clear_match"), lambda: self._apply_filter(False),
            "danger_soft", "danger_soft_hover", "danger_fg", height=30, padx=10, font=("Segoe UI", 8, "bold")
        ).pack(side="left")

        self._make_btn(
            top, tr("pv_select_all"), self._select_all,
            "btn_bg", "btn_hover", "btn_fg", height=30, padx=10, font=("Segoe UI", 8, "bold")
        ).pack(side="right", padx=(6, 0))
        self._make_btn(
            top, "Temizle", self._clear_all,
            "btn_bg", "btn_hover", "btn_fg", height=30, padx=10, font=("Segoe UI", 8)
        ).pack(side="right")

        target_bar = tk.Frame(self.win, bg=t["bg"], padx=18, pady=0)
        target_bar.pack(fill="x", pady=(0, 8))
        self.target_hint_var = tk.StringVar(value=tr("pv_drop_root_hint"))
        tk.Label(
            target_bar,
            textvariable=self.target_hint_var,
            font=("Segoe UI", 8, "bold"),
            bg=t["bg"],
            fg=t["link"],
            anchor="w",
        ).pack(fill="x")

        tree_outer = tk.Frame(self.win, bg=t["card_border"], padx=1, pady=1)
        tree_outer.pack(fill="both", expand=True, padx=18)

        tree_frame = tk.Frame(tree_outer, bg=t["tree_bg"])
        tree_frame.pack(fill="both", expand=True)

        self.tree = ttk.Treeview(
            tree_frame,
            columns=("size", "comp", "count"),
            selectmode="browse",
            style="Modern.Treeview",
        )
        self.tree.heading("#0", text=tr("pv_col_name"), anchor="w")
        self.tree.heading("size", text=tr("pv_col_unp"), anchor="e")
        self.tree.heading("comp", text=tr("pv_col_comp"), anchor="e")
        self.tree.heading("count", text=tr("pv_col_files"), anchor="e")
        self.tree.column("#0", width=460, anchor="w")
        self.tree.column("size", width=105, anchor="e")
        self.tree.column("comp", width=105, anchor="e")
        self.tree.column("count", width=70, anchor="e")

        vsb = ttk.Scrollbar(tree_frame, orient="vertical", command=self.tree.yview, style="Modern.Vertical.TScrollbar")
        self.tree.configure(yscrollcommand=vsb.set)
        self.tree.pack(side="left", fill="both", expand=True)
        vsb.pack(side="right", fill="y")

        self.tree.bind("<<TreeviewOpen>>", self._on_open_node)
        self.tree.bind("<<TreeviewSelect>>", self._on_select_change)
        self.tree.bind("<ButtonPress-1>", self._on_press_row)
        self.tree.bind("<ButtonRelease-1>", self._on_click_row)
        if HAS_DND and DND_FILES is not None and self.archive_path is not None:
            self.tree.drag_source_register(1, DND_FILES)
            self.tree.dnd_bind("<<DragInitCmd>>", self._on_drag_init)
            self.tree.dnd_bind("<<DragEndCmd>>", self._on_drag_end)
            self.tree.drop_target_register(DND_FILES)
            self.tree.dnd_bind("<<DropPosition>>", self._on_drop_hover)
            self.tree.dnd_bind("<<Drop>>", self._on_drop_into_archive)
            self.win.drop_target_register(DND_FILES)
            self.win.dnd_bind("<<Drop>>", self._on_drop_into_archive)

        bottom = tk.Frame(self.win, bg=t["bg"], padx=18, pady=12)
        bottom.pack(fill="x")

        self.summary_var = tk.StringVar(value="")
        tk.Label(
            bottom, textvariable=self.summary_var, font=("Segoe UI", 9, "bold"),
            bg=t["bg"], fg=t["fg"], anchor="w"
        ).pack(fill="x")

        self.move_in_var = tk.BooleanVar(value=True)
        if self.archive_path is not None:
            tk.Checkbutton(
                bottom,
                text=tr("pv_move_external"),
                variable=self.move_in_var,
                bg=t["bg"],
                fg=t["fg"],
                activebackground=t["bg"],
                activeforeground=t["fg"],
                selectcolor=t["card"],
                font=("Segoe UI", 9),
                anchor="w",
            ).pack(fill="x", pady=(4, 2))

        drag_hint = (
            "Sürükle-Taşı: Dışarı sürükle → arşivden sil  •  Dışarıdan klasöre bırak → içine ekle  •  "
            "Arşiv içinde klasöre sürükle → klasörün içine taşı"
            if (HAS_DND and self.archive_path is not None)
            else tr("pv_no_dnd_hint")
        )
        tk.Label(
            bottom,
            text=drag_hint,
            font=("Segoe UI", 8),
            bg=t["bg"],
            fg=t["fg_muted"],
            anchor="w",
            wraplength=770,
            justify="left",
        ).pack(fill="x", pady=(2, 10))

        btn_bar = tk.Frame(bottom, bg=t["bg"])
        btn_bar.pack(fill="x")

        if self.archive_path is not None:
            self._make_btn(
                btn_bar, tr("pv_add_ext_btn"), self._add_files_via_dialog,
                "accent_soft", "accent_soft_hover", "accent_soft_fg", height=36, padx=14
            ).pack(side="left", padx=(0, 8))
            self._make_btn(
                btn_bar, tr("pv_move_out_btn"), self._move_selected_to_folder,
                "success", "success_hover", "#ffffff", height=36, padx=14
            ).pack(side="left")

        self._make_btn(
            btn_bar, tr("pv_apply_btn"), self._confirm,
            "accent", "accent_hover", "accent_fg", height=36, padx=18
        ).pack(side="right")
        self._make_btn(
            btn_bar, tr("pv_close_btn"), self.win.destroy,
            "btn_bg", "btn_hover", "btn_fg", height=36, padx=14, font=("Segoe UI", 9)
        ).pack(side="right", padx=(0, 8))

    def _populate_children(self, parent_iid: str, node: _TreeNode) -> None:
        if parent_iid in self.populated_iids:
            return
        self.populated_iids.add(parent_iid)
        for child_iid in self.tree.get_children(parent_iid):
            if child_iid not in self.iid_to_node:
                self.tree.delete(child_iid)

        ordered = sorted(
            node.children.values(),
            key=lambda c: (not c.is_dir, c.name.lower()),
        )
        for child in ordered:
            glyph = self._glyph_for(child)
            icon = "📁" if child.is_dir else "📄"
            cnt_str = str(len(child.files)) if child.is_dir else "1"
            iid = self.tree.insert(
                parent_iid,
                "end",
                text=f"{glyph}  {icon} {child.name}",
                values=(format_bytes(child.file_size), format_bytes(child.compress_size), cnt_str),
            )
            self.iid_to_node[iid] = child
            self.node_to_iid[id(child)] = iid
            if child.is_dir and child.children:
                self.tree.insert(iid, "end", text=tr("pv_loading"))

    def _on_open_node(self, _event: object) -> None:
        iid = self.tree.focus()
        node = self.iid_to_node.get(iid)
        if node is not None and node.is_dir:
            self._populate_children(iid, node)

    def _on_select_change(self, _event: object) -> None:
        iid = self.tree.focus()
        node = self.iid_to_node.get(iid)
        if node is None:
            self.target_hint_var.set(tr("pv_drop_root"))
        elif node.is_dir:
            self.target_hint_var.set(tr("pv_drop_sub", folder=node.full_path.rstrip("/")))
        else:
            parent = node.full_path.rsplit("/", 1)[0] if "/" in node.full_path else ""
            self.target_hint_var.set(tr("pv_drop_sub", folder=parent.rstrip("/")) if parent else tr("pv_drop_root"))

    def _on_drop_hover(self, _event: Any) -> Any:
        try:
            local_y = int(self.tree.winfo_pointery()) - int(self.tree.winfo_rooty())
            iid = self.tree.identify_row(local_y)
            if iid and iid in self.iid_to_node:
                self.tree.selection_set(iid)
                self.tree.focus(iid)
                node = self.iid_to_node[iid]
                target = node.full_path if node.is_dir else (node.full_path.rsplit("/", 1)[0] if "/" in node.full_path else "")
                self.target_hint_var.set(
                    tr("pv_drop_hover_sub", folder=target.rstrip("/")) if target else tr("pv_drop_hover_root")
                )
        except Exception:
            pass
        return DND_MOVE if self.move_in_var.get() else DND_COPY

    def _on_press_row(self, event: Any) -> None:
        self._press_xy = (event.x, event.y)

    def _on_click_row(self, event: Any) -> None:
        px, py = self._press_xy
        if abs(event.x - px) > 6 or abs(event.y - py) > 6:
            return
        region = self.tree.identify_region(event.x, event.y)
        if region not in ("tree", "cell"):
            return
        if self.tree.identify_element(event.x, event.y) == "Treeitem.indicator":
            return
        iid = self.tree.identify_row(event.y)
        node = self.iid_to_node.get(iid)
        if node is None:
            return
        if node.is_dir:
            all_in = all(f in self.selected for f in node.files)
            if all_in:
                self.selected.difference_update(node.files)
            else:
                self.selected.update(node.files)
        else:
            if node.full_path in self.selected:
                self.selected.discard(node.full_path)
            else:
                self.selected.add(node.full_path)
        self._refresh_visible_glyphs()
        self._update_summary()

    def _refresh_visible_glyphs(self) -> None:
        for iid, node in self.iid_to_node.items():
            glyph = self._glyph_for(node)
            icon = "📁" if node.is_dir else "📄"
            self.tree.item(iid, text=f"{glyph}  {icon} {node.name}")

    def _apply_filter(self, select_match: bool) -> None:
        query = self.filter_var.get().strip().lower()
        if not query:
            return
        matched = {name for name in self.all_names if query in name.lower()}
        if select_match:
            self.selected.update(matched)
        else:
            self.selected.difference_update(matched)
        self._refresh_visible_glyphs()
        self._update_summary()

    def _select_all(self) -> None:
        self.selected = set(self.all_names)
        self._refresh_visible_glyphs()
        self._update_summary()

    def _clear_all(self) -> None:
        self.selected.clear()
        self._refresh_visible_glyphs()
        self._update_summary()

    def _update_summary(self) -> None:
        sel_count = len(self.selected)
        tot_count = len(self.all_names)
        sel_bytes = sum(self.entry_sizes[n] for n in self.selected)
        tot_bytes = sum(self.entry_sizes.values())
        self.summary_var.set(
            tr("pv_sel_summary", sel=sel_count, total=tot_count, size=f"{format_bytes(sel_bytes)} / {format_bytes(tot_bytes)}")
        )

    def _rebuild_tree_after_removal(self, removed: set[str]) -> None:
        self.entries = [e for e in self.entries if e.name not in removed]
        self.all_names = {e.name for e in self.entries}
        self.entry_sizes = {e.name: e.file_size for e in self.entries}
        self.selected.difference_update(removed)
        self.tree_root = _build_preview_tree(self.entries)
        self.iid_to_node.clear()
        self.node_to_iid.clear()
        self.populated_iids.clear()
        for iid in self.tree.get_children(""):
            self.tree.delete(iid)
        self._populate_children("", self.tree_root)
        self._update_summary()

    def _expand_folder_path(self, folder_path: str) -> None:
        parts = [p for p in folder_path.replace("\\", "/").strip("/").split("/") if p]
        parent_iid = ""
        cur_node = self.tree_root
        for part in parts:
            self._populate_children(parent_iid, cur_node)
            child = cur_node.children.get(part)
            if child is None or not child.is_dir:
                break
            child_iid = self.node_to_iid.get(id(child))
            if not child_iid:
                break
            self._populate_children(child_iid, child)
            self.tree.item(child_iid, open=True)
            parent_iid = child_iid
            cur_node = child

    def _reload_entries_from_disk(self, expand_prefix: str = "") -> None:
        if self.archive_path is None or not self.archive_path.exists():
            self.archive_deleted = True
            return
        open_paths: list[str] = []
        for iid, node in self.iid_to_node.items():
            if node.is_dir:
                try:
                    if self.tree.item(iid, "open"):
                        open_paths.append(node.full_path)
                except Exception:
                    pass
        if expand_prefix:
            open_paths.append(expand_prefix)

        try:
            fresh_plan = build_archive_plan([self.archive_path])
            self.entries = list(fresh_plan.preview_entries)
        except Exception:
            return
        self.all_names = {e.name for e in self.entries}
        self.entry_sizes = {e.name: e.file_size for e in self.entries}
        self.selected = set(self.all_names)
        self.tree_root = _build_preview_tree(self.entries)
        self.iid_to_node.clear()
        self.node_to_iid.clear()
        self.populated_iids.clear()
        for iid in self.tree.get_children(""):
            self.tree.delete(iid)
        self._populate_children("", self.tree_root)
        for fp in open_paths:
            self._expand_folder_path(fp)
        self._update_summary()

    def _extract_items_any(self, members: set[str], dest_dir: Path, strip_prefix: str = "") -> None:
        assert self.archive_path is not None
        if self.archive_mode == "rar":
            extract_rar_members_to_dir(self.archive_path, members, dest_dir, strip_prefix=strip_prefix)
        else:
            extract_members_to_dir(self.archive_path, members, dest_dir, strip_prefix=strip_prefix)

    def _remove_items_any(self, members: set[str]) -> bool:
        assert self.archive_path is not None
        if self.archive_mode == "rar":
            return remove_members_from_rar(self.archive_path, members)
        return remove_members_from_zip_inplace(self.archive_path, members)

    def _add_paths_any(self, paths: list[Path], target_prefix: str) -> int:
        assert self.archive_path is not None
        del_src = bool(self.move_in_var.get())
        if self.archive_mode == "rar":
            return add_paths_to_rar(self.archive_path, paths, target_prefix=target_prefix, delete_source=del_src)
        return add_paths_to_zip_inplace(self.archive_path, paths, target_prefix=target_prefix, delete_source=del_src)

    def _move_inside_any(self, members: set[str], src_parent: str, dst_folder: str) -> int:
        assert self.archive_path is not None
        if self.archive_mode == "rar":
            return move_members_inside_rar(self.archive_path, members, src_parent, dst_folder)
        return move_members_inside_zip(self.archive_path, members, src_parent, dst_folder)

    def _on_drag_init(self, _event: Any) -> Any:
        if self.archive_path is None or not self.archive_path.exists():
            return None
        try:
            y_rel = int(self.tree.winfo_pointery()) - int(self.tree.winfo_rooty())
        except Exception:
            y_rel = self._press_xy[1]
        iid = self.tree.identify_row(int(y_rel)) or self.tree.focus()
        node = self.iid_to_node.get(iid)
        if node is None:
            return None

        members = set(node.files) if node.is_dir else {node.full_path}
        if not members:
            return None

        stage_dir = self.archive_path.parent / f".yzd_drag_{os.getpid()}_{int(time.time() * 1000)}"
        parent_prefix = node.full_path.rsplit("/", 1)[0] if "/" in node.full_path else ""
        try:
            stage_dir.mkdir(parents=True, exist_ok=True)
            _hide_path_windows(stage_dir)
            self._extract_items_any(members, stage_dir, strip_prefix=parent_prefix)
            staged_item = stage_dir / node.name
            if not staged_item.exists():
                shutil.rmtree(stage_dir, ignore_errors=True)
                return None
        except Exception as exc:
            shutil.rmtree(stage_dir, ignore_errors=True)
            messagebox.showerror(tr("pv_drag_err_title"), tr("pv_drag_err_msg", err=exc), parent=self.win)
            return None

        self._drag_stage_dir = stage_dir
        self._drag_staged_item = staged_item
        self._drag_members = members
        self._drag_source_parent = parent_prefix
        log_event(f"DragInitCmd başladı: {staged_item} ({len(members)} öğe, src_parent={parent_prefix!r})")
        return ((DND_MOVE, DND_COPY), (DND_FILES,), "{" + str(staged_item) + "}")

    def _pointer_inside_app(self) -> bool:
        try:
            px = self.win.winfo_pointerx()
            py = self.win.winfo_pointery()
            for w in (self.win, self.win.master):
                if w is None:
                    continue
                x0, y0 = w.winfo_rootx(), w.winfo_rooty()
                if x0 <= px <= x0 + w.winfo_width() and y0 <= py <= y0 + w.winfo_height():
                    return True
        except Exception:
            pass
        return False

    def _pointer_over_tree_folder(self) -> Optional[str]:
        try:
            px = int(self.win.winfo_pointerx())
            py = int(self.win.winfo_pointery())
            tx, ty = int(self.tree.winfo_rootx()), int(self.tree.winfo_rooty())
            tw, th = int(self.tree.winfo_width()), int(self.tree.winfo_height())
            if not (tx <= px <= tx + tw and ty <= py <= ty + th):
                return None
            iid = self.tree.identify_row(py - ty)
            if not iid:
                return ""
            node = self.iid_to_node.get(iid)
            if node is None:
                return ""
            if node.is_dir:
                return node.full_path
            return node.full_path.rsplit("/", 1)[0] if "/" in node.full_path else ""
        except Exception:
            return None

    def _on_drag_end(self, event: Any) -> None:
        stage_dir = self._drag_stage_dir
        staged_item = self._drag_staged_item
        members = set(self._drag_members)
        src_parent = self._drag_source_parent
        self._drag_stage_dir = None
        self._drag_staged_item = None
        self._drag_members = set()
        self._drag_source_parent = ""

        if stage_dir is None or staged_item is None or self.archive_path is None:
            return

        inside_app = self._pointer_inside_app()
        action = str(getattr(event, "action", "") or "").strip().lower()
        moved_flag = not staged_item.exists()

        if inside_app and not moved_flag:
            dst_folder = self._pointer_over_tree_folder()
            shutil.rmtree(stage_dir, ignore_errors=True)
            if dst_folder is not None and dst_folder != src_parent:
                invalid_self = any(
                    dst_folder == m.rstrip("/") or dst_folder.startswith(m.rstrip("/") + "/")
                    for m in members
                )
                if not invalid_self:
                    try:
                        moved_cnt = self._move_inside_any(members, src_parent, dst_folder)
                        if moved_cnt > 0:
                            self.archive_modified = True
                            self._reload_entries_from_disk(expand_prefix=dst_folder)
                    except Exception as exc:
                        messagebox.showerror(
                            tr("pv_move_in_err_title"),
                            tr("pv_move_in_err_msg", err=exc),
                            parent=self.win,
                        )
            return

        copied_out = (action in ("move", "copy")) and not inside_app
        dropped_successfully = moved_flag or copied_out
        log_event(
            f"DragEndCmd bitti: action={action!r}, moved={moved_flag}, copied_out={copied_out}, staged={staged_item}"
        )
        shutil.rmtree(stage_dir, ignore_errors=True)
        if not dropped_successfully:
            return

        try:
            still_exists = self._remove_items_any(members)
            self.archive_modified = True
            self._rebuild_tree_after_removal(members)
            if not still_exists or not self.entries:
                self.archive_deleted = True
                messagebox.showinfo(
                    tr("pv_empty_title"),
                    tr("pv_empty_msg"),
                    parent=self.win,
                )
                self.win.destroy()
        except Exception as exc:
            messagebox.showerror(
                tr("pv_update_err_title"),
                tr("pv_update_err_msg", err=exc),
                parent=self.win,
            )

    def _resolve_drop_target_prefix(self) -> str:
        try:
            local_y = int(self.tree.winfo_pointery()) - int(self.tree.winfo_rooty())
            iid = self.tree.identify_row(local_y)
            node = self.iid_to_node.get(iid) if iid else None
            if node is None:
                focus_iid = self.tree.focus()
                node = self.iid_to_node.get(focus_iid) if focus_iid else None
            if node is not None:
                if node.is_dir:
                    return node.full_path
                if "/" in node.full_path:
                    return node.full_path.rsplit("/", 1)[0]
            top_dirs = [c for c in self.tree_root.children.values() if c.is_dir]
            if len(top_dirs) == 1:
                top_iid = self.node_to_iid.get(id(top_dirs[0]))
                if top_iid and self.tree.item(top_iid, "open"):
                    return top_dirs[0].full_path
        except Exception:
            pass
        return ""

    def _on_drop_into_archive(self, event: Any) -> None:
        if self.archive_path is None:
            return
        raw_data = getattr(event, "data", "")
        dropped = _parse_dnd_paths(str(raw_data))
        dropped = [p for p in dropped if ".yzd_drag_" not in str(p) and p.exists()]
        if not dropped:
            return

        target_prefix = self._resolve_drop_target_prefix()
        log_event(
            f"DropIntoArchive: items={[p.name for p in dropped]}, target_prefix={target_prefix!r}, "
            f"mode={self.archive_mode}, delete_source={self.move_in_var.get()}"
        )
        try:
            added = self._add_paths_any(dropped, target_prefix)
            if added > 0:
                self.archive_modified = True
                self._reload_entries_from_disk(expand_prefix=target_prefix)
        except Exception as exc:
            log_event(f"DropIntoArchive HATA: {exc}")
            messagebox.showerror(
                tr("pv_add_err_title"),
                tr("pv_add_err_msg", err=exc),
                parent=self.win,
            )

    def _add_files_via_dialog(self) -> None:
        if self.archive_path is None:
            return
        chosen = filedialog.askopenfilenames(
            title=tr("pv_add_dialog_title"),
            parent=self.win,
        )
        if not chosen:
            return
        target_prefix = ""
        iid = self.tree.focus()
        node = self.iid_to_node.get(iid)
        if node is not None:
            target_prefix = node.full_path if node.is_dir else (node.full_path.rsplit("/", 1)[0] if "/" in node.full_path else "")
        try:
            added = self._add_paths_any([Path(p) for p in chosen], target_prefix)
            if added > 0:
                self.archive_modified = True
                self._reload_entries_from_disk(expand_prefix=target_prefix)
        except Exception as exc:
            messagebox.showerror(tr("pv_add_err_title"), f"Dosyalar eklenemedi:\n{exc}", parent=self.win)

    def _move_selected_to_folder(self) -> None:
        if self.archive_path is None or not self.archive_path.exists():
            return
        if not self.selected:
            messagebox.showwarning(tr("pv_none_sel_title"), tr("pv_none_sel_move"), parent=self.win)
            return
        dest = filedialog.askdirectory(
            title=tr("pv_move_dest_title"),
            parent=self.win,
        )
        if not dest:
            return
        members = set(self.selected)
        try:
            self._extract_items_any(members, Path(dest))
            still_exists = self._remove_items_any(members)
            self.archive_modified = True
            self._rebuild_tree_after_removal(members)
            if not still_exists or not self.entries:
                self.archive_deleted = True
                messagebox.showinfo(
                    tr("pv_done_title"),
                    tr("pv_all_moved_msg", dest=dest),
                    parent=self.win,
                )
                self.win.destroy()
            else:
                messagebox.showinfo(
                    tr("pv_moved_shrunk_title"),
                    tr("pv_moved_shrunk_msg", n=len(members), dest=dest),
                    parent=self.win,
                )
        except Exception as exc:
            messagebox.showerror(tr("pv_move_err_title"), tr("pv_move_err_msg", err=exc), parent=self.win)

    def _confirm(self) -> None:
        if not self.selected:
            messagebox.showwarning(
                tr("pv_none_sel_title"),
                tr("pv_none_sel_apply"),
                parent=self.win,
            )
            return
        self.confirmed = True
        self.result = None if len(self.selected) == len(self.all_names) else set(self.selected)
        self.win.destroy()



class PasswordDialog:
    """Şifreli arşivler için Koyu/Açık temalı modern parola penceresi."""

    def __init__(self, parent: Any, archive_name: str, theme_name: str = "dark") -> None:
        self.result: Optional[str] = None
        t = THEMES.get(theme_name, THEMES["dark"])

        self.win = tk.Toplevel(parent)
        self.win.title(tr("pwd_title"))
        self.win.geometry("420x215")
        self.win.resizable(False, False)
        self.win.configure(bg=t["bg"])
        self.win.transient(parent)
        self.win.grab_set()
        _apply_win_titlebar_theme(self.win, dark=(theme_name == "dark"))

        body = tk.Frame(self.win, bg=t["bg"], padx=22, pady=18)
        body.pack(fill="both", expand=True)

        tk.Label(
            body,
            text=tr("pwd_prompt", name=archive_name),
            bg=t["bg"],
            fg=t["fg"],
            font=("Segoe UI", 9),
            justify="left",
            anchor="w",
            wraplength=375,
        ).pack(fill="x", pady=(0, 10))

        self.pwd_var = tk.StringVar(value="")
        self.entry = tk.Entry(
            body,
            textvariable=self.pwd_var,
            show="•",
            font=("Segoe UI", 10),
            bg=t["entry_bg"],
            fg=t["entry_fg"],
            insertbackground=t["fg"],
            relief="flat",
            highlightthickness=1,
            highlightbackground=t["card_border"],
            highlightcolor=t["accent"],
        )
        self.entry.pack(fill="x", ipady=6, pady=(0, 8))
        self.entry.focus_set()

        self.show_var = tk.BooleanVar(value=False)
        tk.Checkbutton(
            body,
            text=tr("pwd_show"),
            variable=self.show_var,
            command=lambda: self.entry.config(show="" if self.show_var.get() else "•"),
            bg=t["bg"],
            fg=t["fg_muted"],
            activebackground=t["bg"],
            activeforeground=t["fg"],
            selectcolor=t["card"],
            font=("Segoe UI", 9),
            anchor="w",
        ).pack(fill="x", pady=(0, 14))

        btns = tk.Frame(body, bg=t["bg"])
        btns.pack(fill="x", side="bottom")

        ok_btn = RoundedButton(
            btns,
            text=tr("pwd_ok"),
            command=self._on_ok,
            height=34,
            radius=8,
            font=("Segoe UI", 9, "bold"),
            padx=14,
        )
        ok_btn.set_colors(
            parent_bg=t["bg"], bg=t["accent"], hover_bg=t["accent_hover"],
            fg=t["accent_fg"], disabled_bg=t["disabled_bg"], disabled_fg=t["disabled_fg"],
        )
        ok_btn.pack(side="right")

        cancel_btn = RoundedButton(
            btns,
            text=tr("pwd_cancel"),
            command=self._on_cancel,
            height=34,
            radius=8,
            font=("Segoe UI", 9),
            padx=14,
        )
        cancel_btn.set_colors(
            parent_bg=t["bg"], bg=t["btn_bg"], hover_bg=t["btn_hover"],
            fg=t["btn_fg"], disabled_bg=t["disabled_bg"], disabled_fg=t["disabled_fg"],
        )
        cancel_btn.pack(side="right", padx=(0, 8))

        self.win.bind("<Return>", lambda _e: self._on_ok())
        self.win.bind("<Escape>", lambda _e: self._on_cancel())
        self.win.protocol("WM_DELETE_WINDOW", self._on_cancel)

        self.win.update_idletasks()
        try:
            px = parent.winfo_rootx() + (parent.winfo_width() - 420) // 2
            py = parent.winfo_rooty() + (parent.winfo_height() - 215) // 2
            self.win.geometry(f"420x215+{max(0, px)}+{max(0, py)}")
        except Exception:
            pass
        self.win.wait_window()

    def _on_ok(self) -> None:
        val = self.pwd_var.get()
        if not val:
            self.entry.focus_set()
            return
        self.result = val
        self.win.destroy()

    def _on_cancel(self) -> None:
        self.result = None
        self.win.destroy()


class InPlaceUnzipApp:
    """Modern High-DPI, Yuvarlatılmış Kart/Düğme, Koyu/Açık Temalı Masaüstü Arayüzü."""

    def __init__(self, initial_paths: Optional[list[Path]] = None) -> None:
        if not HAS_TK or tk is None:
            raise RuntimeError(
                "Masaüstü arayüzü için 'tkinter' gerekli. "
                "Linux'ta: sudo apt install python3-tk"
            )

        _enable_windows_hidpi()
        if HAS_DND and TkinterDnD is not None:
            self.root: Any = TkinterDnD.Tk()
        else:
            self.root = tk.Tk()

        self.settings = load_settings()
        self.lang: str = set_language(str(self.settings.get("language", "en")))
        self.theme_name: str = str(self.settings.get("theme", "dark"))
        if self.theme_name not in THEMES:
            self.theme_name = "dark"

        self.root.title("ZipZip")
        self.root.geometry("680x645")
        self.root.minsize(620, 575)
        _set_modern_app_icon(self.root)

        self.plan: Optional[ArchivePlan] = None
        self.selected_members: Optional[set[str]] = None
        self.last_output_dir: Optional[Path] = None
        self.last_completed_zip: Optional[Path] = None
        self.worker_thread: Optional[threading.Thread] = None
        self.cancel_event = threading.Event()
        self.rollback_requested = threading.Event()
        self._speed_start_t: float = 0.0
        self._speed_last_t: float = 0.0
        self._speed_last_bytes: int = 0
        self._speed_ema_bps: float = 0.0
        self._tray_icon: Any = None
        self._exiting: bool = False
        self._drop_hover = False
        self._drop_title_main = tr("drop_main")
        self._drop_title_sub = tr("drop_sub")

        self.rust_engine_path = find_hatchzip_engine()
        self.extract_nested_var = tk.BooleanVar(
            value=bool(self.settings.get("extract_nested", False))
        )
        self.use_rust_engine_var = tk.BooleanVar(
            value=bool(self.settings.get("use_rust_engine", True)) and (self.rust_engine_path is not None)
        )
        self.use_custom_dir_var = tk.BooleanVar(
            value=bool(self.settings.get("use_custom_output_dir", True))
        )
        self.custom_dir_var = tk.StringVar(
            value=str(self.settings.get("custom_output_dir") or get_default_output_root())
        )

        self.root.report_callback_exception = self._on_tk_exception
        log_event(
            f"=== Uygulama başlatıldı (Python {sys.version.split()[0]}, {sys.platform}, HAS_DND={HAS_DND}, DEFLATE64={HAS_DEFLATE64}, ZSTD={HAS_ZSTD}, theme={self.theme_name}) ==="
        )

        self._build_ui()
        self._apply_theme()
        self.root.protocol("WM_DELETE_WINDOW", self._on_window_close)

        if initial_paths:
            self.load_paths(initial_paths)

    def _build_ui(self) -> None:
        self.style = ttk.Style(self.root)
        try:
            self.style.theme_use("clam")
        except tk.TclError:
            pass

        self.container = tk.Frame(self.root, padx=24, pady=20)
        self.container.pack(fill="both", expand=True)

        # Üst başlık çubuğu
        self.header_row = tk.Frame(self.container)
        self.header_row.pack(fill="x", pady=(0, 2))

        self.title_lbl = tk.Label(
            self.header_row,
            text="ZipZip",
            font=("Segoe UI Semibold", 17),
        )
        self.title_lbl.pack(side="left")

        self.theme_btn = RoundedButton(
            self.header_row,
            text=tr("theme_light") if self.theme_name == "dark" else tr("theme_dark"),
            command=self.toggle_theme,
            height=32,
            radius=16,
            font=("Segoe UI", 9, "bold"),
            padx=14,
        )
        self.theme_btn.pack(side="right")

        self.lang_btn = RoundedButton(
            self.header_row,
            text=tr("lang_btn"),
            command=self.toggle_language,
            height=32,
            radius=16,
            font=("Segoe UI", 9, "bold"),
            padx=12,
        )
        self.lang_btn.pack(side="right", padx=(0, 8))

        self.subtitle_lbl = tk.Label(
            self.container,
            text=tr("subtitle"),
            font=("Segoe UI", 9),
            anchor="w",
        )
        self.subtitle_lbl.pack(fill="x", pady=(0, 14))

        # Yuvarlatılmış kesikli çizgili sürükle-bırak alanı (Canvas)
        self.drop_canvas = tk.Canvas(self.container, height=112, highlightthickness=0, bd=0, cursor="hand2")
        self.drop_canvas.pack(fill="x", pady=(0, 12))
        self.drop_canvas.bind("<Configure>", lambda _e: self._draw_drop_zone())
        self.drop_canvas.bind("<Button-1>", lambda _e: self.choose_files())
        self.drop_canvas.bind("<Enter>", lambda _e: self._set_drop_hover(True))
        self.drop_canvas.bind("<Leave>", lambda _e: self._set_drop_hover(False))

        if HAS_DND and DND_FILES is not None:
            self.drop_canvas.drop_target_register(DND_FILES)
            self.drop_canvas.dnd_bind("<<Drop>>", self._on_drop)

        # Arşiv bilgi kartı
        self.info_card = tk.Frame(self.container, highlightthickness=1, padx=16, pady=12)
        self.info_card.pack(fill="x", pady=(0, 10))

        self.info_var = tk.StringVar(value=tr("info_empty"))
        self.info_lbl = tk.Label(
            self.info_card,
            textvariable=self.info_var,
            font=("Segoe UI", 9),
            justify="left",
            anchor="w",
            wraplength=595,
        )
        self.info_lbl.pack(fill="x")

        self.info_actions = tk.Frame(self.info_card)
        self.info_actions.pack(fill="x", pady=(8, 0))

        self.preview_btn = RoundedButton(
            self.info_actions,
            text=tr("preview_btn"),
            command=self.open_content_preview,
            height=33,
            radius=8,
            font=("Segoe UI", 9, "bold"),
            padx=14,
            state="disabled",
        )
        self.preview_btn.pack(side="right")

        # Özel "Çıkarılanlar" klasörü kartı
        self.out_card = tk.Frame(self.container, highlightthickness=1, padx=16, pady=11)
        self.out_card.pack(fill="x", pady=(0, 10))

        self.out_top = tk.Frame(self.out_card)
        self.out_top.pack(fill="x")

        self.custom_dir_chk = tk.Checkbutton(
            self.out_top,
            text=tr("custom_dir_chk"),
            variable=self.use_custom_dir_var,
            command=self._on_output_setting_changed,
            font=("Segoe UI", 9, "bold"),
            anchor="w",
        )
        self.custom_dir_chk.pack(side="left")

        self.open_out_btn = RoundedButton(
            self.out_top,
            text=tr("open_folder_btn"),
            command=self.open_output_folder,
            height=30,
            radius=8,
            font=("Segoe UI", 8, "bold"),
            padx=12,
        )
        self.open_out_btn.pack(side="right")

        self.change_out_btn = RoundedButton(
            self.out_top,
            text=tr("change_btn"),
            command=self.choose_output_folder,
            height=30,
            radius=8,
            font=("Segoe UI", 8, "bold"),
            padx=12,
        )
        self.change_out_btn.pack(side="right", padx=(0, 6))

        self.custom_dir_link = tk.Label(
            self.out_card,
            textvariable=self.custom_dir_var,
            font=("Segoe UI", 9, "underline"),
            anchor="w",
            cursor="hand2",
            wraplength=595,
            justify="left",
        )
        self.custom_dir_link.pack(fill="x", pady=(6, 0))
        self.custom_dir_link.bind("<Button-1>", lambda _e: self.open_output_folder())

        # İç içe arşiv seçeneği
        self.nested_chk = tk.Checkbutton(
            self.container,
            text=tr("nested_chk"),
            variable=self.extract_nested_var,
            command=self._save_current_settings,
            font=("Segoe UI", 9),
            anchor="w",
        )
        self.nested_chk.pack(fill="x", pady=(0, 4))

        rust_label = (
            tr("rust_chk_ready")
            if self.rust_engine_path is not None
            else tr("rust_chk_missing")
        )
        self.rust_chk = tk.Checkbutton(
            self.container,
            text=rust_label,
            variable=self.use_rust_engine_var,
            command=self._save_current_settings,
            state="normal" if self.rust_engine_path is not None else "disabled",
            font=("Segoe UI", 9, "bold" if self.rust_engine_path is not None else "normal"),
            anchor="w",
        )
        self.rust_chk.pack(fill="x", pady=(0, 10))

        # İnce modern ilerleme çubuğu + canlı yüzde göstergesi
        self.progress_row = tk.Frame(self.container)
        self.progress_row.pack(fill="x", pady=(0, 6))

        self.progress = ttk.Progressbar(
            self.progress_row, mode="determinate", maximum=100, style="Modern.Horizontal.TProgressbar"
        )
        self.progress.pack(side="left", fill="x", expand=True)

        self.pct_var = tk.StringVar(value="")
        self.pct_lbl = tk.Label(
            self.progress_row,
            textvariable=self.pct_var,
            font=("Consolas", 9, "bold"),
            anchor="e",
        )
        self.pct_lbl.pack(side="right", padx=(8, 0))

        self.status_row = tk.Frame(self.container)
        self.status_row.pack(fill="x", pady=(0, 12))

        self.status_var = tk.StringVar(value=tr("ready"))
        self.status_lbl = tk.Label(
            self.status_row,
            textvariable=self.status_var,
            font=("Segoe UI", 9),
            anchor="w",
        )
        self.status_lbl.pack(side="left")

        self.metrics_var = tk.StringVar(value="")
        self.metrics_lbl = tk.Label(
            self.status_row,
            textvariable=self.metrics_var,
            font=("Consolas", 9),
            anchor="e",
        )
        self.metrics_lbl.pack(side="right")

        # Alt eylem çubuğu (yuvarlatılmış yüksek kontrastlı düğmeler)
        self.btn_row = tk.Frame(self.container)
        self.btn_row.pack(fill="x", side="bottom", pady=(4, 0))

        self.start_btn = RoundedButton(
            self.btn_row,
            text=tr("start_btn"),
            command=self.start_conversion,
            height=38,
            radius=9,
            font=("Segoe UI", 10, "bold"),
            padx=18,
            state="disabled",
        )
        self.start_btn.pack(side="left")

        self.cancel_btn = RoundedButton(
            self.btn_row,
            text=tr("pause_btn"),
            command=self.cancel_conversion,
            height=38,
            radius=9,
            font=("Segoe UI", 9, "bold"),
            padx=14,
            state="disabled",
        )
        self.cancel_btn.pack(side="left", padx=(8, 0))

        self.rollback_btn = RoundedButton(
            self.btn_row,
            text=tr("rollback_btn"),
            command=self.request_rollback,
            height=38,
            radius=9,
            font=("Segoe UI", 9, "bold"),
            padx=14,
            state="disabled",
        )
        self.rollback_btn.pack(side="left", padx=(8, 0))

        self.log_btn = RoundedButton(
            self.btn_row,
            text="Log",
            command=self.open_log_file,
            height=38,
            radius=9,
            font=("Segoe UI", 9),
            padx=12,
        )
        self.log_btn.pack(side="left", padx=(8, 0))

        self.browse_btn = RoundedButton(
            self.btn_row,
            text=tr("browse_btn"),
            command=self.choose_files,
            height=38,
            radius=9,
            font=("Segoe UI", 9, "bold"),
            padx=14,
        )
        self.browse_btn.pack(side="right")

    def _set_drop_hover(self, hovering: bool) -> None:
        self._drop_hover = hovering
        self._draw_drop_zone()

    def _draw_drop_zone(self) -> None:
        t = THEMES[self.theme_name]
        c = self.drop_canvas
        c.delete("all")
        c.configure(bg=t["bg"])
        w = max(int(c.winfo_width()), 560)
        h = 112
        is_loaded = self.plan is not None
        fill = t["drop_hover"] if self._drop_hover else t["drop_bg"]
        if is_loaded and self.plan is not None and self.plan.resume_journal is not None:
            border = t["success"]
        elif is_loaded or self._drop_hover:
            border = t["drop_active"]
        else:
            border = t["drop_border"]

        _draw_round_rect(
            c, 2, 2, w - 2, h - 2, 14,
            fill=fill,
            outline=border,
            width=2 if (is_loaded or self._drop_hover) else 1,
            dash=() if is_loaded else (6, 4),
        )
        cx = w // 2
        icon_char = "✅" if is_loaded else "📦"
        c.create_text(cx, 32, text=icon_char, font=("Segoe UI Emoji", 16), fill=t["fg"])
        c.create_text(
            cx, 62,
            text=self._drop_title_main,
            font=("Segoe UI Semibold", 10),
            fill=t["fg"],
        )
        c.create_text(
            cx, 86,
            text=self._drop_title_sub,
            font=("Segoe UI", 8),
            fill=t["fg_muted"],
        )

    def toggle_theme(self) -> None:
        self.theme_name = "light" if self.theme_name == "dark" else "dark"
        self._save_current_settings()
        self._apply_theme()

    def _apply_theme(self) -> None:
        t = THEMES[self.theme_name]
        _apply_win_titlebar_theme(self.root, self.theme_name == "dark")

        self.style.configure(
            "Modern.Horizontal.TProgressbar",
            thickness=8,
            troughcolor=t["trough"],
            background=t["accent"],
            bordercolor=t["trough"],
            lightcolor=t["accent"],
            darkcolor=t["accent"],
            borderwidth=0,
            relief="flat",
        )

        self.root.configure(bg=t["bg"])
        for f in (self.container, self.header_row, self.progress_row, self.status_row, self.btn_row):
            f.configure(bg=t["bg"])

        self.title_lbl.configure(bg=t["bg"], fg=t["fg"])
        self.subtitle_lbl.configure(bg=t["bg"], fg=t["fg_muted"])
        self.theme_btn.config(text=tr("theme_light") if self.theme_name == "dark" else tr("theme_dark"))
        self.theme_btn.set_colors(
            parent_bg=t["bg"], bg=t["card"], hover_bg=t["btn_hover"],
            fg=t["fg"], disabled_bg=t["disabled_bg"], disabled_fg=t["disabled_fg"],
            border=t["card_border"],
        )
        self.lang_btn.config(text=tr("lang_btn"))
        self.lang_btn.set_colors(
            parent_bg=t["bg"], bg=t["card"], hover_bg=t["btn_hover"],
            fg=t["fg"], disabled_bg=t["disabled_bg"], disabled_fg=t["disabled_fg"],
            border=t["card_border"],
        )

        self._draw_drop_zone()

        self.info_card.configure(bg=t["card"], highlightbackground=t["card_border"])
        self.info_lbl.configure(bg=t["card"], fg=t["fg"])
        self.info_actions.configure(bg=t["card"])
        self.preview_btn.set_colors(
            parent_bg=t["card"], bg=t["accent_soft"], hover_bg=t["accent_soft_hover"],
            fg=t["accent_soft_fg"], disabled_bg=t["disabled_bg"], disabled_fg=t["disabled_fg"],
            border=t["card_border"],
        )

        self.out_card.configure(bg=t["card"], highlightbackground=t["card_border"])
        self.out_top.configure(bg=t["card"])
        self.custom_dir_chk.configure(
            bg=t["card"], fg=t["fg"], activebackground=t["card"],
            activeforeground=t["fg"], selectcolor=t["bg"],
        )
        self.open_out_btn.set_colors(
            parent_bg=t["card"], bg=t["accent_soft"], hover_bg=t["accent_soft_hover"],
            fg=t["accent_soft_fg"], disabled_bg=t["disabled_bg"], disabled_fg=t["disabled_fg"],
        )
        self.change_out_btn.set_colors(
            parent_bg=t["card"], bg=t["btn_bg"], hover_bg=t["btn_hover"],
            fg=t["btn_fg"], disabled_bg=t["disabled_bg"], disabled_fg=t["disabled_fg"],
        )
        self._refresh_custom_dir_style()

        self.nested_chk.configure(
            bg=t["bg"], fg=t["fg"], activebackground=t["bg"],
            activeforeground=t["fg"], selectcolor=t["card"],
        )
        self.rust_chk.configure(
            bg=t["bg"],
            fg=t["success"] if self.rust_engine_path is not None else t["disabled_fg"],
            disabledforeground=t["disabled_fg"],
            activebackground=t["bg"],
            activeforeground=t["fg"],
            selectcolor=t["card"],
        )
        self.status_lbl.configure(bg=t["bg"], fg=t["fg_muted"])
        self.metrics_lbl.configure(bg=t["bg"], fg=t["link"])
        self.pct_lbl.configure(bg=t["bg"], fg=t["fg"])

        self.start_btn.set_colors(
            parent_bg=t["bg"], bg=t["accent"], hover_bg=t["accent_hover"],
            fg=t["accent_fg"], disabled_bg=t["disabled_bg"], disabled_fg=t["disabled_fg"],
            border=t["card_border"],
        )
        self.cancel_btn.set_colors(
            parent_bg=t["bg"], bg=t["btn_bg"], hover_bg=t["btn_hover"],
            fg=t["btn_fg"], disabled_bg=t["disabled_bg"], disabled_fg=t["disabled_fg"],
            border=t["card_border"],
        )
        self.rollback_btn.set_colors(
            parent_bg=t["bg"], bg=t["danger_soft"], hover_bg=t["danger_soft_hover"],
            fg=t["danger_fg"], disabled_bg=t["disabled_bg"], disabled_fg=t["disabled_fg"],
            border=t["card_border"],
        )
        self.log_btn.set_colors(
            parent_bg=t["bg"], bg=t["card"], hover_bg=t["btn_hover"],
            fg=t["fg_muted"], disabled_bg=t["disabled_bg"], disabled_fg=t["disabled_fg"],
            border=t["card_border"],
        )
        self.browse_btn.set_colors(
            parent_bg=t["bg"], bg=t["card"], hover_bg=t["btn_hover"],
            fg=t["fg"], disabled_bg=t["disabled_bg"], disabled_fg=t["disabled_fg"],
            border=t["card_border"],
        )

    def _active_custom_output_root(self) -> Optional[Path]:
        if not self.use_custom_dir_var.get():
            return None
        raw = self.custom_dir_var.get().strip()
        return Path(raw) if raw else get_default_output_root()

    def _save_current_settings(self) -> None:
        self.settings["use_custom_output_dir"] = bool(self.use_custom_dir_var.get())
        self.settings["custom_output_dir"] = self.custom_dir_var.get().strip() or str(get_default_output_root())
        self.settings["extract_nested"] = bool(self.extract_nested_var.get())
        self.settings["use_rust_engine"] = bool(self.use_rust_engine_var.get())
        self.settings["theme"] = self.theme_name
        self.settings["language"] = self.lang
        save_settings(self.settings)

    def toggle_language(self) -> None:
        old_default = str(get_default_output_root(self.lang))
        self.lang = set_language("tr" if self.lang == "en" else "en")
        cur_dir = self.custom_dir_var.get().strip()
        if not cur_dir or cur_dir in (old_default, str(get_app_dir() / "Cikarilanlar"), str(get_app_dir() / "Extracted")):
            self.custom_dir_var.set(str(get_default_output_root(self.lang)))
        self._save_current_settings()
        self._apply_language()

    def _apply_language(self) -> None:
        self.lang_btn.config(text=tr("lang_btn"))
        self.theme_btn.config(text=tr("theme_light") if self.theme_name == "dark" else tr("theme_dark"))
        self.subtitle_lbl.config(text=tr("subtitle"))
        self.preview_btn.config(text=tr("preview_btn"))
        self.custom_dir_chk.config(text=tr("custom_dir_chk"))
        self.open_out_btn.config(text=tr("open_folder_btn"))
        self.change_out_btn.config(text=tr("change_btn"))
        self.nested_chk.config(text=tr("nested_chk"))
        self.rust_chk.config(
            text=tr("rust_chk_ready") if self.rust_engine_path is not None else tr("rust_chk_missing")
        )
        self.cancel_btn.config(text=tr("pause_btn"))
        self.log_btn.config(text=tr("log_btn"))
        self.browse_btn.config(text=tr("browse_btn"))
        is_running = bool(self.worker_thread and self.worker_thread.is_alive())
        self.rollback_btn.config(text=tr("cancel_rollback_btn") if is_running else tr("rollback_btn"))
        if self.plan is None:
            self._drop_title_main = tr("drop_main")
            self._drop_title_sub = tr("drop_sub")
            self._draw_drop_zone()
            self.info_var.set(tr("info_empty"))
            self.start_btn.config(text=tr("start_btn"))
            if not is_running:
                self.status_var.set(tr("ready"))
        elif not is_running:
            alive = [p for p in self.plan.parts if p.exists()]
            if alive:
                self.load_paths(alive)

    def _refresh_custom_dir_style(self) -> None:
        t = THEMES[self.theme_name]
        if self.use_custom_dir_var.get():
            self.custom_dir_link.config(bg=t["card"], fg=t["link"], font=("Segoe UI", 9, "underline"))
        else:
            self.custom_dir_link.config(bg=t["card"], fg=t["disabled_fg"], font=("Segoe UI", 9))

    def _on_output_setting_changed(self) -> None:
        self._refresh_custom_dir_style()
        self._save_current_settings()
        if self.plan is not None and not (self.worker_thread and self.worker_thread.is_alive()):
            alive = [p for p in self.plan.parts if p.exists()]
            if alive:
                self.load_paths(alive)

    def choose_output_folder(self) -> None:
        if self.worker_thread and self.worker_thread.is_alive():
            return
        initial = self.custom_dir_var.get().strip() or str(get_default_output_root())
        chosen = filedialog.askdirectory(
            title=tr("choose_out_title"),
            initialdir=initial if Path(initial).exists() else str(get_app_dir()),
        )
        if chosen:
            self.custom_dir_var.set(str(Path(chosen)))
            self.use_custom_dir_var.set(True)
            self._on_output_setting_changed()

    def open_output_folder(self) -> None:
        target = self._active_custom_output_root()
        if target is None:
            target = self.last_output_dir or Path(self.custom_dir_var.get().strip() or get_default_output_root())
        try:
            open_folder_in_os(target)
        except Exception as exc:
            messagebox.showinfo(tr("folder_loc_title"), tr("folder_loc_msg", path=f"{target}\n\n({exc})"))

    def open_content_preview(self) -> None:
        if self.plan is None or not self.plan.preview_entries:
            return
        if self.worker_thread and self.worker_thread.is_alive():
            return
        can_live_edit = (
            self.plan.resume_journal is None
            and (
                self.plan.mode == "single_zip"
                or (self.plan.mode == "rar" and len(self.plan.parts) == 1 and not self.plan.rar_is_solid)
            )
        )
        dlg = ContentPreviewDialog(
            self.root,
            self.plan.preview_entries,
            self.selected_members,
            archive_path=self.plan.parts[0] if can_live_edit else None,
            archive_mode=self.plan.mode,
            theme_name=self.theme_name,
        )
        if dlg.archive_deleted:
            self.plan = None
            self.selected_members = None
            self._drop_title_main = tr("drop_main")
            self._drop_title_sub = tr("drop_sub")
            self.info_var.set(tr("info_all_moved"))
            self.start_btn.config(state="disabled")
            self.preview_btn.config(state="disabled")
            self.rollback_btn.config(state="disabled")
            self.status_var.set(tr("ready"))
            self._draw_drop_zone()
            return
        if dlg.archive_modified and self.plan is not None:
            alive = [p for p in self.plan.parts if p.exists()]
            if alive:
                self.load_paths(alive)
        if dlg.confirmed:
            self.selected_members = dlg.result
            self._render_plan_info()

    def _on_drop(self, event: object) -> None:
        raw_data = getattr(event, "data", "")
        paths = _parse_dnd_paths(str(raw_data))
        if paths:
            self.load_paths(paths)

    def choose_files(self) -> None:
        if self.worker_thread and self.worker_thread.is_alive():
            return
        chosen = filedialog.askopenfilenames(
            title=tr("choose_files_title"),
            filetypes=[
                (tr("filter_archives"), "*.zip *.zip.* *.rar *.r00 *.r01"),
                (tr("filter_all"), "*.*"),
            ],
        )
        if chosen:
            self.load_paths([Path(p) for p in chosen])

    def load_paths(self, paths: list[Path]) -> None:
        try:
            plan = build_archive_plan(paths, custom_output_root=self._active_custom_output_root())
        except Exception as exc:
            messagebox.showerror(tr("read_err_title"), tr("read_err_msg", err=exc))
            return

        self.plan = plan
        saved_sel = (
            plan.resume_journal.get("selected_members")
            if plan.resume_journal is not None
            else None
        )
        self.selected_members = set(saved_sel) if isinstance(saved_sel, list) else None
        is_resume = plan.resume_journal is not None
        rar_reverse = plan.mode == "rar" and not plan.rar_is_solid and bool(plan.rar_entries)

        if plan.mode == "rar":
            if rar_reverse:
                mode_text = tr("mode_rar_normal", n=len(plan.parts))
            elif plan.rar_is_solid and len(plan.parts) > 1:
                mode_text = tr("mode_rar_solid_multi", n=len(plan.parts))
            else:
                mode_text = tr("mode_rar_solid_single", n=len(plan.parts))
        else:
            mode_text = {
                "single_zip": tr("mode_zip_single"),
                "split_zip": tr("mode_zip_split", n=len(plan.parts)),
                "multi_zip": tr("mode_zip_multi", n=len(plan.parts)),
            }[plan.mode]

        warning_line = ""
        can_start = True

        zip_min_needed = (
            HOLE_PUNCH_STEP * 2
            if (plan.mode != "rar" and plan.supports_hole_punch)
            else (plan.largest_entry_size or 0)
        )

        if is_resume:
            warning_line = (
                "\n🔄 Yarım kalmış işlem tespit edildi (journal doğrulandı): "
                "kaldığı yerden güvenle devam edilebilir."
            )

        if plan.mode == "rar" and plan.external_tool is None:
            warning_line += (
                tr("warn_no_rar_tool")
            )
            can_start = False
        elif plan.is_encrypted:
            warning_line += tr("info_encrypted_prompt")
        elif plan.mode != "rar" and plan.unsupported_methods and plan.external_tool is None:
            m_str = format_zip_methods(plan.unsupported_methods)
            warning_line += (
                f"\n⚠ Desteklenmeyen sıkıştırma ({m_str}): arşive dokunulmadan durduruldu. "
                "7-Zip kurarsanız otomatik açılabilir."
            )
            can_start = False
        elif plan.mode != "rar" and plan.unsupported_methods and plan.external_tool is not None:
            m_str = format_zip_methods(plan.unsupported_methods)
            warning_line += (
                f"\nℹ Nadir sıkıştırma ({m_str}) tespit edildi: 7-Zip ({plan.external_tool.name}) yedeğiyle açılacak."
            )
        elif plan.mode == "rar" and plan.rar_is_solid and len(plan.parts) == 1:
            warning_line += (
                "\nℹ Bu tek parça arşiv 'Katı (Solid)' sıkıştırılmış: format gereği "
                "ortadan kırpılamaz, çıkartma bitince silinir."
            )
        elif plan.mode != "rar" and zip_min_needed > plan.free_disk_space:
            warning_line += (
                tr("warn_low_space")
            )
            can_start = False

        header = (
            plan.parts[0].name
            if len(plan.parts) == 1
            else f"{plan.parts[0].name} (+{len(plan.parts) - 1} parça daha)"
        )
        self._drop_title_main = header
        self._drop_title_sub = (
            tr("drop_sub_resume")
            if is_resume
            else tr("drop_sub_loaded")
        )
        self._draw_drop_zone()

        extra_tool = f"   •   Araç: {plan.external_tool.name}" if plan.external_tool else ""
        hp_label = (
            f"Aktif ({format_bytes(plan.punch_unit)} birim)"
            if plan.supports_hole_punch
            else tr("not_supported")
        )
        file_label = tr("remaining_files_label") if is_resume else tr("files_label")
        self._base_details_meta = (
            mode_text,
            extra_tool,
            hp_label,
            file_label,
            warning_line,
            is_resume,
            can_start,
        )
        self._render_plan_info()
        self.progress.config(mode="determinate")
        self.progress["value"] = 0
        self.pct_var.set("")
        self.metrics_var.set("")
        self.status_var.set(
            tr("ready_resume") if is_resume else tr("ready_convert")
        )
        self.start_btn.config(
            text=tr("resume_btn") if is_resume else tr("start_btn"),
            state="normal" if can_start else "disabled",
        )
        can_preview = bool(plan.preview_entries) and not is_resume and not (plan.mode == "rar" and plan.rar_is_solid)
        self.preview_btn.config(state="normal" if can_preview else "disabled")
        can_rollback = (
            is_resume
            and plan.mode == "single_zip"
            and not bool(plan.resume_journal and plan.resume_journal.get("selective"))
        )
        self.rollback_btn.config(
            text=tr("rollback_btn"),
            state="normal" if can_rollback else "disabled",
        )

    def _render_plan_info(self) -> None:
        if self.plan is None or not hasattr(self, "_base_details_meta"):
            return
        plan = self.plan
        mode_text, extra_tool, hp_label, file_label, warning_line, _is_resume, _can_start = self._base_details_meta
        if self.selected_members is not None and plan.preview_entries:
            sel_cnt = sum(1 for e in plan.preview_entries if e.name in self.selected_members)
            sel_bytes = sum(e.file_size for e in plan.preview_entries if e.name in self.selected_members)
            unp_text = f"{format_bytes(sel_bytes)} (seçilen)"
            count_text = f"{sel_cnt} / {len(plan.preview_entries)} (seçici)"
        else:
            unp_text = (
                format_bytes(plan.total_uncompressed)
                if plan.total_uncompressed is not None
                else tr("lbl_unknown")
            )
            count_text = str(plan.file_count)
        details = (
            f"{tr('lbl_mode')}: {mode_text}\n"
            f"{tr('lbl_target')}: {plan.target_dir}{extra_tool}\n"
            f"{tr('lbl_archive')}: {format_bytes(plan.total_archive_size)}   •   "
            f"{tr('lbl_extract')}: {unp_text}   •   {file_label}: {count_text}\n"
            f"{tr('lbl_free')}: {format_bytes(plan.free_disk_space)}   •   Hole Punch: {hp_label}"
            + (f"   •   {tr('lbl_methods')}: {format_zip_methods(plan.compression_methods)}" if plan.compression_methods else "")
            + f"{warning_line}"
        )
        self.info_var.set(details)

    def start_conversion(self) -> None:
        if not self.plan:
            return

        is_resume = self.plan.resume_journal is not None
        nested_note = (
            tr("confirm_nested_note")
            if self.extract_nested_var.get()
            else ""
        )
        sel_note = (
            tr("confirm_selective_note", n=len(self.selected_members))
            if self.selected_members is not None
            else ""
        )
        archive_password: Optional[str] = None
        if self.plan.is_encrypted:
            dlg = PasswordDialog(self.root, self.plan.parts[0].name, theme_name=self.theme_name)
            if not dlg.result:
                return
            archive_password = dlg.result

        prompt = (
            tr("confirm_resume_prompt", name=self.plan.target_dir.name, sel=sel_note, nested=nested_note)
            if is_resume
            else tr("confirm_start_prompt", count=len(self.plan.parts), name=self.plan.target_dir.name, sel=sel_note, nested=nested_note)
        )
        if not messagebox.askyesno(tr("confirm_title"), prompt):
            return

        self.cancel_event.clear()
        self.rollback_requested.clear()
        self.last_completed_zip = None
        self.start_btn.config(state="disabled")
        self.browse_btn.config(state="disabled")
        self.nested_chk.config(state="disabled")
        self.custom_dir_chk.config(state="disabled")
        self.change_out_btn.config(state="disabled")
        self.cancel_btn.config(state="normal")
        self.preview_btn.config(state="disabled")
        self.rollback_btn.config(
            text=tr("cancel_rollback_btn"),
            state="normal" if (self.plan.mode == "single_zip" and self.selected_members is None) else "disabled",
        )
        self.progress.config(mode="determinate")
        self.progress["value"] = 0
        now_t = time.monotonic()
        self._speed_start_t = now_t
        self._speed_last_t = now_t
        self._speed_last_bytes = 0
        self._speed_ema_bps = 0.0
        self.pct_var.set("%0.0" if self.lang == "tr" else "0.0%")
        self.status_var.set(tr("status_starting"))

        active_plan = self.plan
        do_nested = self.extract_nested_var.get()
        sel_copy = set(self.selected_members) if self.selected_members is not None else None
        do_rust = bool(self.use_rust_engine_var.get())
        self.worker_thread = threading.Thread(
            target=self._run_worker,
            args=(active_plan, do_nested, sel_copy, do_rust, archive_password),
            daemon=True,
        )
        self.worker_thread.start()

    def cancel_conversion(self) -> None:
        self.cancel_event.set()
        self.cancel_btn.config(state="disabled")
        self.rollback_btn.config(state="disabled")
        self.status_var.set(tr("status_pausing"))

    def request_rollback(self) -> None:
        if self.worker_thread and self.worker_thread.is_alive():
            if not messagebox.askyesno(
                tr("confirm_cancel_rb_title"),
                "İşlem durdurulup şimdiye kadar çıkarılan dosyalar tekrar ZIP içine geri yüklenecek "
                "ve çıkarılan klasör temizlenecek.\n\nOnaylıyor musunuz?",
            ):
                return
            self.rollback_requested.set()
            self.cancel_event.set()
            self.cancel_btn.config(state="disabled")
            self.rollback_btn.config(state="disabled")
            self.status_var.set(tr("status_stopping_rb"))
            return

        if self.plan is not None and self.plan.mode == "single_zip" and self.plan.resume_journal is not None:
            anchor = self.plan.parts[0]
            if not messagebox.askyesno(
                tr("rollback_btn"),
                f"Çıkarılan dosyalar '{anchor.name}' içine geri yüklenecek ve çıkarılan klasör temizlenecek.\n\nDevam edilsin mi?",
            ):
                return
            self._start_rollback_worker(mode="partial", anchor=anchor)
            return

        if self.last_output_dir is not None and self.last_completed_zip is not None and self.last_output_dir.exists():
            if not messagebox.askyesno(
                tr("rollback_btn"),
                f"'{self.last_output_dir.name}' klasöründeki dosyalar tekrar '{self.last_completed_zip.name}' "
                "dosyasına geri paketlenecek ve klasör silinecek.\n\nDevam edilsin mi?",
            ):
                return
            self._start_rollback_worker(
                mode="full",
                anchor=self.last_completed_zip,
                folder=self.last_output_dir,
            )

    def _start_rollback_worker(
        self,
        mode: str,
        anchor: Path,
        folder: Optional[Path] = None,
    ) -> None:
        self.start_btn.config(state="disabled")
        self.browse_btn.config(state="disabled")
        self.nested_chk.config(state="disabled")
        self.custom_dir_chk.config(state="disabled")
        self.change_out_btn.config(state="disabled")
        self.cancel_btn.config(state="disabled")
        self.rollback_btn.config(state="disabled")
        self.preview_btn.config(state="disabled")
        self.progress.config(mode="determinate")
        self.progress["value"] = 0
        now_t = time.monotonic()
        self._speed_start_t = now_t
        self._speed_last_t = now_t
        self._speed_last_bytes = 0
        self._speed_ema_bps = 0.0
        self.pct_var.set("%0.0" if self.lang == "tr" else "0.0%")
        self.status_var.set(tr("status_restoring"))

        self.worker_thread = threading.Thread(
            target=self._run_rollback_worker,
            args=(mode, anchor, folder),
            daemon=True,
        )
        self.worker_thread.start()

    def _run_rollback_worker(
        self,
        mode: str,
        anchor: Path,
        folder: Optional[Path],
    ) -> None:
        try:
            if mode == "partial":
                restored = rollback_zip_archive(
                    anchor=anchor,
                    on_progress=lambda ev: self.root.after(0, self._update_progress, ev),
                )
            else:
                assert folder is not None
                restored = repack_folder_to_zip(
                    folder=folder,
                    dest_zip=anchor,
                    on_progress=lambda ev: self.root.after(0, self._update_progress, ev),
                )
            self.root.after(0, self._on_rollback_success, restored)
        except Exception as exc:
            log_event(f"ROLLBACK HATA:\n{traceback.format_exc()}")
            self.root.after(
                0,
                self._on_error,
                tr("rb_err_title"),
                f"Dosyalar ZIP'e geri yüklenemedi:\n{exc}\n\nDetaylı günlük: {get_log_path()}",
            )

    def _on_rollback_success(self, restored_zip: Path) -> None:
        self.progress["value"] = 100
        self.pct_var.set("%100" if self.lang == "tr" else "100%")
        self.status_var.set(tr("rb_done_status", name=restored_zip.name))
        self.metrics_var.set(f"ZIP: {format_bytes(restored_zip.stat().st_size)}")
        self.cancel_btn.config(state="disabled")
        self.rollback_btn.config(state="disabled")
        self.browse_btn.config(state="normal")
        self.nested_chk.config(state="normal")
        self.custom_dir_chk.config(state="normal")
        self.change_out_btn.config(state="normal")
        self.last_completed_zip = None
        self.last_output_dir = None
        self.plan = None
        messagebox.showinfo(
            tr("rb_done_title"),
            tr("rb_done_msg", path=restored_zip),
        )
        if restored_zip.exists():
            try:
                self.load_paths([restored_zip])
            except Exception:
                pass

    def _create_tray_image(self) -> Any:
        ico = find_app_icon_path()
        if ico is not None and PilImage is not None:
            try:
                return PilImage.open(ico).convert("RGBA")
            except Exception:
                pass
        if PilImage is not None:
            return PilImage.new("RGBA", (64, 64), (37, 99, 235, 255))
        return None

    def _ensure_tray_icon(self) -> bool:
        if not HAS_TRAY or pystray is None:
            return False
        if self._tray_icon is not None:
            return True
        try:
            img = self._create_tray_image()
            menu = pystray.Menu(
                pystray.MenuItem(
                    lambda _item: tr("tray_open"),
                    lambda _icon, _item: self.root.after(0, self._restore_from_tray),
                    default=True,
                ),
                pystray.MenuItem(
                    lambda _item: tr("tray_exit"),
                    lambda _icon, _item: self.root.after(0, self._exit_app),
                ),
            )
            self._tray_icon = pystray.Icon("ZipZip", img, "ZipZip", menu)
            self._tray_icon.run_detached()
            return True
        except Exception as exc:
            log_event(f"Sistem tepsisi (tray) başlatılamadı: {exc}")
            self._tray_icon = None
            return False

    def _on_window_close(self) -> None:
        if self._ensure_tray_icon():
            self.root.withdraw()
        else:
            self._exit_app()

    def _restore_from_tray(self) -> None:
        try:
            self.root.deiconify()
            self.root.state("normal")
            self.root.lift()
            self.root.focus_force()
            _apply_win_titlebar_theme(self.root, dark=(self.theme_name == "dark"))
        except Exception:
            pass

    def _exit_app(self) -> None:
        if self._exiting:
            return
        if self.worker_thread and self.worker_thread.is_alive():
            self._restore_from_tray()
            if not messagebox.askyesno(tr("tray_exit_busy_title"), tr("tray_exit_busy_msg")):
                return
            self.cancel_event.set()
        self._exiting = True
        if self._tray_icon is not None:
            try:
                self._tray_icon.stop()
            except Exception:
                pass
            self._tray_icon = None
        try:
            self.root.destroy()
        except Exception:
            pass

    def _on_tk_exception(self, exc_type: Any, exc_value: Any, exc_tb: Any) -> None:
        tb_text = "".join(traceback.format_exception(exc_type, exc_value, exc_tb))
        log_event(f"TKINTER HATA:\n{tb_text}")
        messagebox.showerror(tr("ui_err_title"), tr("ui_err_msg", err=exc_value))

    def open_log_file(self) -> None:
        lp = get_log_path()
        if not lp.exists():
            log_event("Log dosyası kullanıcı tarafından açıldı.")
        try:
            if sys.platform == "win32":
                os.startfile(str(lp))  # type: ignore[attr-defined]
            else:
                messagebox.showinfo(tr("log_btn"), str(lp))
        except Exception as exc:
            messagebox.showinfo(tr("log_btn"), tr("log_loc_msg", path=f"{lp}\n\n({exc})"))

    def _run_worker(
        self,
        plan: ArchivePlan,
        extract_nested: bool,
        selected_members: Optional[set[str]] = None,
        use_rust_engine: bool = True,
        password: Optional[str] = None,
    ) -> None:
        try:
            log_event("Worker thread başladı.")
            output_dir = execute_plan(
                plan=plan,
                on_progress=lambda ev: self.root.after(0, self._update_progress, ev),
                cancel_event=self.cancel_event,
                extract_nested=extract_nested,
                selected_members=selected_members,
                use_rust_engine=use_rust_engine,
                password=password,
            )
            log_event(f"Worker başarıyla tamamlandı: {output_dir}")
            self.root.after(0, self._on_success, output_dir)
        except InterruptedError as exc:
            if self.rollback_requested.is_set() and plan.mode == "single_zip":
                log_event("İptal + Geri Alma istendi; rollback_zip_archive başlatılıyor...")
                try:
                    restored = rollback_zip_archive(
                        anchor=plan.parts[0],
                        on_progress=lambda ev: self.root.after(0, self._update_progress, ev),
                    )
                    self.root.after(0, self._on_rollback_success, restored)
                    return
                except Exception as rb_exc:
                    log_event(f"OTOMATİK ROLLBACK HATA:\n{traceback.format_exc()}")
                    self.root.after(
                        0,
                        self._on_error,
                        tr("rb_err_title"),
                        f"İşlem durduruldu ancak ZIP'e geri alma başarısız oldu:\n{rb_exc}",
                    )
                    return
            log_event(f"Worker durduruldu: {exc}")
            self.root.after(0, self._on_error, tr("paused_title"), str(exc))
        except Exception as exc:
            log_event(f"WORKER HATA:\n{traceback.format_exc()}")
            self.root.after(
                0,
                self._on_error,
                tr("conv_err_title"),
                f"{exc}\n\nDetaylı günlük: {get_log_path()}",
            )

    def _update_progress(self, ev: ProgressEvent) -> None:
        if ev.total_uncompressed > 0:
            pct = min(100.0, (ev.extracted_bytes / ev.total_uncompressed) * 100.0)
        elif ev.total_files > 0:
            pct = min(100.0, (ev.done_files / ev.total_files) * 100.0)
        else:
            pct = 100.0

        now_t = time.monotonic()
        if self._speed_start_t <= 0.0:
            self._speed_start_t = now_t
            self._speed_last_t = now_t
            self._speed_last_bytes = ev.extracted_bytes

        done_bytes = ev.extracted_bytes
        if done_bytes == 0 and ev.initial_archive_size > ev.current_archive_size:
            done_bytes = ev.initial_archive_size - ev.current_archive_size

        dt = now_t - self._speed_last_t
        if dt >= 0.25 and done_bytes >= self._speed_last_bytes:
            inst_bps = (done_bytes - self._speed_last_bytes) / dt
            if self._speed_ema_bps <= 0.0:
                self._speed_ema_bps = inst_bps
            else:
                self._speed_ema_bps = 0.25 * inst_bps + 0.75 * self._speed_ema_bps
            self._speed_last_t = now_t
            self._speed_last_bytes = done_bytes

        speed_bps = self._speed_ema_bps
        if speed_bps <= 0.0 and (now_t - self._speed_start_t) >= 0.3 and done_bytes > 0:
            speed_bps = done_bytes / (now_t - self._speed_start_t)

        pct_str = f"%{pct:4.1f}" if self.lang == "tr" else f"{pct:4.1f}%"
        if speed_bps > 0.0:
            parts = [pct_str, format_speed(speed_bps)]
            rem_bytes = max(0, ev.total_uncompressed - ev.extracted_bytes)
            if rem_bytes > 0 and pct < 99.9:
                eta_str = format_eta(rem_bytes / speed_bps)
                if eta_str:
                    parts.append(eta_str)
            self.pct_var.set("  •  ".join(parts))
        else:
            self.pct_var.set(pct_str)

        self.progress["value"] = pct
        short_name = (
            ev.current_name
            if len(ev.current_name) <= 44
            else "..." + ev.current_name[-41:]
        )
        self.status_var.set(f"[{ev.done_files}/{ev.total_files}] {short_name}")

        freed = max(0, ev.initial_archive_size - ev.current_archive_size)
        self.metrics_var.set(
            tr(
                "metrics_fmt",
                rem=format_bytes(ev.current_archive_size),
                freed=format_bytes(freed),
            )
        )

    def _on_success(self, output_dir: Path) -> None:
        self.progress["value"] = 100
        self.pct_var.set("%100" if self.lang == "tr" else "100%")
        self.status_var.set(tr("status_done_prefix", name=output_dir.name))
        self.metrics_var.set(tr("metrics_done"))
        self.cancel_btn.config(state="disabled")
        self.browse_btn.config(state="normal")
        self.nested_chk.config(state="normal")
        self.custom_dir_chk.config(state="normal")
        self.change_out_btn.config(state="normal")
        completed_zip = (
            self.plan.parts[0]
            if (self.plan is not None and self.plan.mode == "single_zip" and self.selected_members is None)
            else None
        )
        self.last_output_dir = output_dir
        self.last_completed_zip = completed_zip
        self.plan = None
        self._drop_title_main = tr("drop_main")
        self._drop_title_sub = tr("drop_sub")
        self._draw_drop_zone()
        self.rollback_btn.config(
            text=tr("rollback_btn"),
            state="normal" if completed_zip is not None else "disabled",
        )
        messagebox.showinfo(
            tr("done_title"),
            tr("done_msg", path=output_dir),
        )
        # İşlem tamamlandıktan sonra bilgi kartını, ilerleme çubuğunu ve alt durum yazısını temizle
        self.info_var.set(tr("info_empty"))
        self.progress["value"] = 0
        self.pct_var.set("")
        self.status_var.set(tr("ready"))
        self.metrics_var.set("")

    def _on_error(self, title: str, message: str) -> None:
        self.status_var.set(message[:90])
        self.cancel_btn.config(state="disabled")
        self.browse_btn.config(state="normal")
        self.nested_chk.config(state="normal")
        self.custom_dir_chk.config(state="normal")
        self.change_out_btn.config(state="normal")
        self.start_btn.config(state="disabled")
        self.rollback_btn.config(state="disabled")
        messagebox.showwarning(title, message)
        if self.plan is not None:
            alive_parts = [p for p in self.plan.parts if p.exists()]
            if alive_parts:
                try:
                    self.load_paths(alive_parts)
                except Exception:
                    pass

    def run(self) -> None:
        self.root.mainloop()


def main() -> None:
    initial_paths = [Path(arg) for arg in sys.argv[1:]] if len(sys.argv) > 1 else None
    app = InPlaceUnzipApp(initial_paths=initial_paths)
    app.run()


if __name__ == "__main__":
    main()