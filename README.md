
  ZipZip — How to Use (Windows)


In-place ZIP / Split-ZIP / RAR converter that extracts huge archives
back-to-front without needing 2x disk space.

1. QUICK START
- Double-click "ZipZip.exe" to launch (no installation or extra files needed).
- Drag and drop any .zip, .zip.001, or .rar archive onto the window.
- Click "Convert to Folder" to extract while shrinking the archive in real time.

2. KEY FEATURES
- Instant NTFS Disk Space Reclamation:
  Uses FSCTL_SET_ZERO_DATA (hole punching), SetEndOfFile, and
  SetFileInformationByHandle (FileAllocationInfo), plus automatic
  handle refresh if Windows/antivirus holds onto freed clusters.
- Embedded Rust Turbo Engine (hatchzip.exe):
  Uses multi-threaded Rust extraction (rayon + zlib-rs + crc32fast)
  for maximum speed, with a built-in Python parallel fallback engine.
- Encrypted Archives:
  Built-in password prompt with show/hide toggle; passwords are verified
  before modifying the archive and are never written to logs.
- Crash Recovery & Rollback to ZIP:
  Pause or resume safely after interruptions, or cancel and restore
  extracted files back into the original .zip.
- Bi-Directional Drag & Drop Preview:
  Preview archive contents, selectively extract files, drag files out to
  shrink the archive, or drop external files into archive folders.
- Live Speed, ETA & Themes:
  Real-time extraction speed (MB/s or GB/s), estimated time remaining,
  Dark/Light mode, and instant English / Turkish (EN / TR) switching.
  Settings and logs are stored cleanly in %APPDATA%\ZipZip.

3. OPTIONAL EXTERNAL TOOLS
- For .rar extraction and in-place .rar editing, WinRAR (UnRAR.exe / Rar.exe)
  or 7-Zip (7z.exe) is supported automatically if installed.

4. SOURCE CODE & LICENSES
- Full Python source code is included in "inplace_unzip_app.py".
- See "LICENSE" and "THIRD_PARTY_LICENSES.txt" for licensing details.

5. SUPPORT & CONTACT
- If you run into any issues, bugs, or have questions, feel free to
  reach out on Discord: "fixdag"

 **Note on Disk Space:** Even though ZipZip shrinks and deletes the archive in real time as it extracts, you may still notice your used disk space increase. This is completely normal — heavily compressed files
 (such as Zstandard or Deflate game assets) naturally take up more space once uncompressed than they did inside the archive.
============================================================
