"""Create the manuscript and reproduction archive from an explicit file list.

Only the reference PDF and figure are prebuilt.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from tempfile import NamedTemporaryFile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "MANIFEST.sha256"
ARTIFACTS = ROOT / "artifacts"
BASENAME = "impulsive-switched-singular-limit"
ARCHIVE = ARTIFACTS / (BASENAME + "-reproduction.zip")
FILES = ("LICENSE", "CC-BY-4.0.txt", "README.md", "SOURCE-CHECK.md", "paper.tex", "paper.pdf",
         "Makefile", "requirements.txt", "figures/phase.pdf", "figures/window.tex")
PATTERNS = ("paper/*.tex", "checks/*.py", "examples/*.json", "examples/*.csv",
            "examples/*.txt", "examples/*.md", "examples/threshold-examples/*.json")


def relative(path):
    return path.relative_to(ROOT).as_posix()


def inputs():
    paths = {ROOT / name for name in FILES}
    for pattern in PATTERNS:
        for file in ROOT.glob(pattern):
            if file.is_symlink():
                raise ValueError(f"unexpected symbolic link {file}")
            if not file.is_file() or "__pycache__" in file.parts:
                continue
            paths.add(file)
    for file in paths:
        if file.resolve() != file or not file.is_file():
            raise ValueError(f"unexpected file {file}")
    return sorted(paths, key=relative)


def checksum_table(paths):
    return "".join(f"{sha256(p.read_bytes()).hexdigest()}  {relative(p)}\n"
                   for p in paths).encode("utf-8")


def check_or_write_manifest(paths, write=False):
    table = checksum_table(paths)
    if write:
        MANIFEST.write_bytes(table)
    if not MANIFEST.exists() or MANIFEST.read_bytes() != table:
        raise RuntimeError("The file selection or contents differ from MANIFEST.sha256")
    print(f"Verified all {len(paths)} project files in the manifest.")


def package(paths):
    ARTIFACTS.mkdir(exist_ok=True)
    # Fixed metadata and byte order make repeated local builds comparable.
    entries = sorted([MANIFEST, *paths], key=relative)
    with NamedTemporaryFile(dir=ARTIFACTS, delete=False, suffix=".zip") as tmp:
        with ZipFile(tmp, "w") as out:
            for file in entries:
                item = ZipInfo(BASENAME + "/" + relative(file), (2026, 12, 24, 0, 0, 0))
                item.create_system = 3
                item.external_attr = 0o100600 << 16
                out.writestr(item, file.read_bytes(), compress_type=ZIP_DEFLATED,
                             compresslevel=9)
    with ZipFile(tmp.name) as stored:
        names = [BASENAME + "/" + relative(p) for p in entries]
        if names != stored.namelist() or stored.testzip() is not None:
            raise RuntimeError("Archive structure or CRC check failed")
        for file, name in zip(entries, names):
            if stored.read(name) != file.read_bytes():
                raise RuntimeError(f"Archive mismatch for {name}")
    check_or_write_manifest(paths)
    Path(tmp.name).replace(ARCHIVE)
    table = checksum_table([ARCHIVE, MANIFEST, ROOT / "paper.pdf"])
    (ARTIFACTS / "SHA256SUMS").write_bytes(table)
    print(f"Checked {len(entries)} archive entries.")
    print(table.decode(), end="")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write-manifest", action="store_true",
                      help="write a new checksum table for the selected project files")
    mode.add_argument("--verify", action="store_true", help="check the manifest only")
    args = parser.parse_args()
    paths = inputs()
    check_or_write_manifest(paths, write=args.write_manifest)
    if not args.verify and not args.write_manifest:
        package(paths)


if __name__ == "__main__":
    main()
