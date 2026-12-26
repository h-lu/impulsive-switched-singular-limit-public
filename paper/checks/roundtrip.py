"""Verify a locally generated archive using a fresh extraction and rebuild."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tempfile
from zipfile import ZipFile

from package import ARCHIVE, ARTIFACTS, BASENAME, MANIFEST, ROOT, checksum_table, inputs


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def check():
    report = []

    def record(line):
        report.append(line)
        print(line, flush=True)

    files = inputs()
    require(checksum_table(files) == MANIFEST.read_bytes(), "project manifest has changed")
    require(checksum_table([ARCHIVE, MANIFEST, ROOT / "paper.pdf"]) ==
            (ARTIFACTS / "SHA256SUMS").read_bytes(), "archive checksum mismatch")
    record(f"ZIP SHA-256 {sha256(ARCHIVE.read_bytes()).hexdigest()}")
    record(f"Root manifest SHA-256 {sha256(MANIFEST.read_bytes()).hexdigest()}")
    record(f"Paper SHA-256 {sha256((ROOT / 'paper.pdf').read_bytes()).hexdigest()}")
    (ROOT / "build").mkdir(exist_ok=True)
    temp = Path(tempfile.mkdtemp(prefix="archive-test-", dir=ROOT / "build"))
    base = temp / BASENAME
    with ZipFile(ARCHIVE) as archive:
        entries = sorted([*files, MANIFEST])
        expected = [BASENAME + "/" + p.relative_to(ROOT).as_posix() for p in entries]
        require(sorted(archive.namelist()) == sorted(expected), "unexpected member")
        require(archive.testzip() is None, "invalid zip")
        for file, name in zip(entries, expected):
            require(archive.read(name) == file.read_bytes(), f"mismatch for {name}")
        archive.extractall(temp)
    record(f"{len(entries)} archive entries verified and extracted to a fresh directory.")

    # Separate invocations avoid GNU make's suppression of repeated targets.
    for index, target in enumerate(("verify", "decisions", "reproduce", "package"), 1):
        output = temp / f"{index}-{target}.log"
        with output.open("wb") as stream:
            result = subprocess.run(["make", target], cwd=base, stdout=stream,
                                    stderr=subprocess.STDOUT)
        if result.returncode:
            print(output.read_text(encoding="utf-8", errors="replace")[-2500:])
            raise RuntimeError(f"see {output}")
        record(f"PASS  make {target}")
        if target == "reproduce":
            text = output.read_text(encoding="utf-8")
            for line in text.splitlines():
                if re.match(r"^Ran \d+ tests|^OK$|^PDF pages|^Certified |^\d+ scripts passed", line):
                    record("      " + line)
            record(f"      {text.count('MATCH  ')} successful byte comparisons")
    second = base / "artifacts" / ARCHIVE.name
    require(ARCHIVE.read_bytes() == second.read_bytes(), "different rebuilt archive")
    record("The extracted project rebuilt the original ZIP byte for byte.")
    (ARTIFACTS / "portable-check.txt").write_text("\n".join(report) + "\n", encoding="utf-8")


if __name__ == "__main__":
    check()
