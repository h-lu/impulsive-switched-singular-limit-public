"""Rebuild under a fresh local directory, without modifying the reference outputs.

A run starts with TeX, Python and the small rational pair as inputs. It
generates the examples before running the regression tests or typesetting.
All calculations are local. Results are compared byte for byte, including
the output of two independent precision settings for both period checks.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EPOCH = "1798070400"  # 2026-12-24 00:00:00 UTC
EXAMPLES = ("oscillator.json", "continuous.json", "timing.json", "phase.csv", "periods.csv",
            "certificate.txt", "finite-words.txt", "decision-digests.json", "stable-phase.txt",
            "rates.txt", "timing-digests.json", "timing-period.txt", "fast-lyapunov.json")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def compare(source, other, label):
    if source.read_bytes() != other.read_bytes():
        raise RuntimeError(f"byte mismatch for {label}\n"
                           f"{source} {digest(source)}\n{other} {digest(other)}")
    print(f"MATCH  {digest(source)}  {label}", flush=True)


def check_typesetting(where):
    log = (where/"build/paper.log").read_text(encoding="utf-8", errors="replace")
    bad = [s for s in log.splitlines()
           if re.search(r"^!|Warning:|Overfull|undefined references|undefined citations|Missing character", s)]
    bad.extend(s for s in log.splitlines() if "pdftex warning" in s.lower())
    if bad:
        raise RuntimeError("LaTeX diagnostics\n" + "\n".join(bad))
    print("Class pagination diagnostics", [s for s in log.splitlines() if "Underfull" in s])
    contents = (where/"build/paper.txt").read_text(encoding="utf-8")
    if "??" in contents or "\ufffd" in contents:
        raise RuntimeError("missing reference or glyph in extracted text")
    if len(contents.split("\f")) < 2:
        raise RuntimeError("no pages in extracted text")
    # Poppler's last columns are emb, sub, uni, object ID.
    table = (where/"build/fonts.txt").read_text(encoding="utf-8").splitlines()[2:]
    if not table or any(line.split()[-5] != "yes" or "Type 3" in line for line in table):
        raise RuntimeError("missing or bitmap PDF fonts")
    print(f"PDF pages {contents.count(chr(12))}, embedded fonts {len(table)}", flush=True)


def rebuild(where, compare_pdf=True):
    (where/"build").mkdir()
    (where/"checks").mkdir()
    (where/"examples").mkdir()
    (where/"figures").mkdir()
    for source in (ROOT/"checks").glob("*.py"):
        shutil.copyfile(source, where/"checks"/source.name)
    shutil.copyfile(ROOT/"paper.tex", where/"paper.tex")
    shutil.copyfile(ROOT/"figures/window.tex", where/"figures/window.tex")
    shutil.copytree(ROOT/"paper", where/"paper")
    pair = "examples/rational-pair.json"
    shutil.copyfile(ROOT/pair, where/pair)
    env = dict(os.environ, MPLCONFIGDIR=str(where/"build/mpl"),
               PYTHONHASHSEED="0", PYTHONDONTWRITEBYTECODE="1", PYTHONOPTIMIZE="",
               SOURCE_DATE_EPOCH=EPOCH, TZ="UTC", OPENBLAS_NUM_THREADS="1",
               MKL_NUM_THREADS="1", OMP_NUM_THREADS="1")

    def call(*args, log=None):
        print("+", *args, flush=True)
        if log is None:
            subprocess.run(args, cwd=where, check=True, env=env)
            return
        target = where/"build"/log
        with target.open("wb") as stream:
            result = subprocess.run(args, cwd=where, env=env, stdout=stream,
                                    stderr=subprocess.STDOUT)
        if result.returncode:
            print(target.read_text(encoding="utf-8", errors="replace")[-1600:])
            raise RuntimeError(f"{args[0]} failed, see {target}")

    python = sys.executable
    call(python, "checks/model.py", "examples/oscillator.json")
    call(python, "checks/continuous.py", "examples/continuous.json")
    call(python, "checks/timing.py", "examples/timing.json")
    call(python, "checks/decision.py", pair, "examples/decision-digests.json",
         "--systems", "build/threshold-examples")
    call(python, "checks/timing.py", "examples/timing-digests.json", "--pair", pair,
         "--systems", "build/threshold-examples")
    shutil.copytree(where/"build/threshold-examples", where/"examples/threshold-examples")
    call(python, "-S", "checks/exact_data.py", "--output", "examples/fast-lyapunov.json")
    call(python, "checks/certify.py", "examples/certificate.txt")
    call(python, "checks/stable_phase.py", "examples/stable-phase.txt")
    call(python, "checks/oscillator_rate.py", "examples/rates.txt")
    call(python, "checks/oscillator_rate.py", "build/rates320.txt", "--bits", "320")
    compare(where/"examples/rates.txt", where/"build/rates320.txt", "192 vs 320 bits")
    call(python, "checks/profile.py", "figures/phase.pdf", "examples/phase.csv")
    call(python, "checks/period.py", "examples/periods.csv", "--digits", "70")
    call(python, "checks/period.py", "build/periods90.csv", "--digits", "90")
    compare(where/"examples/periods.csv", where/"build/periods90.csv", "70 vs 90 decimal digits")
    call(python, "checks/interval_periods.py", "examples/finite-words.txt", "--bits", "512")
    call(python, "checks/interval_periods.py", "build/balls720.txt", "--bits", "720")
    compare(where/"examples/finite-words.txt", where/"build/balls720.txt", "512 vs 720 bits")
    call(python, "checks/timing_period.py", "examples/timing-period.txt", "--bits", "512")
    call(python, "checks/timing_period.py", "build/timing720.txt", "--bits", "720")
    compare(where/"examples/timing-period.txt", where/"build/timing720.txt",
            "two spacings, 512 vs 720 bits")
    for name in EXAMPLES:
        compare(ROOT/"examples"/name, where/"examples"/name, "examples/"+name)
    for listing in ("decision-digests.json", "timing-digests.json"):
        entries = json.loads((where/"examples"/listing).read_bytes())["systems"]
        for item in entries:
            name = item["file"]
            rebuilt = where/"build/threshold-examples"/name
            if digest(rebuilt) != item["sha256"]:
                raise RuntimeError(f"bad reconstructed digest for {name}")
            compare(ROOT/"examples/threshold-examples"/name, rebuilt,
                    "examples/threshold-examples/"+name)
    compare(ROOT/"figures/phase.pdf", where/"figures/phase.pdf", "figures/phase.pdf")
    call(python, "-m", "unittest", "discover", "-s", "checks", "-v", log="tests.log")
    print((where/"build/tests.log").read_text(encoding="utf-8").strip(), flush=True)
    call("latexmk", "-pdf", "-outdir=build", "-interaction=nonstopmode",
         "-halt-on-error", "paper.tex", log="latexmk.log")
    call("pdftotext", "-layout", "build/paper.pdf", "build/paper.txt")
    call("pdffonts", "build/paper.pdf", log="fonts.txt")
    call("pdfinfo", "build/paper.pdf", log="pdfinfo.txt")
    check_typesetting(where)
    if compare_pdf:
        compare(ROOT/"paper.pdf", where/"build/paper.pdf", "paper.pdf")
    else:
        print("Explicit diagnostic mode. No comparison against the reference paper.pdf.")
    print("All requested reconstruction checks passed.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no-pdf-comparison", action="store_true",
                        help="test a new draft before its reference PDF is exported")
    args = parser.parse_args()
    (ROOT/"build").mkdir(exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="reproduction-", dir=ROOT/"build"))
    print("Clean working directory", out, flush=True)
    rebuild(out, not args.no_pdf_comparison)
