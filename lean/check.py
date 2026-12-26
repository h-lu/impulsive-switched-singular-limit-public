"""Offline checks on the published sources. Use --axioms after a Lake build."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parent
FROZEN = [
    ("1_1", "08c7c019e0ce40f6bd2a6920781838780b2c73add946124680138607818e12a7"),
    ("1_3", "70857ce5757688cf7219ebdd5eaa2d0dcb8e772f85446a409a558ca13fbb6d72"),
    ("4_3", "954ff5097167ae5db68741d1c66f0af350a9461ae29cad0dfcf5d50ca88ad722"),
]
TARGETS = ["Impulsive.theorem_" + n for n, _ in FROZEN]
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def source(name):
    return (ROOT / name).read_text(encoding="utf-8")


def frozen_statements():
    # Split out the shared model, reduced system, and three local sections.
    text = source("Results/Challenge.lean")
    head, body = text.split("namespace Impulsive\n\nsection\n")
    sections = body.removesuffix("\nend\n\nend Impulsive\n").split("\nend\n\nsection\n")
    require(len(sections) == 5, "unexpected statement layout")
    # Recover only the former proofs of the two index/positivity obligations.
    sections[0] = sections[0].replace("Nat.add_lt_of_lt_sub' j.isLt", "by omega")
    sections[4] = sections[4].replace("Nat.ne_zero_of_lt (show 1 < d from hd)", "by omega")
    imports, doc = head.split("\n\n", 1)
    require(len(imports.splitlines()) == 11, "unexpected import list")
    solution = source("Results/Solution.lean")
    for index, (num, digest) in enumerate(FROZEN):
        keep = [range(8), range(7), [*range(7), 8, 9, 10]][index]
        pieces = [[0, 1, 2], [0, 1, 3], [0, 4]][index]
        original = "\n".join(imports.splitlines()[i] for i in keep)
        original += "\n\n" + doc + "namespace Impulsive\n\nsection\n"
        original += "\nend\n\nsection\n".join(sections[i] for i in pieces)
        original += "\nend\n\nend Impulsive\n"
        require(sha256(original.encode()).hexdigest() == digest, f"changed challenge {num}")
        name = "theorem theorem_" + num + " :"
        signature = name + original.split(name)[1].split(" := by sorry")[0]
        require(solution.count("public " + signature + " :=") == 1, f"signature drift {num}")
        print(f"Frozen {num}  {digest}")
    defs, count = re.subn(r"\n/-- Theorem .*? := by sorry\n", "\n", text, flags=re.S)
    require(count == 3 and defs == source("Results/ExactDefs.lean"), "different proof definitions")
    require(len(text.encode()) <= 102400 and len(text.splitlines()) <= 1000, "challenge size")


def check_files():
    cfg = json.loads(source("comparator.json"))
    require(cfg == {"challenge_module": "Results.Challenge", "solution_module": "Results.Solution",
                    "theorem_names": TARGETS, "permitted_axioms": AXIOMS}, "unexpected comparator config")
    require(source("lean-toolchain").strip() == "leanprover/lean4:" +
            json.loads(source("version.json"))["lean"], "version badge drift")
    lock = json.loads(source("lake-manifest.json"))
    deps = tomllib.loads(source("lakefile.toml"))["require"]
    require(len(deps) == 1 and deps[0]["name"] == "mathlib", "unexpected direct dependency")
    for package in lock["packages"]:
        require(package["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", package["rev"])
                and re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+", package["url"]),
                "unpinned dependency")
    math = next(p for p in lock["packages"] if p["name"] == "mathlib")
    require((math["rev"], math["url"]) == (deps[0]["rev"], deps[0]["git"]), "Mathlib pin")
    files = [p for folder in ROOT.iterdir() if folder.is_dir() and not folder.name.startswith(".")
             for p in folder.rglob("*.lean")] + list(ROOT.glob("*.lean"))
    for path in files:
        text = source(path)
        require(not path.is_symlink() and text.startswith("module\n")
                and len(text.splitlines()) <= 10000, str(path))
        if path != ROOT / "Results/Challenge.lean":
            require(not re.search(r"\b(sorry|admit|axiom|sorryAx|native_decide|ofReduceBool|"
                                  r"implemented_by|unsafe|extern|addDecl|run_cmd)\b", text), str(path))
            require("import Results.Challenge" not in text, str(path))
    print(f"Checked {len(files)} Lean files and {len(lock['packages'])} pins.")


def check_axioms():
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        probe = Path(tmp) / "Dependencies.lean"
        probe.write_text("module\nimport Results.Solution\n" +
                         "".join("#print axioms " + name + "\n" for name in TARGETS))
        report = subprocess.check_output(["lake", "env", "lean", str(probe)], cwd=ROOT, text=True)
    print(report, end="")
    for name in TARGETS:
        found = re.findall(r"'" + re.escape(name) + r"' depends on axioms: \[(.*?)\]", report)
        require(len(found) == 1 and set(found[0].split(", ")) == set(AXIOMS), name)


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--axioms"]), "usage: python3 check.py [--axioms]")
    frozen_statements()
    check_files()
    if sys.argv[1:]:
        check_axioms()
