"""Check the self-contained source tree offline with the standard library."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit


ROOT = Path(__file__).resolve().parents[1]
LINK = re.compile(r"\[[^]\n]*\]\(([^()\s]+)\)")
# The original signed manuscript fixes these source lines exactly.
LOCKED = ("\\title", "\\author", "\\thanks", "\\date", "OpenAI",
          "\\usepackage[a4", "\\hypersetup", " pdf")
LOCK_DIGEST = "7fe01b900ff90a68624c08fb718035437029e080133544842f82ac5c9128ff88"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify_manuscript():
    root = (ROOT / "paper.tex").read_text(encoding="utf-8")
    fields = "\n".join(line for line in root.splitlines() if line.startswith(LOCKED))
    require(sha256(fields.encode()).hexdigest() == LOCK_DIGEST,
            "title, identity, date, geometry, PDF metadata or AI declaration changed")
    print("Title, identity, date, geometry, PDF metadata and AI declaration unchanged.")
    paths = {p.relative_to(ROOT).as_posix() for p in (ROOT / "paper").glob("*.tex")}
    paths.add("figures/window.tex")
    text = "\n".join([root, *((ROOT / f).read_text(encoding="utf-8")
                             for f in sorted(paths))])
    inputs = re.findall(r"\\input\{([^}]+)\}", text)
    require(Counter(f if f.endswith(".tex") else f + ".tex" for f in inputs)
            == Counter(paths), "inconsistent TeX inputs")
    images = re.findall(r"\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}", text)
    require(images == ["figures/phase.pdf"], "unexpected external graphics")
    labels = re.findall(r"\\label\{([^}]+)\}", text)
    refs = re.findall(r"\\(?:eq)?ref\*?\{([^}]+)\}", text)
    require(len(labels) == len(set(labels)), "repeated label")
    unknown = set(refs) - set(labels)
    require(not unknown, f"unknown references {unknown}")
    items = re.findall(r"\\bibitem\{([^}]+)\}", text)
    citations = re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", text)
    keys = {s.strip() for entry in citations for s in entry.split(",")}
    require(len(items) == len(set(items)) and keys == set(items), "bibliography mismatch")
    require("https://hexagonmath.org/pdf/2612.06769v1" in text and
            "https://doi.org/10.5281/zenodo.25581863" in text, "public DAE reference missing")
    print(f"Verified {len(inputs)} TeX inputs, {len(labels)} labels, "
          f"{len(refs)} references, {len(citations)} citations and {len(items)} entries.")


def verify_links():
    paths = {row.split(maxsplit=1)[1]
             for row in (ROOT / "MANIFEST.sha256").read_text(encoding="utf-8").splitlines()}
    paths.add("MANIFEST.sha256")
    count = 0
    for name in sorted(paths):
        if not name.endswith(".md"):
            continue
        document = ROOT / name
        content = document.read_text(encoding="utf-8")
        for url in LINK.findall(content):
            parsed = urlsplit(url)
            if parsed.scheme or not parsed.path:
                continue
            target = (document.parent / unquote(parsed.path)).resolve().relative_to(ROOT)
            key = target.as_posix()
            require(key in paths or any(item.startswith(key + "/") for item in paths),
                    f"missing local target {url} in {name}")
            count += 1
    print(f"Checked {count} relative Markdown links against packaged paths.")


if __name__ == "__main__":
    verify_manuscript()
    verify_links()

