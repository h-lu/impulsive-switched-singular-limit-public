"""Independent checks of the physical JSON files using only rational arithmetic.

The mode generators and resets are read as supplied. This script does not
import the construction code, SymPy or NumPy. Each irreducible coordinate
block of the fast matrix receives a rational Lyapunov certificate.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "examples"
MARGIN = F(1, 4)


def require(test, message):
    if not test:
        raise ValueError(message)


def read_matrix(payload, dimension):
    require(payload["shape"] == [dimension, dimension], "incorrect matrix dimensions")
    rows = [dict() for _ in range(dimension)]
    for i, j, value in payload["nonzero"]:
        require(type(i) is int and type(j) is int and 0 <= i < dimension and 0 <= j < dimension,
                "entry outside matrix")
        require(isinstance(value, str) and j not in rows[i], "invalid or duplicate entry")
        rational = F(value)
        require(rational != 0 and str(rational) == value, "expected a nonzero reduced rational")
        rows[i][j] = rational
    return rows


def product_row(row, matrix):
    out = {}
    for k, v in row.items():
        for j, entry in matrix[k].items():
            out[j] = out.get(j, 0) + v * entry
    return {j: v for j, v in out.items() if v}


def components(matrix):
    """Strong components of the directed nonzero pattern, ordered by first vertex."""
    backward = [[] for _ in matrix]
    for i, row in enumerate(matrix):
        for j in row:
            backward[j].append(i)

    def reach(index, graph):
        seen = {index}
        stack = [index]
        while stack:
            for neighbor in graph[stack.pop()]:
                if neighbor not in seen:
                    stack.append(neighbor)
                    seen.add(neighbor)
        return seen

    done = set()
    for index in range(len(matrix)):
        if index not in done:
            group = sorted(reach(index, matrix) & reach(index, backward))
            done.update(group)
            yield tuple(tuple(matrix[i].get(j, F(0)) for j in group) for i in group)


def solve(rows):
    """Exact elimination on an augmented square linear system."""
    size = len(rows)
    for i in range(size):
        pivot = next((k for k in range(i, size) if rows[k][i]), None)
        require(pivot is not None, "singular Lyapunov equation")
        rows[i], rows[pivot] = rows[pivot], rows[i]
        divisor = rows[i][i]
        rows[i] = [v / divisor for v in rows[i]]
        for k, row in enumerate(rows):
            if k != i and row[i]:
                rows[k] = [a - row[i] * b for a, b in zip(row, rows[i])]
    return [row[-1] for row in rows]


def verify_lyapunov(D, H):
    """Check H>0 by Schur complements and the shifted equation entry by entry."""
    n = len(D)
    require(len(H) == n and all(len(row) == n for row in H), "incorrect certificate shape")
    for i in range(n):
        for j in range(n):
            require(H[i][j] == H[j][i], "nonsymmetric certificate")
            val = sum(D[k][i] * H[k][j] + H[i][k] * D[k][j] for k in range(n))
            require(val + 2 * MARGIN * H[i][j] == -int(i == j), "Lyapunov residual")
    block = H
    while block:
        pivot = block[0][0]
        require(pivot > 0, "nonpositive Schur pivot")
        block = [[row[j] - row[0] * block[0][j] / pivot for j in range(1, len(block))]
                 for row in block[1:]]


@lru_cache(maxsize=None)
def certificate(D):
    """Solve for the upper triangle of H and check the entire equation."""
    n = len(D)
    pairs = [(i, j) for i in range(n) for j in range(i, n)]
    index = {(i, j): k for k, (i, j) in enumerate(pairs)}
    index.update({(j, i): index[i, j] for i, j in pairs})
    equations = []
    for i, j in pairs:
        row = [F(0)] * len(pairs)
        row[index[i, j]] = 2 * MARGIN
        for k in range(n):
            row[index[k, j]] += D[k][i]
            row[index[i, k]] += D[k][j]
        equations.append(row + [F(-int(i == j))])
    values = solve(equations)
    H = tuple(tuple(values[index[i, j]] for j in range(n)) for i in range(n))
    verify_lyapunov(D, H)
    return H


def entries(matrix):
    return [[str(v) for v in row] for row in matrix]


def prove_model(data, store, expected_modes, extra_scalar):
    d, ell = data["d"], data["ell"]
    fast = d - ell
    require(0 < fast <= ell and ell - fast == int(extra_scalar), "unexpected split")
    require(data["P"] == "identity", "unexpected coordinate map")
    # The graph sends (y, optional scalar) to (y, optional scalar, -y).
    J = [{i: F(1)} for i in range(ell)] + [{i: F(-1)} for i in range(fast)]
    reduced = [{i: F(-1) if i < fast else F(-1, 2)} for i in range(ell)]
    target = reduced + [{} for _ in range(fast)]
    records = []
    if expected_modes == 4:
        require(data["R"] == "identity", "expected continuous modes")
        flows = data["modes"]
        require([(m["sign"], m["kind"]) for m in flows] ==
                [("+", 0), ("-", 0), ("+", 1), ("-", 1)], "unexpected mode list")
        ranks = [d] * 4
    else:
        flows = [data]
        require(len(data["R"]) == expected_modes, "wrong number of resets")
        resets = [read_matrix(matrix, d) for matrix in data["R"]]
        ranks = []
        for i, R in enumerate(resets):
            require(all(not product_row(row, J) for row in R), "reset does not annihilate graph")
            for j, S in enumerate(resets):
                expected = resets[max(i, j)]
                require(all(product_row(row, S) == target_row for row, target_row in zip(R, expected)),
                        "projection multiplication table failed")
            rank = sum(row.get(k, 0) for k, row in enumerate(R))
            require(0 < rank < d and rank.denominator == 1, "unexpected projection rank")
            ranks.append(int(rank))
    for mode in flows:
        lam = read_matrix(mode["Lambda"], d)
        require([product_row(row, J) for row in lam] == target, "wrong equilibrium or slow flow")
        D = [{j-ell: v for j, v in row.items() if j >= ell} for row in lam[ell:]]
        counts = Counter()
        size = 0
        for block in components(D):
            H = certificate(block)
            if block not in store:
                store[block] = {"id": f"H{len(store)+1:02d}", "D": entries(block), "H": entries(H)}
            counts[store[block]["id"]] += 1
            size += len(block)
        require(size == fast, "fast block coverage")
        records.append(dict(sorted(counts.items())))
    return {"d": d, "ell": ell, "reset_ranks": ranks,
            "reduced_exponents": "-1/2" if extra_scalar else "-1",
            "fast_blocks_per_distinct_flow": records}


def models():
    yield "oscillator.json", 2, False
    yield "continuous.json", 4, False
    yield "timing.json", 1, False
    for name, count in (("decision-digests.json", 2), ("timing-digests.json", 1)):
        info = json.loads((DATA / name).read_bytes())
        require(info["input_sha256"] == sha256((DATA/"rational-pair.json").read_bytes()).hexdigest(),
                "unexpected rational input")
        require(len(info["systems"]) == 3, "missing decision system")
        for number, item in enumerate(info["systems"], 1):
            file = "threshold-examples/" + item["file"]
            require(sha256((DATA/file).read_bytes()).hexdigest() == item["sha256"],
                    "inconsistent decision output")
            yield file, count, number == 1


def generate():
    store, systems = {}, {}
    for name, count, extra in models():
        data = json.loads((DATA / name).read_bytes())
        systems[name] = prove_model(data, store, count, extra)
    out = {"margin": str(MARGIN),
           "equation": "transpose(D + margin I) H + H (D + margin I) = -I",
           "systems": systems, "certificates": list(store.values())}
    return json.dumps(out, indent=2) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write the generated certificate data")
    args = parser.parse_args()
    text = generate()
    if args.output:
        args.output.write_text(text, encoding="utf-8")
    else:
        ref = DATA / "fast-lyapunov.json"
        require(ref.read_bytes() == text.encode("utf-8"), f"mismatch with {ref.name}")
    result = json.loads(text)
    print(f"Certified {len(result['systems'])} physical systems, "
          f"{len(result['certificates'])} distinct rational fast blocks, "
          f"spectral abscissae < -{MARGIN}.")
