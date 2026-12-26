"""Physical matrices for one rational mode with a fixed idempotent reset.

Generates the example of Theorem B.1(1), or the three reductions of part
(2) from a supplied rational pair. Matrices use y, then the optional extra
scalar, then w. Only the impulse times can vary.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path

import sympy as sp

from decision import Block, E, Z, assemble, auxiliary, read_pair
from model import sparse, virtual_matrices


def weights():
    r = sp.Symbol("r")
    h = sp.Poly(r*(5-4*r)*(1-3*r)**2/4, r)
    p = sp.Poly(27*r*(1-r)**2/4, r)
    return h, p


def lifted(aux):
    """Return D, C, J0, H0 in the order of the seven blocks of (B.2)."""
    k, l = aux.F.rows, aux.H.rows
    h, p = weights()
    terms = [Block(aux.F-j*E(k), aux.A, E(k), h.nth(j)*E(k))
             for j in range(1, 5)]
    terms += [Block(-j*E(l), -E(l), aux.H, p.nth(j)*aux.J)
              for j in range(1, 4)]
    return assemble(terms)


def realize(aux, extra_scalar=False):
    obj = lifted(aux)
    D, C, J0, H0 = obj.F, obj.A, obj.J, obj.H
    m, a = D.rows, int(extra_scalar)
    top = (C-E(m)).row_join(Z(m, a)).row_join(C)
    if extra_scalar:
        extra = sp.SparseMatrix(1, 2*m+a, {(0, m): -sp.Rational(1,2)})
        top = top.col_join(extra)
    bottom = D.row_join(Z(m, a)).row_join(D)
    inject = Z(m+a, J0.cols).col_join(J0)
    observe = H0.row_join(Z(H0.rows, a)).row_join(H0)
    return top.col_join(bottom), inject*observe


def export(aux=None, part=None):
    if aux is None:
        aux = Block(*map(sp.SparseMatrix, virtual_matrices()))
    extra = part == 1
    lam, reset = realize(aux, extra)
    payload = {
        "equation": "diag(I_ell, epsilon I_(d-ell)) P Xdot = Lambda X",
        "coordinates": ["y", "scalar", "w"] if extra else ["y", "w"],
        "entries": "zero-based [row, column, rational string]",
        "reset": "one outgoing projection at every mark",
        "d": lam.rows,
        "ell": (lam.rows+int(extra))//2,
        "P": "identity",
        "Lambda": sparse(lam),
        "R": [sparse(reset)],
    }
    if part is not None:
        payload["corresponding_part_of_theorem_7_4"] = part
    return json.dumps(payload, separators=(",", ":")) + "\n"


def decisions(pair_path, systems=None):
    """Reproduce the transformations of Theorem B.1(2) without a JSR oracle."""
    pair = read_pair(pair_path)
    report = {"input_sha256": sha256(pair_path.read_bytes()).hexdigest(), "systems": []}
    if systems:
        systems.mkdir(parents=True, exist_ok=True)
    for part in (1, 2, 3):
        aux = auxiliary(pair, part)
        data = export(aux, part).encode("utf-8")
        name = f"theorem-B-1-decision-{part}.json"
        if systems:
            (systems/name).write_bytes(data)
        m = 4*aux.F.rows + 3*aux.H.rows
        report["systems"].append({
            "file": name,
            "sha256": sha256(data).hexdigest(),
            "d": 2*m+int(part == 1),
            "ell": m+int(part == 1),
        })
    return json.dumps(report, indent=2)+"\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--pair", type=Path)
    parser.add_argument("--systems", type=Path)
    args = parser.parse_args()
    if args.systems and not args.pair:
        parser.error("--systems needs --pair")
    text = decisions(args.pair, args.systems) if args.pair else export()
    args.output.write_text(text, encoding="utf-8")
