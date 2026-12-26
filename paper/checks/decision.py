"""Generate rational original systems for the three cases of Theorem 7.4.

The input contains two distinct square matrices B0 and B1 with integer or
rational-string entries.  The construction does not test a joint spectral
radius. The optional --systems directory receives sparse Lambda, R matrices
in the original physical variables, with the same format as oscillator.json.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path

import sympy as sp

from model import G, sparse, virtual_matrices

Q = sp.Rational
E = sp.SparseMatrix.eye
Z = sp.SparseMatrix.zeros
kron = sp.kronecker_product


def selector():
    x = sp.Symbol("x")
    kappa = Q(16, 3)
    v = 2*x - Q(1, 2)
    w = 1 - (1-kappa*x*(1-x))**2
    d = 3*v**2-2*v**3
    return sp.Poly(w*(1-d), x), sp.Poly(w*d, x)


def read_pair(path):
    obj = json.loads(Path(path).read_text(encoding="utf-8"))
    matrices = []
    for key in ("B0", "B1"):
        rows = obj[key]
        if not rows or any(len(row) != len(rows) for row in rows):
            raise ValueError(f"{key} must be a nonempty square matrix")
        if any(type(v) not in (int, str) for row in rows for v in row):
            raise TypeError("use integer values or rational strings")
        matrix = sp.SparseMatrix([[Q(v) for v in row] for row in rows])
        if any(not value.is_Rational for value in matrix.todok().values()):
            raise ValueError("all entries must be finite rationals")
        matrices.append(matrix)
    if matrices[0].shape != matrices[1].shape or matrices[0] == matrices[1]:
        raise ValueError("the two input matrices must be distinct and of the same size")
    return tuple(matrices)


def input_scale(pair):
    bound = 1 + sum(abs(v) for b in pair for v in b.todok().values())
    return Q(1, 64)/bound


@dataclass
class Block:
    """One term H exp(s(F + epsilon A)) J of the compression."""
    F: sp.MatrixBase
    A: sp.MatrixBase
    J: sp.MatrixBase
    H: sp.MatrixBase


def assemble(terms):
    """Assemble without allocating a dense square array of the total order."""
    def diagonal(attr):
        entries, offset = {}, 0
        for term in terms:
            mat = getattr(term, attr)
            for (i, j), value in mat.todok().items():
                entries[i+offset, j+offset] = value
            offset += mat.rows
        return sp.SparseMatrix(offset, offset, entries)

    inj = sp.SparseMatrix.vstack(*(sp.SparseMatrix(term.J) for term in terms))
    obs = sp.SparseMatrix.hstack(*(sp.SparseMatrix(term.H) for term in terms))
    if obs * inj != E(obs.rows):
        raise ArithmeticError("H'J' is not the identity")
    return Block(diagonal("F"), diagonal("A"), inj, obs)


def gate(pair):
    n = pair[0].rows
    I, O, c = E(n), Z(n), input_scale(pair)
    M = (-c*I).row_join(O).col_join((4*c*I).row_join(-2*c*I))
    resets = [O.row_join(b).col_join(Z(n, 2*n)) for b in pair]
    return M, resets


def existence_terms(pair):
    """First line of (7.8), then its second line, by powers of exp(-2s)."""
    p0, p1 = selector()
    M, (P0, P1) = gate(pair)
    I = E(M.rows)
    shift = M-Q(5, 8)*I
    F, A, J, H = map(sp.SparseMatrix, virtual_matrices())
    terms = []
    for j in range(8):
        weight = int(j == 0) - p0.nth(j) - p1.nth(j)
        if weight:
            terms.append(Block(kron(F-2*j*E(14), I),
                               kron(A, I) + kron(E(14), shift),
                               kron(J, I), weight*kron(H, I)))
    for j in range(1, 8):
        terms.append(Block(-2*j*E(2*M.rows), kron(E(2), shift-G*I),
                           E(2*M.rows), kron(E(2), p0.nth(j)*P0+p1.nth(j)*P1)))
    return terms


def threshold_terms(pair, zero):
    """Cases (2) and (3), with the extra scalar exp(-s) compression."""
    n = pair[0].rows
    I, O, c = E(n), Z(n), input_scale(pair)
    p0, p1 = selector()
    terms = [Block(-I, O if zero else -I, I, I)]
    for j in range(1, 8):
        W = p0.nth(j)*pair[0] + p1.nth(j)*pair[1]
        if zero:
            F = Z(n, 2*n).col_join(O.row_join(-I))
            A = O.row_join(I).col_join((-j*I).row_join(O))
            inj = I.col_join(-I)
            obs = W.row_join(O)
        else:
            F, A, inj, obs = O, -(1+c*j)*I, I, W
        terms.extend([Block(F, A, inj, obs),
                      Block(F-E(F.rows), A, inj, -obs)])
    return terms


def auxiliary(pair, part):
    if part == 1:
        return assemble(existence_terms(pair))
    if part in (2, 3):
        return assemble(threshold_terms(pair, zero=part == 3))
    raise ValueError("part must be 1, 2 or 3")


def realize(aux, extra_scalar):
    """Equations (3.4)–(3.6) with an optional last slow coordinate."""
    k, l = aux.F.rows, int(extra_scalar)
    slow = 2*k+l
    I, O = E(k), Z(k)
    D = (aux.F-I).row_join(O).col_join(I.row_join(aux.F-I))
    C = aux.A.row_join(O).col_join(O.row_join(aux.A))
    top = (C-E(2*k)).row_join(Z(2*k, l)).row_join(C)
    if extra_scalar:
        top = top.col_join(sp.SparseMatrix(1, 4*k+l, {(0, 2*k): -Q(1, 2)}))
    lam = top.col_join(D.row_join(Z(2*k, l)).row_join(D))
    read = O.row_join(I).row_join(Z(k, l)).row_join(O).row_join(I)
    inj = Z(slow, k).col_join(I).col_join(I)
    return lam, [inj*proj*read for proj in (I, aux.J*aux.H)]


def export(aux, part):
    lam, resets = realize(aux, extra_scalar=(part == 1))
    k = aux.F.rows
    coords = ["y1", "y2"] + (["scalar"] if part == 1 else []) + ["w1", "w2"]
    payload = {
        "part": part,
        "equation": "diag(I_ell, epsilon I_(d-ell)) P Xdot = Lambda X",
        "coordinates": coords,
        "block_size_except_scalar": k,
        "entries": "zero-based [row, column, rational string]",
        "reset": "outgoing mode at each mark, repeated labels allowed",
        "d": lam.rows,
        "ell": lam.rows-2*k,
        "P": "identity",
        "Lambda": sparse(lam),
        "R": [sparse(r) for r in resets],
    }
    return json.dumps(payload, separators=(",", ":")) + "\n"


def run(input_path, systems=None):
    pair = read_pair(input_path)
    p0, p1 = selector()
    report = {
        "input_sha256": hashlib.sha256(Path(input_path).read_bytes()).hexdigest(),
        "coefficients_from_x_to_x7": [[str(p.nth(j)) for j in range(1, 8)]
                                       for p in (p0, p1)],
        "c": str(input_scale(pair)),
        "systems": [],
    }
    if systems is not None:
        systems.mkdir(parents=True, exist_ok=True)
    for part in (1, 2, 3):
        aux = auxiliary(pair, part)
        data = export(aux, part).encode("utf-8")
        filename = f"theorem-7-4-part-{part}.json"
        if systems is not None:
            (systems/filename).write_bytes(data)
        report["systems"].append({
            "file": filename,
            "sha256": hashlib.sha256(data).hexdigest(),
            "d": 4*aux.F.rows + int(part == 1),
            "ell": 2*aux.F.rows + int(part == 1),
        })
    return json.dumps(report, indent=2) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("report", type=Path)
    parser.add_argument("--systems", type=Path)
    args = parser.parse_args()
    args.report.write_text(run(args.input, args.systems), encoding="utf-8")
