"""Exact rational data for the two impulsive modes.

The stored slow and fast variables are y and w, in that order.  z=w+y is
used only for calculations.  All block indices in the JSON file are 0-based.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

import sympy as sp

G = sp.Rational(1, 8)
OMEGA = sp.Rational(1, 8)
M = sp.Integer(1)


def virtual_matrices():
    """Return F, A, J, H for the auxiliary pencil F+eps A and projection JH.

    Seven two-dimensional coordinates, ordered x, a, b, c, v, e, f.
    """
    eye = sp.eye(2)
    rotation = -eye + OMEGA * sp.Matrix([[0, -1], [1, 0]])
    first, second = eye[:, 0], eye[:, 1]
    F = sp.diag(sp.zeros(2), -2 * eye, -2 * eye, *([rotation] * 4))
    F[4:6, 2:4] = eye
    F[8:10, 6:8] = eye
    A = -G * sp.eye(14)
    A[12:14, 10:12] = eye
    J = sp.Matrix.vstack(
        eye, eye, sp.zeros(2), first * second.T, sp.zeros(2),
        first * first.T, sp.zeros(2)
    )
    H = sp.Matrix.hstack(
        eye, sp.zeros(2), -eye, sp.zeros(2), first * first.T,
        sp.zeros(2), second * first.T
    )
    return F, A, J, H


def original_matrices():
    """Return the physical Lambda and the two outgoing reset matrices."""
    F, A, J, H = virtual_matrices()
    k = F.rows
    D = sp.diag(F - sp.eye(k), F - sp.eye(k))
    D[k:, :k] = sp.eye(k)
    C = sp.diag(A, A)
    physical = (C - M * sp.eye(2*k)).row_join(C).col_join(D.row_join(D))
    # z2 is the second k-block of y+w.
    read = sp.zeros(k).row_join(sp.eye(k))
    read = read.row_join(read)
    inject = sp.zeros(2*k, k).col_join(sp.eye(k)).col_join(sp.eye(k))
    resets = [inject * q * read for q in (sp.eye(k), J * H)]
    return physical, resets


def sparse(mat):
    return {
        "shape": list(mat.shape),
        "nonzero": [[i, j, str(value)] for (i, j), value in sorted(mat.todok().items())],
    }


def read_sparse(data):
    return sp.SparseMatrix(*data["shape"], {
        (i, j): sp.Rational(value) for i, j, value in data["nonzero"]
    }).as_mutable()


def export():
    physical, resets = original_matrices()
    payload = {
        "equation": "diag(I_ell, epsilon I_(d-ell)) P Xdot = Lambda X",
        "coordinates": ["y1", "y2", "w1", "w2"],
        "block_size": 14,
        "entries": "zero-based [row, column, rational string]",
        "reset": "outgoing mode at each mark, repeated labels allowed",
        "d": physical.rows,
        "ell": physical.rows // 2,
        "P": "identity",
        "Lambda": sparse(physical),
        "R": [sparse(r) for r in resets],
    }
    return json.dumps(payload, indent=2, ensure_ascii=False) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(export(), encoding="utf-8")
