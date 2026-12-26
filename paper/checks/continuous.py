"""Exact rational realization of the four continuous modes of Appendix A.

Real and imaginary parts of each complex coordinate are adjacent, with
the real part first. The slow block consists of the first 56 real rows.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

import sympy as sp

from model import G, OMEGA, read_sparse, sparse, virtual_matrices

LABELS = (("+", 0), ("-", 0), ("+", 1), ("-", 1))
J0 = sp.Matrix([[0, -1], [1, 0]])
D0 = -sp.eye(2) + OMEGA * J0


def couplings():
    """Return the 2x2 coupling V, its 14x14 extension, and K."""
    a0 = -1 + sp.I
    determinant = a0**2 + OMEGA**2
    a = sp.expand_complex(2 * OMEGA / determinant)
    b = sp.expand_complex(2 * a0 / determinant)
    V = sp.Matrix([[0, a], [0, b]])
    extension = sp.zeros(14)
    extension[12:14, 10:12] = V
    K = sp.I * G * sp.eye(28) + sp.diag(extension, extension)
    return V, extension, K


def sign_matrix(sign):
    value = {"+": 1, "-": -1, "mean": 0}[sign]
    return sp.Matrix([[0, value], [-value, -1]])


def fast_block(sign, kind):
    F, _, J, H = virtual_matrices()
    A = (F, J * H - sp.eye(14))[kind]
    C = sign_matrix(sign)
    return (sp.I * sp.eye(28) + sp.kronecker_product(C, sp.eye(14))
            + sp.diag(A, A))


def complex_mode(sign, kind):
    """Return complex Lambda in the original coordinates y,w."""
    D = fast_block(sign, kind)
    K = couplings()[2]
    B = (K * D).applyfunc(sp.expand_complex)
    return (B - sp.eye(28)).row_join(B).col_join(D.row_join(D))


def realify(mat):
    """Real block representation of a matrix over Gaussian rationals."""
    entries = {}
    for (i, j), value in mat.todok().items():
        a, b = value.as_real_imag()
        if not (a.is_Rational and b.is_Rational):
            raise ValueError("a non-rational coefficient was found")
        if a:
            entries[2*i, 2*j] = entries[2*i+1, 2*j+1] = a
        if b:
            entries[2*i, 2*j+1] = -b
            entries[2*i+1, 2*j] = b
    return sp.MutableSparseMatrix(2 * mat.rows, 2 * mat.cols, entries)


def recover_complex(mat):
    """Check all real 2-by-2 blocks before reversing the representation."""
    if mat.rows % 2 or mat.cols % 2:
        raise ValueError("odd dimension")
    a, b = mat[::2, ::2], mat[1::2, ::2]
    if mat[1::2, 1::2] != a or mat[::2, 1::2] != -b:
        raise ValueError("inconsistent real and imaginary blocks")
    return a + sp.I * b


def load_original(path):
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    return {(entry["sign"], entry["kind"]): read_sparse(entry["Lambda"])
            for entry in data["modes"]}


def export():
    payload = {
        "equation": "diag(I_ell, epsilon I_(d-ell)) P Xdot = Lambda X",
        "d": 112,
        "ell": 56,
        "P": "identity",
        "R": "identity",
        "coordinates": "y then w, two copies of x,a,b,c,v,e,f per vector",
        "ordering": "each complex component gives consecutive real and imaginary parts",
        "entries": "zero-based [row, column, rational string]",
        "modes": [{"sign": sign, "kind": kind,
                   "Lambda": sparse(realify(complex_mode(sign, kind)))}
                  for sign, kind in LABELS],
    }
    return json.dumps(payload, indent=2, ensure_ascii=False) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(export(), encoding="utf-8")
