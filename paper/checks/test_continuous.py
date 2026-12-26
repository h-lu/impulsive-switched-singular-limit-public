"""Algebraic and numerical tests for the no-impulse construction.

The exponential and singular-value tests use ordinary double precision.
The algebraic tests read the rational matrix file in physical coordinates.
"""
from pathlib import Path
import unittest

import numpy as np
from scipy.linalg import block_diag, expm
import sympy as sp

from continuous import (D0, J0, LABELS, complex_mode, couplings, export,
                        fast_block, load_original, recover_complex, sign_matrix)
from model import G, OMEGA, virtual_matrices

DATA = Path(__file__).resolve().parents[1] / "examples" / "continuous.json"


def arr(mat):
    return np.asarray(mat, dtype=complex)


def scaling(delta):
    weights = np.ones(14)
    weights[[0, 2, 4, 10, 11]] = delta
    return np.diag(weights)


class ExactContinuous(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = load_original(DATA)
        cls.matrices = {label: recover_complex(mat) for label, mat in cls.raw.items()}

    def test_rational_data_and_slow_reductions(self):
        self.assertEqual(DATA.read_text(encoding="utf-8"), export())
        self.assertEqual(set(self.matrices), set(LABELS))
        for label in LABELS:
            self.assertEqual(self.matrices[label], complex_mode(*label))
            physical = self.raw[label]
            self.assertEqual(physical.shape, (112, 112))
            self.assertTrue(all(x.is_Rational for x in physical.values()))
            # The graph, slow dynamics, and jump at a change of label.
            self.assertEqual(physical[56:, 56:], physical[56:, :56])
            self.assertEqual(physical[:56, :56] - physical[:56, 56:], -sp.eye(56))

    def test_fast_matrices_and_sign_average(self):
        u = sp.Symbol("u")
        F, _, J, H = virtual_matrices()
        self.assertEqual((J * H)**2, J * H)
        self.assertEqual(F.charpoly(u).as_expr(),
                         (u**2*(u+2)**4*((u+1)**2+OMEGA**2)**4).expand())
        for sign in ("+", "-"):
            self.assertEqual(sign_matrix(sign).charpoly(u).as_expr(), u**2 + u + 1)
        for j in (0, 1):
            pair = self.matrices["+", j] + self.matrices["-", j]
            self.assertEqual(pair / 2, complex_mode("mean", j))
            D = pair[28:, 28:] / 2
            self.assertEqual(D[:14, 14:], sp.zeros(14))
            self.assertEqual(D[14:, :14], sp.zeros(14))
            self.assertEqual(D[14:, 14:], D[:14, :14]-sp.eye(14))

    def test_couplings_and_weighted_coordinates(self):
        V, extension, K = couplings()
        _, a, _, b = list(V)
        self.assertEqual(((b*sp.eye(2)-a*J0)*(D0+sp.I*sp.eye(2))/2
                          - sp.eye(2)).applyfunc(sp.expand_complex), sp.zeros(2))
        E = V*(D0+sp.I*sp.eye(2))-sp.eye(2)
        self.assertEqual((E*J0+J0*E).applyfunc(sp.expand_complex), sp.zeros(2))
        F, _, J, H = virtual_matrices()
        delta = sp.Symbol("delta", positive=True)
        S = sp.diag(delta,1,delta,1,delta,1,1,1,1,1,delta,delta,1,1)
        W = sp.diag(delta,1)
        Hd = W*H*S.inv()
        Qd = J*Hd
        self.assertEqual(S*J, J*W)
        self.assertEqual(Hd*J, sp.eye(2))
        self.assertEqual(extension*Qd, sp.zeros(14))
        self.assertEqual(S*F*S.inv(), F)
        self.assertEqual(S*extension*S.inv(), extension/delta)
        S2 = sp.diag(S, S)
        T = sp.diag(extension, extension)
        self.assertEqual(S2*K*S2.inv(), sp.I*G*sp.eye(28)+T/delta)
        for label in LABELS:
            D = fast_block(*label)
            Dd = S2*D*S2.inv()
            self.assertEqual((T*Dd-T*D).applyfunc(sp.expand), sp.zeros(28))
            # In a gap, no insertion can feed a second insertion.
            free = sp.kronecker_product(sign_matrix(label[0]), sp.eye(14))
            if label[1] == 0:
                free += sp.diag(F, F)
            inj = T*D
            self.assertEqual((inj*free*inj).applyfunc(sp.expand), sp.zeros(28))

    def test_energy_and_cancellation(self):
        _, _, K = couplings()
        eps = sp.Rational(1, 16)
        h = 1+sp.I*G*eps
        I, Z = sp.eye(28), sp.zeros(28)
        for (sign, kind), lam in self.matrices.items():
            C = h*sign_matrix(sign)-eps**2*sp.eye(2)
            gram = (-C-C.H-sp.diag(0,1)).applyfunc(sp.expand_complex)
            self.assertGreater(gram[0,0], 0)
            self.assertGreater(gram.det().expand(), 0)
            true = sp.diag(eps*I, I)*lam
            read_z = I.row_join(I)
            read_d = I.row_join(-eps*K)
            deriv_z = (I+eps*K)*fast_block(sign,kind)*read_z-eps*I.row_join(Z)
            self.assertEqual((read_d*true+eps*I.row_join(Z)).applyfunc(sp.expand),
                             sp.zeros(28,56))
            self.assertEqual((read_z*true-deriv_z).applyfunc(sp.expand), sp.zeros(28,56))

    def test_average_of_rotations(self):
        V = couplings()[0]
        E = (V*(D0+sp.I*sp.eye(2))-sp.eye(2)).applyfunc(sp.expand_complex)
        x = sp.Symbol("x", real=True)
        rot = sp.eye(2)*sp.cos(OMEGA*x) + J0*sp.sin(OMEGA*x)
        # The anticommuting integral in Appendix A is checked by the ODE after removing exp(-x).
        solution = x*rot + (sp.sin(OMEGA*x)/OMEGA)*E
        rhs = OMEGA*J0*solution + (sp.eye(2)+E)*rot
        self.assertEqual(solution.subs(x,0),sp.zeros(2))
        self.assertEqual((solution.diff(x)-rhs).applyfunc(sp.simplify),sp.zeros(2))

    def test_three_projection_identity(self):
        A = sp.Matrix(2, 2, sp.symbols("a:4"))
        B = sp.Matrix(2, 2, sp.symbols("b:4"))
        I, Z = sp.eye(2), sp.zeros(2)
        def projection(B):
            return I.row_join(Z).col_join(B.row_join(Z))
        Q = Z.row_join(I).col_join(Z.row_join(I))
        J = I.col_join(I)
        self.assertEqual(Q*Q, Q)
        self.assertEqual(projection(A)*projection(B), projection(A))
        self.assertEqual(Q*projection(A)*Q*projection(B)*J,J*A*B)


class NumericContinuous(unittest.TestCase):
    def test_scaled_generator_error(self):
        F, _, J, H = map(arr, virtual_matrices())
        _, ext, K = map(arr, couplings())
        I = np.eye(28)
        raw = load_original(DATA)
        worst = 0
        for delta in (0.25, 0.125, 0.0625, 0.03125):
            eps = delta**2
            h = 1+1j*float(G)*eps
            S = scaling(delta)
            S2 = block_diag(S,S)
            change = np.block([[S2,S2],[S2/np.sqrt(delta),-eps*S2@K/np.sqrt(delta)]])
            Q = S@J@H@np.linalg.inv(S)
            for (sign,kind), rmat in raw.items():
                lam = arr(recover_complex(rmat))
                true = change @ block_diag(eps*I,I) @ lam @ np.linalg.inv(change)
                A = (F, Q-np.eye(14))[kind]
                C = arr(sign_matrix(sign))
                D = arr(fast_block(sign, kind))
                T = block_diag(ext,ext) @ D
                base = (1j-float(G)*eps)*I + h*(np.kron(C,np.eye(14))+block_diag(A,A))
                model = block_diag(base+delta*T, -eps*I)
                residual = np.linalg.norm(true-model,2)/(eps*np.sqrt(delta))
                worst = max(worst,residual)
        self.assertLess(worst, 4)
        print(f"\n  maximal sampled scaled generator residual = {worst:.6g}")

    def test_single_insertion_and_gap_formula(self):
        F, _, J, H = map(arr,virtual_matrices())
        _, ext, _ = map(arr,couplings())
        eps = 2.0**-10
        delta = np.sqrt(eps)
        h = 1+1j*float(G)*eps
        Q = J @ np.diag([delta,1]) @ H @ np.linalg.inv(scaling(delta))
        P = block_diag(Q,Q)
        for label in LABELS:
            sign,kind = label
            C = h*arr(sign_matrix(sign))-eps**2*np.eye(2)
            D = arr(fast_block(sign, kind))
            T = block_diag(ext,ext) @ D
            L = np.kron(C,np.eye(14))+(1-kind)*h*block_diag(F,F)
            for s in (0.1,1.25,6.0):
                plus = expm(s*(L+delta*T))
                minus = expm(s*(L-delta*T))
                np.testing.assert_allclose((plus+minus)/2,expm(s*L),atol=1e-12)
                if kind == 1:
                    # Without the sign factor the j=1 flow is explicit.
                    B = (1j-1)*ext
                    c = (1-(1+h*s)*np.exp(-h*s))/h
                    expected = (np.exp(-h*s)*(np.eye(14)+delta*s*B)
                                +(1-np.exp(-h*s))*Q + delta*c*Q@B)
                    np.testing.assert_allclose(expm(s*(h*(Q-np.eye(14))+delta*B)),
                                               expected, atol=1e-12)
                    np.testing.assert_allclose(T@P,0,atol=1e-14)


if __name__ == "__main__":
    unittest.main(verbosity=2)
