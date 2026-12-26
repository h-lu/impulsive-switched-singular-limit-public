"""Checks for one rational mode. No use of floating point in the proofs."""
from fractions import Fraction as Q
import json
from pathlib import Path
import unittest

import numpy as np
from scipy.linalg import expm
import sympy as sp

from decision import E, Z, auxiliary, read_pair
from model import virtual_matrices, read_sparse
from stable_phase import elementary_intervals
from timing import decisions, export, weights
from timing_period import physical_data

DATA = Path(__file__).resolve().parents[1]/"examples"


class TimingChecks(unittest.TestCase):
    def test_polynomials_and_constants(self):
        h, p = weights()
        r, = h.gens
        self.assertEqual((h.degree(), p.degree()), (4, 3))
        self.assertEqual((h(0), p(0), h(1), p(1)), (0, 0, 1, 0))
        self.assertEqual((h.diff()(1), p.diff()(1)), (0, 0))
        self.assertEqual((h(sp.Rational(1,3)), p(sp.Rational(1,3))), (0, 1))
        self.assertEqual(1-h-p, sp.Poly((1-r)**2*(1-3*r)**2, r, domain=sp.QQ))
        self.assertEqual(sp.expand((1-3*r)**2+p.as_expr()-1
                                   -sp.Rational(3,4)*r*(1-3*r)**2), 0)
        self.assertLess(sum(x*x for x in h.all_coeffs())
                        +3*sum(x*x for x in p.all_coeffs()), 36**2)
        self.assertLess(4*36*81, 2**14)

    def test_exact_physical_projection_and_generator(self):
        self.assertEqual(export(), (DATA/"timing.json").read_text(encoding="utf-8"))
        lam, m, read, inject = physical_data()
        self.assertEqual((lam.rows, m), (124, 62))
        self.assertEqual(lam[m:,m:], lam[m:,:m])
        graph = E(m).col_join(-E(m))
        self.assertEqual(lam*graph, (-E(m)).col_join(Z(m)))
        reset = inject*read
        self.assertEqual(reset**2, reset)
        self.assertEqual(reset*graph, Z(2*m, m))
        self.assertEqual(read*inject, E(14))
        F, A, _, _ = virtual_matrices()
        self.assertEqual(read[:,m:]*lam[m:,:]*inject, F)
        self.assertEqual(read[:,:m]*lam[:m,:]*inject, A)
        # Check the fast characteristic polynomial from the unaltered low rows.
        x = sp.Symbol("x")
        expected = 1
        for j in range(1, 5):
            a = x+j
            expected *= a**2*(a+2)**4*((a+1)**2+sp.Rational(1,64))**4
            if j <= 3:
                expected *= a**2
        self.assertEqual(lam[m:,m:].charpoly(x).as_expr(), expected.expand())

    def test_exact_constant_spacing_budgets(self):
        eps, eta = Q(1, 2**48), Q(1, 2**13)
        self.assertLess(3*2**14*Q(1, 2**24), Q(1,64))
        # Small gaps. 1-r >= s/2 and 3r-1 >= 2-3 eta.
        self.assertGreater((2-3*eta)**2/4, Q(3,4))
        self.assertLess(Q(7,16)+2**15*eps**2, Q(3,4))
        self.assertLess((32*6*7+2**20*eps**2)*eta, Q(1,4))
        # All other gaps. Far from the special duration or in its neighborhood.
        self.assertGreater(eta**2/256, (Q(1,64)+2)*eps)
        self.assertLess(Q(5,4)*Q(3,8)*Q(1,64), Q(1,16))
        self.assertGreater(1-Q(1,16)-Q(1,64), Q(3,4))
        self.assertLess(Q(1,32)-Q(7,16)*Q(3,4), -Q(1,4))

    def test_finite_witness_inequalities(self):
        p0, p1, l0, l1 = elementary_intervals()
        eps = Q(1,2**70)
        # Upper bound on log(3) from an atanh series at 1/2.
        log3_hi = sum(Q(2, 2**(2*j+1)*(2*j+1)) for j in range(10))
        log3_hi += Q(2, 2**21*21)*Q(4,3)
        self.assertLess(log3_hi, Q("1.1"))
        self.assertTrue(Q("24.9") < 36*l0 < 36*l1 < 25)
        self.assertLess(max(abs(36*l0/8-p1), abs(36*l1/8-p0)), Q(1,32))
        self.assertLess(11 + 7*3 + 2**14*eps**2, 33)
        self.assertLess(33*25**2*eps**2, Q(1,2))
        self.assertLess(2*2**14 + 3*66*25**2, 2**20)
        margin = Q("24.9")*(Q(1,4)-Q(1,4096))-Q("1.1")-Q(25,8)-Q(".07")*Q("26.1")
        self.assertGreater(margin-32*eps, Q(1,8))
        self.assertLess((Q("1.1")+Q(25,8))*Q(25,4)+4, 32)
        self.assertLess((1+24*2**105)*2**20*eps**2, 1)
        self.assertLess(max(abs(109*l0/16-3*p1/2), abs(109*l1/16-3*p0/2)), Q(1,64))
        self.assertTrue(Q("0.6931") < l0 < l1 < Q("0.6932"))
        self.assertTrue(Q("3.1415") < p0 < p1 < Q("3.1416"))

    def test_single_mode_decision_outputs(self):
        pair_path = DATA/"rational-pair.json"
        self.assertEqual(decisions(pair_path),
                         (DATA/"timing-digests.json").read_text(encoding="utf-8"))
        pair = read_pair(pair_path)
        for part in (1, 2, 3):
            aux = auxiliary(pair, part)
            data = json.loads(export(aux, part))
            lam, reset = read_sparse(data["Lambda"]), read_sparse(data["R"][0])
            m, k = data["ell"], aux.F.rows
            fast = data["d"]-m
            self.assertEqual(fast, 4*k+3*aux.H.rows)
            self.assertEqual(lam[m:,m:], lam[m:,:fast])
            self.assertEqual(lam[m:m+k,m:m+k], aux.F-E(k))
            self.assertEqual(lam[:k,m:m+k], aux.A)
            graph = E(m).col_join((-E(fast)).row_join(Z(fast, m-fast)))
            slow = -E(m)
            if part == 1:
                slow[-1,-1] = -sp.Rational(1,2)
            self.assertEqual(lam*graph, slow.col_join(Z(fast, m)))
            self.assertEqual(reset*graph, Z(data["d"], m))
            # The factorization checks idempotence without dense d-by-d products.
            L = reset[m:m+k,:]
            J = sp.Rational(4,5)*reset[:,m:m+k]
            self.assertEqual(L*J, E(k))
            self.assertEqual(J*L, reset)
            self.assertEqual(L[:,m:]*lam[m:,:]*J, aux.F)
            self.assertEqual(L[:,:m]*lam[:m,:]*J, aux.A)

    def test_numerical_transfer_at_multiple_lengths(self):
        # Independent finite sample for (B.4), with both signs of the cosine.
        lam, m, read, inject = physical_data()
        def dense(a):
            return np.array(a.tolist(), dtype=float)

        F, A, J, H = map(dense, virtual_matrices())
        for eps in (0, 2**-9):
            G = dense(lam)
            G[:m] *= eps
            for s in (0.001, 0.5, np.log(3), 2.5, 15.0, 31.0):
                actual = dense(read) @ expm(s*G) @ dense(inject)
                r = np.exp(-s)
                p = 27*r*(1-r)**2/4
                h = 1-p-(1-r)**2*(1-3*r)**2
                predicted = h*expm(s*(F+eps*A))+p*np.exp(-eps*s)*(J@H)
                error = np.linalg.norm(actual-predicted, 2)
                budget = 81*4*36*eps**2*np.exp(-eps*s/2)*min(s*s,1)
                self.assertLess(error, budget+5e-12)


if __name__ == "__main__":
    unittest.main()
