"""Theorem 7.4. Symbolic identities, reconstruction and numerical regressions."""
import json
from pathlib import Path
import unittest

import mpmath as mp
import numpy as np
from scipy.linalg import expm
import sympy as sp

from decision import (E, Q, Z, auxiliary, existence_terms, export, gate, input_scale,
                      read_pair, run, selector, threshold_terms)
from model import read_sparse

DATA = Path(__file__).resolve().parents[1]/"examples"
PAIR = read_pair(DATA/"rational-pair.json")


def dense(matrix):
    return np.array(matrix.tolist(), dtype=float)


def compressed(terms, s, eps):
    return sum(dense(block.H) @ expm(s*dense(block.F)+s*eps*dense(block.A))
               @ dense(block.J) for block in terms)


def select(x):
    w = 1 - (1-(16/3)*x*(1-x))**2
    v = 2*x-0.5
    d = v*v*(3-2*v)
    return w*(1-d), w*d


class DecisionChecks(unittest.TestCase):
    def test_polynomial_identities(self):
        p0, p1 = selector()
        x, = p0.gens
        self.assertEqual((p0.degree(), p1.degree()), (7, 7))
        for k, p in enumerate([p0, p1]):
            self.assertEqual([p(0), p(1)], [0, 0])
            self.assertEqual([p(Q(1, 4)), p(Q(3, 4))], [1-k, k])
        # Separate factorizations imply nonnegativity on the whole interval.
        positive = Q(32, 9)*(8*(x-Q(1, 2))**2+1)
        self.assertEqual(p0, sp.Poly(positive*x**2*(1-x)*(4*x-3)**2, x))
        self.assertEqual(p1, sp.Poly(positive*x*(1-x)**2*(4*x-1)**2, x))
        square = (1-Q(16, 3)*x*(1-x))**2
        self.assertEqual(1-p0-p1, sp.Poly(square, x))
        self.assertEqual(input_scale(PAIR), Q(1, 240))
        self.assertEqual(PAIR[0]**2, Z(2))
        self.assertEqual(PAIR[1]**2, Z(2))
        self.assertEqual(PAIR[0]*PAIR[1], sp.diag(Q(3, 2), 0))

    def test_slow_gate_solution(self):
        M, resets = gate(PAIR)
        c = input_scale(PAIR)
        s = sp.symbols("s", nonnegative=True)
        I, x = E(2), sp.exp(-c*s)
        Y = (x*I).col_join(4*(x-x*x)*I)
        self.assertEqual(Y.diff(s)-M*Y, Z(4, 2))
        for i, R in enumerate(resets):
            self.assertEqual(R*Y, (4*(x-x*x)*PAIR[i]).col_join(Z(2)))
            for T in resets:
                self.assertEqual(T*R, Z(4))

    def test_rational_original_coordinates(self):
        self.assertEqual(run(DATA/"rational-pair.json"),
                         (DATA/"decision-digests.json").read_text(encoding="utf-8"))
        for part in (1, 2, 3):
            aux = auxiliary(PAIR, part)
            data = json.loads(export(aux, part))
            k, m, n = aux.F.rows, data["ell"], data["d"]
            lam = read_sparse(data["Lambda"])
            R, S = map(read_sparse, data["R"])
            self.assertEqual(R**2, R)
            self.assertEqual(S**2, S)
            self.assertEqual(R*S, S)
            self.assertEqual(S*R, S)
            # The slow graph is w = -y on the two repeated k-blocks.
            J = E(m).col_join((-E(2*k)).row_join(Z(2*k, m-2*k)))
            slow = -E(m)
            if part == 1:
                slow[-1, -1] = -Q(1, 2)
            self.assertEqual(lam*J, slow.col_join(Z(n-m, m)))
            self.assertEqual(R*J, Z(n, m))
            self.assertEqual(S*J, Z(n, m))
            # Recover the fast-time infinitesimal repeated-coordinate map
            # directly from the original equations.
            self.assertEqual(lam[m:m+k, m:m+k], aux.F-E(k))
            self.assertEqual(lam[m+k:, m+k:], aux.F-E(k))
            self.assertEqual(lam[m+k:, m:m+k], E(k))
            self.assertEqual(lam[m:m+k, m+k:], Z(k))
            self.assertEqual(lam[k:2*k, m+k:], aux.A)
            self.assertEqual(S[m:m+k, m+k:], aux.J*aux.H)
            self.assertEqual(aux.H*aux.J, E(aux.H.rows))
            if part != 1:
                # The shifted copies of the v-filter in part (3) have
                # eigenvalue -2, invisible in the unperturbed compression.
                expected = {0, -1} if part == 2 else {0, -1, -2}
                self.assertTrue(aux.F.is_diagonal())
                self.assertEqual(set(aux.F.diagonal()), expected)
                self.assertEqual(aux.H*(aux.F**2+aux.F), Z(aux.H.rows, k))
                self.assertEqual(aux.H*(E(k)+aux.F)*aux.J, Z(aux.H.rows))

    def test_filter_roots_and_initial_values(self):
        e, j = sp.symbols("epsilon j", positive=True)
        a = (1-sp.sqrt(1-4*j*e**2))/2
        b = 1-a
        slow = (b-e)/(b-a)
        fast = (e-a)/(b-a)
        self.assertEqual(sp.simplify(a*b-j*e**2), 0)
        self.assertEqual(sp.simplify(slow+fast), 1)
        self.assertEqual(sp.simplify(-a*slow-b*fast), -e)
        self.assertEqual(a.series(e, 0, 4).removeO(), j*e**2)
        self.assertEqual(slow.series(e, 0, 2).removeO(), 1-e)
        self.assertEqual(fast.series(e, 0, 2).removeO(), e)

    def test_direct_sum_at_fast_and_slow_times(self):
        M, P = gate(PAIR)
        M = dense(M) - 5*np.eye(4)/8
        I, D = np.eye(2), list(map(dense, PAIR))
        for s in (1e-2, -np.log(0.25)/2, -np.log(0.75)/2, 3.2, 35.):
            eps = 2**-6
            t = eps*s
            p, q = select(np.exp(-2*s))
            osc = ((1-s*np.exp(-2*s))*I +
                   s*np.exp(-s)*np.cos(s/8)*np.array([[0, 1], [eps, 0]]))
            A = expm(t*M)
            formula = np.exp(-t/8)*((1-p-q)*np.kron(osc, A)
                       + np.kron(I, (p*dense(P[0])+q*dense(P[1])) @ A))
            np.testing.assert_allclose(compressed(existence_terms(PAIR), s, eps),
                                       formula, atol=2e-11, rtol=2e-12)
            p, q = select(np.exp(-float(input_scale(PAIR))*t))
            formula = np.exp(-t)*(np.exp(-s)*I+(1-np.exp(-s))*(p*D[0]+q*D[1]))
            np.testing.assert_allclose(compressed(threshold_terms(PAIR, False), s, eps),
                                       formula, atol=2e-11, rtol=2e-12)

    def test_filter_values_from_direct_sum(self):
        p0, p1 = selector()
        eps = 2**-8
        for s in (0., 1e-3, 1., 30., 512., 2048., 8192.):
            val = compressed(threshold_terms(PAIR, True), s, eps)
            roots = []
            for j in range(1, 8):
                b = (1+np.sqrt(1-4*j*eps**2))/2
                a = j*eps**2/b
                roots.append(((b-eps)*np.exp(-a*s)+(eps-a)*np.exp(-b*s))/(b-a))
            h = [sum(float(p.nth(j))*roots[j-1] for j in range(1, 8))
                 for p in (p0, p1)]
            target = np.exp(-s)*np.eye(2)+(1-np.exp(-s))*(
                h[0]*dense(PAIR[0])+h[1]*dense(PAIR[1]))
            np.testing.assert_allclose(val, target, atol=5e-8, rtol=1e-9)

    def test_threshold_at_selector_peaks(self):
        """High-precision samples, including the borderline radius one."""
        p0, p1 = selector()
        with mp.workdps(60):
            for shift in (12, 24, 60):
                eps = mp.mpf(2)**(-shift)
                for k, x in enumerate((mp.mpf(1)/4, mp.mpf(3)/4)):
                    times = -mp.log(x)/eps**2
                    values = []
                    for j in range(1, 8):
                        b = (1+mp.sqrt(1-4*j*eps**2))/2
                        a = j*eps**2/b
                        values.append(((b-eps)*mp.exp(-a*times)
                                      + (eps-a)*mp.exp(-b*times))/(b-a))
                    h = [mp.fsum(mp.mpf(str(p.nth(j)))*values[j-1]
                                 for j in range(1, 8)) for p in (p0, p1)]
                    self.assertLess(abs(h[k]-(1-eps)), 300*eps**2)
                    self.assertLess(abs(h[1-k]), 300*eps**2)
                    self.assertLess(sum(map(abs, h)), 1-eps/2)


if __name__ == "__main__":
    unittest.main()
