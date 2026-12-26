"""Independent regression tests for the exact input certificates."""
from fractions import Fraction as F
from pathlib import Path
import json
import unittest

from exact_data import (certificate, components, generate, prove_model,
                        read_matrix, verify_lyapunov)

DATA = Path(__file__).resolve().parents[1] / "examples"


class InputCertificates(unittest.TestCase):
    def test_reconstruct_from_sparse_data(self):
        raw = generate()
        self.assertEqual(raw.encode("utf-8"), (DATA / "fast-lyapunov.json").read_bytes())
        data = json.loads(raw)
        self.assertEqual(len(data["systems"]), 9)
        self.assertEqual(data["margin"], "1/4")
        self.assertEqual(len(data["certificates"]), 38)
        self.assertEqual(max(len(c["D"]) for c in data["certificates"]), 8)
        for record in data["certificates"]:
            D, H = ([[F(x) for x in row] for row in record[key]] for key in ("D", "H"))
            verify_lyapunov(D, H)

    def test_component_pattern_under_permutation(self):
        # The first and last coordinates form one component. The middle
        # coordinate only influences them, so it forms a separate block.
        matrix = [{0: F(-1), 1: F(1000), 2: F(2)}, {1: F(-2)}, {0: F(-2), 2: F(-1)}]
        rotation, singleton = components(matrix)
        self.assertEqual(certificate(rotation), ((F(2, 3), 0), (0, F(2, 3))))
        self.assertEqual(certificate(singleton), ((F(2, 7),),))

    def test_reject_unstable_shift_and_altered_certificates(self):
        with self.assertRaisesRegex(ValueError, "nonpositive Schur pivot"):
            certificate(((F(-1, 8),),))
        with self.assertRaisesRegex(ValueError, "singular Lyapunov equation"):
            certificate(((F(-1, 4),),))
        with self.assertRaisesRegex(ValueError, "Lyapunov residual"):
            verify_lyapunov(((F(-1),),), ((F(1),),))

    def test_reject_corrupted_inputs(self):
        record = {"shape": [1, 1], "nonzero": [[0, 0, "1"], [0, 0, "-1"]]}
        with self.assertRaisesRegex(ValueError, "duplicate"):
            read_matrix(record, 1)
        data = json.loads((DATA / "timing.json").read_bytes())
        data["Lambda"]["nonzero"][0][2] = "-3"
        with self.assertRaisesRegex(ValueError, "wrong equilibrium"):
            prove_model(data, {}, 1, False)
        data = json.loads((DATA / "timing.json").read_bytes())
        data["R"][0]["nonzero"][0][2] = "2"
        with self.assertRaisesRegex(ValueError, "annihilate graph"):
            prove_model(data, {}, 1, False)
