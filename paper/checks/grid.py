"""Finite grid construction for small finite families.

This reference code computes G_{m,k} for an arbitrary chosen T,N (and
a numerical norm). The theorem's default large N is not intended for
brute-force enumeration. A state records the active label just after a
cell and *before* a possible mark. A change of label needs a mark.
"""
from __future__ import annotations

from itertools import product

import numpy as np


def reset_products(resets, depth):
    """Include the empty product, then all pure reset words up to depth."""
    if depth < 0:
        raise ValueError("reset depth must be nonnegative")
    eye = np.eye(resets[0].shape[0])
    layer = [eye]
    yield eye
    for _ in range(depth):
        layer = [r @ x for r in resets for x in layer]
        yield from layer


def grid_words(modes, T, N, depth, eps):
    """Generate all Euler words, redundant representatives allowed.

    modes consists of triples (F_i,G_i,R_i) in fast time.
    """
    if T <= 0 or N < 1 or not modes:
        raise ValueError("expected a nonempty family, T>0, and N>=1")
    resets = [r for _, _, r in modes]
    gaps = list(reset_products(resets,depth))
    h = T / N
    steps = [np.eye(f.shape[0]) + h * (f + eps*a) for f,a,_ in modes]

    def follow(value, active, remaining):
        if remaining == 0:
            yield value
            for gap in gaps:
                yield gap @ resets[active] @ value
            return
        yield from follow(steps[active] @ value, active, remaining-1)
        for gap, next_index in product(gaps,range(len(modes))):
            new = steps[next_index] @ gap @ resets[active] @ value
            yield from follow(new, next_index, remaining-1)

    for prefix, index in product(gaps,range(len(modes))):
        yield from follow(steps[index] @ prefix, index, N-1)


def grid_norm(modes, T, N, depth, eps):
    return max(np.linalg.norm(x,ord=2)
               for x in grid_words(modes,T,N,depth,eps))
