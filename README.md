# Singular limits of maximal Lyapunov exponents under arbitrary impulsive switching

[![Lean toolchain](https://img.shields.io/badge/dynamic/json?url=https%3A%2F%2Fraw.githubusercontent.com%2Fh-lu%2Fimpulsive-switched-singular-limit-public%2Fmain%2Flean%2Fversion.json&query=%24.lean&label=Lean)](lean/lean-toolchain)
[![Lean CI](https://github.com/h-lu/impulsive-switched-singular-limit-public/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/impulsive-switched-singular-limit-public/actions/workflows/lean.yml)

**Haibo Lu** · Shanghai Institute of Technology · 24 December 2026

[Read the paper](paper/paper.pdf) · [TeX](paper/paper.tex) · [Reproduce the computations](paper/examples/README.md) · [Inspect the three Lean statements](lean/Results/Challenge.lean)

Can slow dynamics predict long-time growth when a reset can occur before
the fast component relaxes? Two rational modes give a counterexample.
Both reduced exponents equal $-1$, while the full exponent has positive
and negative cluster values as the time-scale ratio tends to zero.
When the fast flow–reset products are bounded, the full exponent converges.

## What is checked in Lean

| Paper | Target | Content |
|---|---|---|
| Theorem 1.1, p. 3 | [Impulsive.theorem_1_1](lean/Results/Challenge.lean#L163) | The rational pair, oscillatory profile and exact cluster interval |
| Theorem 1.3, p. 3 | [Impulsive.theorem_1_3](lean/Results/Challenge.lean#L186) | Convergence, comparisons, both strictness examples, uniform estimates and their converse |
| Theorem 4.3, p. 15 | [Impulsive.theorem_4_3](lean/Results/Challenge.lean#L296) | Contact rates on invariant quotients and the full-space limit |

The [mathematical guide](lean/README.md) describes the hypotheses,
quantifiers and proof organization. One [Comparator file](lean/comparator.json)
selects all three [proved declarations](lean/Results/Solution.lean).
The rest of the paper lies outside this formalization.

## Reproduction

The 48-page reference [PDF](paper/paper.pdf) has SHA-256
`bf049aceee013864fb50cc9bb3e7fa304600af9ea29ccf214c5c622249c391f6`.
With Python 3.11 or newer and GNU Make, the following checks need no
third-party Python packages.

```sh
sha256sum --check SHA256SUMS
make -C paper verify
python3 lean/check.py
```

For the full computation use the [pinned environment](paper/requirements.txt)
and the TeX and Poppler tools in the [paper guide](paper/README.md).
`make -C paper reproduce` rebuilds the examples, runs the tests and
compares the figure and paper byte for byte. The numerical checks
cover specific systems and finite words. The paper gives the
all-signal arguments. See the [source comparison](paper/SOURCE-CHECK.md)
for the relation to earlier work.

For Lean, install elan and follow the [build instructions](lean/README.md).
The version badge reads a file checked against `lean-toolchain`. The
[CI workflow](.github/workflows/lean.yml) runs only on manual dispatch.
Its status covers file integrity, the Lean build and axiom checks.
Neither badge reports a Palomar verdict.

## Attribution

The [paper](paper/paper.pdf) discloses the use of AI. The [proof guide](lean/README.md)
describes the role of AI in the formalization. The paper, TeX sources,
figures and accompanying manuscript exposition are © 2026 Haibo Lu,
licensed under [CC BY 4.0](licenses/CC-BY-4.0.txt). The code, example
data, formalization and its documentation are distributed under
[Apache-2.0](LICENSE). See [NOTICE](NOTICE) for third-party material.
