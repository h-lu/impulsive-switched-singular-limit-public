# Singular limits of maximal Lyapunov exponents under arbitrary impulsive switching

Haibo Lu, Shanghai Institute of Technology, December 24, 2026

The [English paper](paper.pdf), [TeX entry point](paper.tex),
[source comparison](SOURCE-CHECK.md) and [reproduction guide](examples/README.md)
are self-contained. The analytic arguments in the paper cover all admissible
signals; the programs verify specific matrix data, enclosures and finite checks.

## Local reproduction

Run from the extracted project root. The pinned Python dependencies are listed
in [requirements.txt](requirements.txt). Building the paper also requires GNU
Make, latexmk, pdfLaTeX, amsart, Latin Modern, microtype, mathtools, booktabs,
geometry, hyperref, PGF/TikZ and Poppler. The reference environment used CPython
3.14.4 and pdfTeX 1.40.28. PDF bytes and floating-point output may differ across
versions.

```sh
make verify
make decisions
make reproduce
make portable
```

- `make verify` checks the [manifest](MANIFEST.sha256), manuscript metadata,
  cross-references and local links. It checks nine systems in their original
  coordinates and recomputes the [38 rational Lyapunov certificates](examples/fast-lyapunov.json).
- `make decisions` generates the six decision examples from rational matrices
  and checks their hashes.
- `make reproduce` rebuilds examples, certificates, figures and the English
  paper in a clean directory, compares bytes and runs the regression tests.
  `make critical` runs the six checks on observation, cuts and clocks;
  see the [computational guide](examples/README.md).
- `make paper` builds `build/paper.pdf`. `make package` packages the verified
  materials, and `make portable` extracts and reproduces the package.
  Check the resulting files with `sha256sum --check artifacts/SHA256SUMS`.

The computations are local and concern the specified finite data and certificates.
The all-signal and limit theorems rely on the analytic proofs in the English paper.

## Reuse

© 2026 Haibo Lu. The paper, its TeX sources, figures and accompanying
exposition are available under [CC BY 4.0](CC-BY-4.0.txt).
The computational code and example data are available under
[Apache-2.0](LICENSE). The bundled outputs illustrate finite checks.
The original PDF is the reference edition.
