# Curved-Manifold Tensor-Power Pólya Inequalities and the Sharp Hemisphere Dichotomy

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-27.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25672384.svg)](https://doi.org/10.5281/zenodo.25672384)

Archived at [doi:10.5281/zenodo.25672384](https://doi.org/10.5281/zenodo.25672384).

Pólya's conjecture compares the number of Laplace eigenvalues below an energy with the leading Weyl term. On a curved manifold the comparison can fail. This paper decides, by a condition on the heat trace of one factor, when it holds for high Cartesian powers of a compact manifold with boundary. For round hemispheres it finds every power for which it holds.

## Main results

- **Heat-trace criterion.** Let M be a compact smooth Riemannian manifold of dimension d >= 2 with nonempty smooth boundary. Some Cartesian power of M satisfies the sharp Dirichlet Pólya inequality at every energy if and only if the Dirichlet heat trace is strictly below `(4 pi t)^(-d/2) |M|` for every t > 0. Then all sufficiently high powers satisfy it. The Neumann statement holds with the inequalities reversed.
- **Nonpositive curvature.** Every smooth bounded domain in a Cartan-Hadamard manifold satisfies the Dirichlet inequality after enough powers.
- **Nonnegative Ricci curvature.** Every compact manifold with nonnegative Ricci curvature and convex boundary satisfies the Neumann inequality after enough powers. Convexity means a nonnegative second fundamental form.
- **Round hemispheres, Dirichlet.** The first power that satisfies the inequality is given below, and every later power satisfies it too. For d >= 7 no power does.
- **Round hemispheres, Neumann.** Every power satisfies the inequality in every dimension d >= 2.

| Dimension d | 2 | 3 | 4 | 5 | 6 | 7 or more |
|:--|:-:|:-:|:-:|:-:|:-:|:-:|
| First good Dirichlet power | 1 | 2 | 2 | 3 | 11 | none |

## Contents

| Path | What it is |
|:--|:--|
| `curved-tensor-power-polya.pdf`, `paper.md` | The paper and its source |
| `intro/` | A plain-language introduction |
| `lean/` | Lean 4 formalization on Mathlib v4.36.0 |
| `code/` | Exact hemisphere computation, boundary scan, heat-trace cross-check and figure script |
| `results/` | Archived outputs of the Python scripts and Lean build, plus file checksums |
| `figures/` | The three figures, PDF and PNG |
| `PROVENANCE.md` | How the paper was made and what has not been done |

## Verification

```sh
pip install -r code/requirements.txt
make check      # reruns the Python check scripts
make figures    # rebuilds the figures
make pdf        # rebuilds the PDF files
make lean       # needs elan; downloads the Mathlib cache and builds the Lean project
```

The Lean 4 project (`lean/CurvedTensorPowerPolya/`) builds with zero `sorry` and zero `native_decide`, uses strictly the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and passes `leanchecker`. It formally proves the complete Dirichlet hemisphere classification unconditionally (all dimensions `d >= 2`). For the heat-trace equivalence theorem, Lean proves necessity given the Laplace identity, integrability and the spectral gap or zero mode. It proves sufficiency from the strict heat inequality and estimates for tensor powers established in the text, including Riesz bounds, peeling, and the Neumann doubling and Gibbs estimates. `code/verify_hemisphere_classification.py` provides an independent exact Python certificate (integers and fractions only) for the finite range of the hemisphere classification; `code/verify_boundary_scan.py` runs an independent boundary-hypothesis scan; `code/verify_heat_and_regimes.py` uses floating-point numbers for heat samples and is not part of any proof.

## Cite as

Michaël Perreault, *Curved-Manifold Tensor-Power Pólya Inequalities and the Sharp Hemisphere Dichotomy*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The text and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The accompanying code and Lean 4 project are licensed under the MIT License (`LICENSE`).
