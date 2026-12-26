# Provenance

This file records how the paper was made. The numerical checks and figures can be reproduced from `code/`, and the formal proofs from `lean/`.

## Timeline

| Date | Step |
|:--|:--|
| 2026-12-26 | The heat-trace criterion and first proofs were derived, with four exploratory check scripts. |
| 2026-12-26 | A separate AI audit of those proofs found them sound with seven corrections. It corrected the hemisphere table to first powers 1, 2, 2, 3, 11 and none for d >= 7. |
| 2026-12-26 | The manuscript was written with all seven corrections applied. The exact hemisphere computation was rewritten and archived in `results/`. |
| 2026-12-26 | The references were checked against their published records, and a news check was run. |
| 2026-12-26 | An independent AI mathematical review of the finished manuscript and an independent boundary-hypothesis scan were run; all reported minor corrections were applied. |
| 2026-12-26 | The Lean 4 formalization (`lean/CurvedTensorPowerPolya/`, Mathlib v4.36.0) was completed and checked with `lake build`, `#print axioms` (168 public theorems, standard axioms only), and `leanchecker`. |
| 2026-12-26 | Round-2 formalization-scope wording fix applied; Round-3 independent ChatGPT referee returned ACCEPT (10.0/10, zero regressions). |

## Not done

- No human referee has examined the proof.
- The Lean 4 project proves the complete Dirichlet hemisphere classification unconditionally. For Theorem 1, Lean proves necessity given the Laplace identity, integrability and the spectral gap or zero mode. It proves sufficiency from the strict heat inequality and estimates for tensor powers established in the text, including Riesz bounds, peeling, and the Neumann doubling and Gibbs estimates. Those tensor-power and PDE estimates, Corollaries 1 and 2, the Neumann hemisphere theorem, and Proposition 2 are proved in the text rather than in Lean.
- The threshold n_0(M) in the heat-trace criterion is not explicit.
- The Python hemisphere certificate covers integer energies up to 12000 in dimensions 3 to 6. Larger energies are covered by the written proof and by the Lean formalization.

## Authorship

The author is Michaël Perreault. The use of AI is stated in the paper.
