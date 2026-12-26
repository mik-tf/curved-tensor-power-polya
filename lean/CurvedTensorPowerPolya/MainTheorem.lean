module

public import CurvedTensorPowerPolya.HemisphereClassification

@[expose] public section

/-!
# Main Theorems: Curved-Manifold Tensor-Power Polya and Sharp Hemisphere Classification

This module exports the top-level theorems of the paper:
1. **Theorem A (Necessity)**: `curved_tensor_power_necessity` (both Dirichlet and Neumann),
   `curved_tensor_power_necessity_dirichlet`, `curved_tensor_power_necessity_neumann`,
   `heat_trace_violation_kills_all_powers_dirichlet`, `heat_trace_violation_kills_all_powers_neumann`.
2. **Theorem A (Sufficiency)**: `curved_tensor_power_sufficiency_dirichlet`,
   `curved_tensor_power_sufficiency_neumann`, `upward_closure_dirichlet`.
3. **Theorem B (Sharp Hemisphere Classification)**:
   `hemisphere_dirichlet_fails_ge7_all_n`, `hemisphere_dirichlet_fails_ge7_via_necessity`,
   `hemisphere_sharp_threshold_table` (`n_0(S^d_+) = 1, 2, 2, 3, 11, none` for `d = 2, 3, 4, 5, 6, >= 7`).
-/

namespace CurvedTensorPowerPolya

open Real MeasureTheory

/-- **Theorem A (Combined Necessity, Dirichlet and Neumann)**:
For any dimension `d ≥ 1` and volume `V > 0`:
1. If Dirichlet Polya `N_n(Λ) ≤ W(M^n; Λ)` holds at even ONE power `n ≥ 1` with a positive
   spectral gap `lam₁ > 0`, then `Θ(t) < clHeat d V t` strictly for ALL `t > 0`.
2. If Neumann Polya `W(M^n; Λ) ≤ N_n(Λ)` holds at even ONE power `n ≥ 1` with the zero mode
   (`1 ≤ N_n(Λ)` for `Λ > 0`), then `clHeat d V t < Θ(t)` strictly for ALL `t > 0`. -/
theorem curved_tensor_power_necessity {d : ℕ} {V : ℝ} (hd : 1 ≤ d) (hV : 0 < V) :
    (∀ {n : ℕ} {lam₁ : ℝ} {Θ N_n : ℝ → ℝ}, 1 ≤ n → 0 < lam₁ →
      (∀ t, 0 < t → 0 ≤ Θ t) →
      (∀ t, 0 < t → IntegrableOn (fun Λ : ℝ => exp (-t * Λ) * N_n Λ) (Set.Ioi 0)) →
      (∀ t, 0 < t → (Θ t) ^ n = t * ∫ Λ in Set.Ioi (0 : ℝ), exp (-t * Λ) * N_n Λ) →
      (∀ Λ, 0 ≤ Λ → N_n Λ ≤ weyl (d : ℝ) V n Λ) →
      (∀ Λ, 0 < Λ → Λ < lam₁ → N_n Λ = 0) →
      ∀ t, 0 < t → Θ t < clHeat (d : ℝ) V t) ∧
    (∀ {n : ℕ} {Θ N_n : ℝ → ℝ}, 1 ≤ n →
      (∀ t, 0 < t → 0 ≤ Θ t) →
      (∀ t, 0 < t → IntegrableOn (fun Λ : ℝ => exp (-t * Λ) * N_n Λ) (Set.Ioi 0)) →
      (∀ t, 0 < t → (Θ t) ^ n = t * ∫ Λ in Set.Ioi (0 : ℝ), exp (-t * Λ) * N_n Λ) →
      (∀ Λ, 0 ≤ Λ → weyl (d : ℝ) V n Λ ≤ N_n Λ) →
      (∀ Λ, 0 < Λ → 1 ≤ N_n Λ) →
      ∀ t, 0 < t → clHeat (d : ℝ) V t < Θ t) :=
  ⟨fun hn hlam₁ hΘ hInt hLap hPolya hGap =>
    curved_tensor_power_necessity_dirichlet hd hV hn hlam₁ hΘ hInt hLap hPolya hGap,
   fun hn hΘ hInt hLap hPolya hZero =>
    curved_tensor_power_necessity_neumann hd hV hn hΘ hInt hLap hPolya hZero⟩

/-- **Master Summary Theorem**:
Bundles the complete sharp hemisphere Dirichlet Polya threshold table
(`n_0(S^d_+) = 1, 2, 2, 3, 11, none` for `d = 2, 3, 4, 5, 6, >= 7`) together with the
all-powers failure of `(S^d_+)^n` for every `d ≥ 7` via Theorem A necessity. -/
theorem hemisphere_complete_classification :
    (∀ n, 1 ≤ n → ∀ Λ, 0 ≤ Λ → hemiCount 2 n Λ ≤ hemiWeyl 2 n Λ) ∧
    (hemiWeyl 3 1 3 < hemiCount 3 1 3 ∧
      ∀ n, 2 ≤ n → ∀ Λ, 0 ≤ Λ → hemiCount 3 n Λ ≤ hemiWeyl 3 n Λ) ∧
    (hemiWeyl 4 1 4 < hemiCount 4 1 4 ∧
      ∀ n, 2 ≤ n → ∀ Λ, 0 ≤ Λ → hemiCount 4 n Λ ≤ hemiWeyl 4 n Λ) ∧
    (hemiWeyl 5 1 5 < hemiCount 5 1 5 ∧ hemiWeyl 5 2 10 < hemiCount 5 2 10 ∧
      ∀ n, 3 ≤ n → ∀ Λ, 0 ≤ Λ → hemiCount 5 n Λ ≤ hemiWeyl 5 n Λ) ∧
    ((∀ n, 1 ≤ n → n ≤ 10 → ∃ Λ, 0 < Λ ∧ hemiWeyl 6 n Λ < hemiCount 6 n Λ) ∧
      ∀ n, 11 ≤ n → ∀ Λ, 0 ≤ Λ → hemiCount 6 n Λ ≤ hemiWeyl 6 n Λ) ∧
    (∀ d : ℕ, 7 ≤ d →
      clHeat (d : ℝ) (hemisphereVol d) (1 / 2) < hemiHeatTrace d (1 / 2) ∧
      ∀ n : ℕ, 1 ≤ n → hemiWeyl d n ((n * d : ℕ) : ℝ) < hemiCount d n ((n * d : ℕ) : ℝ)) :=
  hemisphere_sharp_threshold_table

end CurvedTensorPowerPolya
