module

public import CurvedTensorPowerPolya.WeylConstants

@[expose] public section

/-!
# Theorem A: Curved-Manifold Heat-Trace Equivalence for Tensor-Power Polya

This module formalizes both directions of Theorem A (including all referee fixes):
1. Concrete discrete-spectrum identities and inequalities: exact Laplace identity
   `discrete_laplace_eq`, Chernoff upper bound `discrete_chernoff`, Markov and
   Riesz splitting inequalities, and the two simplex convexity lemmas
   (`discrete_convex_rpow_neg_half_sum`, `discrete_jensen_log_one_add`).
2. **Necessity (Theorem A, necessary direction)**: Polya at even ONE power `n ≥ 1`
   implies the STRICT global heat-trace inequality `Θ(t) < cl(t)` (Dirichlet) or
   `cl(t) < Θ(t)` (Neumann) for EVERY `t > 0`. Consequently, equality or violation
   at even ONE `t₀ > 0` rules out EVERY power `n ≥ 1`.
3. **Sufficiency (Theorem A, sufficient direction)**:
   - Exact `m`-fold binomial damped Riesz sum bound (`binomial_damped_riesz_bound`),
   - Uniform heat-trace gap extraction on `[t₁, ∞)` (Dirichlet) and `[t_min, t_max]` (Neumann),
   - Full Dirichlet sufficiency (`curved_tensor_power_sufficiency_dirichlet`),
   - Full Neumann sufficiency (`curved_tensor_power_sufficiency_neumann`),
   - Upward closure lemma (`upward_closure_dirichlet`).
-/

namespace CurvedTensorPowerPolya

open Real MeasureTheory Finset

/-! ### Part 1: Discrete-spectrum identities and convexity lemmas -/

/-- Discrete eigenvalue counting function `N(Λ) = #{i ∈ s : μ i ≤ Λ}`. -/
noncomputable def discreteCount {ι : Type*} [DecidableEq ι] (s : Finset ι) (μ : ι → ℝ)
    (Λ : ℝ) : ℝ :=
  ((s.filter fun i => μ i ≤ Λ).card : ℝ)

/-- Discrete Riesz mean of order `γ`: `R_γ(Λ) = ∑_{i ∈ s} (Λ - μ i)_+^γ`. -/
noncomputable def discreteRiesz {ι : Type*} (s : Finset ι) (μ : ι → ℝ) (γ Λ : ℝ) : ℝ :=
  ∑ i ∈ s, posPart (Λ - μ i) ^ γ

private lemma integrableOn_finset_sum_aux {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (A : Set ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) A volume) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) A volume := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : IntegrableOn (f a) A volume := hf a (Finset.mem_insert_self a s)
    have hfs : IntegrableOn (fun x => ∑ i ∈ s, f i x) A volume :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hfs

private lemma setIntegral_finset_sum_aux {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (A : Set ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) A volume) :
    ∫ x in A, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in A, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : IntegrableOn (f a) A volume := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, IntegrableOn (f i) A volume :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : IntegrableOn (fun x => ∑ i ∈ s, f i x) A volume :=
      integrableOn_finset_sum_aux s f A hfs
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew, MeasureTheory.integral_add hfa hsum_int, ih hfs, Finset.sum_insert ha]

/-- Exact Laplace-Stieltjes identity for any finite nonnegative spectrum:
`∑_{i ∈ s} exp(-t μ_i) = t * ∫_0^∞ exp(-t Λ) N(Λ) dΛ` for all `t > 0`. -/
theorem discrete_laplace_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (μ : ι → ℝ)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) {t : ℝ} (ht : 0 < t) :
    ∑ i ∈ s, exp (-t * μ i) =
      t * ∫ Λ in Set.Ioi (0 : ℝ), exp (-t * Λ) * discreteCount s μ Λ := by
  have hcount : ∀ Λ : ℝ, exp (-t * Λ) * discreteCount s μ Λ =
      ∑ i ∈ s, (if μ i ≤ Λ then exp (-t * Λ) else 0) := by
    intro Λ
    unfold discreteCount
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hint_term : ∀ i ∈ s,
      IntegrableOn (fun Λ : ℝ => if μ i ≤ Λ then exp (-t * Λ) else 0) (Set.Ioi (0 : ℝ)) := by
    intro i _
    have hbase := integrableOn_exp_neg_mul_Ioi ht le_rfl
    have hmeas : MeasurableSet {Λ : ℝ | μ i ≤ Λ} := measurableSet_Ici
    have hind : (fun Λ : ℝ => if μ i ≤ Λ then exp (-t * Λ) else 0) =
        Set.indicator {Λ : ℝ | μ i ≤ Λ} (fun Λ : ℝ => exp (-t * Λ)) := by
      ext Λ; simp [Set.indicator]
    rw [hind]
    exact hbase.indicator hmeas
  have hswap : ∫ Λ in Set.Ioi (0 : ℝ), exp (-t * Λ) * discreteCount s μ Λ =
      ∑ i ∈ s, ∫ Λ in Set.Ioi (0 : ℝ), (if μ i ≤ Λ then exp (-t * Λ) else 0) := by
    simp_rw [hcount]
    exact setIntegral_finset_sum_aux s _ (Set.Ioi 0) hint_term
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hμi : 0 ≤ μ i := hμ i hi
  have hind : (fun Λ : ℝ => if μ i ≤ Λ then exp (-t * Λ) else 0) =
      Set.indicator (Set.Ici (μ i)) (fun Λ : ℝ => exp (-t * Λ)) := by
    ext Λ; simp [Set.indicator]
  rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ici]
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ici (μ i) =
      if μ i = 0 then Set.Ioi (0 : ℝ) else Set.Ici (μ i) := by
    split_ifs with h0
    · rw [h0]; ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici, and_iff_left_iff_imp]
      exact le_of_lt
    · ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici, and_iff_right_iff_imp]
      intro hx; exact lt_of_lt_of_le (lt_of_le_of_ne hμi (Ne.symm h0)) hx
  have hInt_eq : ∫ Λ in Set.Ioi (0 : ℝ) ∩ Set.Ici (μ i), exp (-t * Λ) =
      ∫ Λ in Set.Ioi (μ i), exp (-t * Λ) := by
    rw [hinter]
    split_ifs with h0
    · rw [h0]
    · exact MeasureTheory.integral_Ici_eq_integral_Ioi
  rw [hInt_eq, integral_exp_neg_mul_Ioi_eq ht hμi]
  field_simp

/-- Elementary Chernoff upper bound for any finite spectrum:
`N(Λ) ≤ exp(t Λ) ∑_{i ∈ s} exp(-t μ_i)` for all `t > 0`, `Λ : ℝ`. -/
theorem discrete_chernoff {ι : Type*} [DecidableEq ι] (s : Finset ι) (μ : ι → ℝ)
    {t : ℝ} (ht : 0 < t) (Λ : ℝ) :
    discreteCount s μ Λ ≤ exp (t * Λ) * ∑ i ∈ s, exp (-t * μ i) := by
  unfold discreteCount
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · simp only [Nat.cast_one]
    rw [← exp_add, ← exp_zero]
    exact exp_le_exp.mpr (by nlinarith)
  · simp only [Nat.cast_zero]; positivity

/-- Elementary Markov bound `N(Λ) ≤ D^(-γ) R_γ(Λ + D)` for `γ > 0, D > 0`. -/
theorem discrete_markov_rpow {ι : Type*} [DecidableEq ι] (s : Finset ι) (μ : ι → ℝ)
    {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) (Λ : ℝ) :
    discreteCount s μ Λ ≤ D ^ (-γ) * discreteRiesz s μ γ (Λ + D) := by
  unfold discreteCount discreteRiesz
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · simp only [Nat.cast_one]
    have hpos : D ≤ posPart (Λ + D - μ i) := by
      rw [posPart_eq_self (by linarith)]; linarith
    have hpow : D ^ γ ≤ posPart (Λ + D - μ i) ^ γ := rpow_le_rpow hD.le hpos hγ.le
    calc (1 : ℝ) = D ^ (-γ) * D ^ γ := by rw [← rpow_add hD, neg_add_cancel, rpow_zero]
      _ ≤ D ^ (-γ) * posPart (Λ + D - μ i) ^ γ := by gcongr
  · simp only [Nat.cast_zero]
    exact mul_nonneg (rpow_nonneg hD.le _) (rpow_nonneg (posPart_nonneg _) _)

/-- Pointwise Riesz splitting bound for `d ≥ 2`, `D > 0`:
`R_{(d-1)/2}(Λ) ≤ D^(-1/2) R_{d/2}(Λ) + D^((d-1)/2) N(Λ)`. -/
theorem discrete_riesz_split {ι : Type*} [DecidableEq ι] (s : Finset ι) (μ : ι → ℝ)
    {d : ℕ} (hd : 2 ≤ d) {D : ℝ} (hD : 0 < D) (Λ : ℝ) :
    discreteRiesz s μ (((d : ℝ) - 1) / 2) Λ ≤
      D ^ (-(1 / 2 : ℝ)) * discreteRiesz s μ ((d : ℝ) / 2) Λ +
        D ^ (((d : ℝ) - 1) / 2) * discreteCount s μ Λ := by
  unfold discreteRiesz discreteCount
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : 0 < ((d : ℝ) - 1) / 2 := by linarith
  by_cases hμ : μ i ≤ Λ
  · simp only [hμ, ↓reduceIte, Nat.cast_one, mul_one]
    set E : ℝ := Λ - μ i
    have hE : 0 ≤ E := by linarith
    rw [posPart_eq_self hE]
    by_cases hED : E ≤ D
    · have hle : E ^ (((d : ℝ) - 1) / 2) ≤ D ^ (((d : ℝ) - 1) / 2) :=
        rpow_le_rpow hE hED h1.le
      have hnn : 0 ≤ D ^ (-(1 / 2 : ℝ)) * E ^ ((d : ℝ) / 2) := by positivity
      linarith
    · push Not at hED
      have hEpos : 0 < E := lt_trans hD hED
      have hinv : E ^ (-(1 / 2 : ℝ)) ≤ D ^ (-(1 / 2 : ℝ)) := by
        rw [rpow_neg hEpos.le, rpow_neg hD.le]
        exact inv_anti₀ (rpow_pos_of_pos hD _) (rpow_le_rpow hD.le hED.le (by norm_num))
      have heq : E ^ (((d : ℝ) - 1) / 2) = E ^ (-(1 / 2 : ℝ)) * E ^ ((d : ℝ) / 2) := by
        rw [← rpow_add hEpos]; congr 1; ring
      have hle : E ^ (((d : ℝ) - 1) / 2) ≤ D ^ (-(1 / 2 : ℝ)) * E ^ ((d : ℝ) / 2) := by
        rw [heq]; gcongr
      have hnn : 0 ≤ D ^ (((d : ℝ) - 1) / 2) := by positivity
      linarith
  · push Not at hμ
    simp only [not_le.mpr hμ, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero]
    rw [posPart_eq_zero (by linarith), zero_rpow h1.ne', zero_rpow (by linarith), mul_zero]

/-- Elementary AM-GM bound for order `1/2`:
`R_{1/2}(Λ) ≤ (1 / (2 √D)) * R_1(Λ + D)` for `D > 0`. -/
theorem discrete_riesz_half_le_one {ι : Type*} (s : Finset ι) (μ : ι → ℝ)
    {D : ℝ} (hD : 0 < D) (Λ : ℝ) :
    discreteRiesz s μ (1 / 2) Λ ≤ (1 / (2 * √D)) * discreteRiesz s μ 1 (Λ + D) := by
  unfold discreteRiesz
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [rpow_one, ← sqrt_eq_rpow]
  have hsD : 0 < √D := sqrt_pos.mpr hD
  by_cases hμ : μ i ≤ Λ
  · have hE : 0 ≤ Λ - μ i := by linarith
    rw [posPart_eq_self hE, posPart_eq_self (by linarith)]
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    have hsq : (√(Λ - μ i) - √D) ^ 2 ≥ 0 := sq_nonneg _
    have h1 : √(Λ - μ i) ^ 2 = Λ - μ i := sq_sqrt hE
    have h2 : √D ^ 2 = D := sq_sqrt hD.le
    nlinarith
  · push Not at hμ
    rw [posPart_eq_zero (by linarith), sqrt_zero]
    exact mul_nonneg (by positivity) (posPart_nonneg _)

/-- Simplex convexity bound for `τ ↦ τ^(-1/2)` proved via two applications of Cauchy-Schwarz:
for `r ≥ 1`, `τ_i > 0`, and `∑ τ_i ≤ Λ`, we have `r^(3/2) / √Λ ≤ ∑ τ_i^(-1/2)`. -/
theorem discrete_convex_rpow_neg_half_sum {r : ℕ} (hr : 1 ≤ r) {τ : Fin r → ℝ}
    (hτ : ∀ i, 0 < τ i) {Λ : ℝ} (hΛ : 0 < Λ) (hsum : ∑ i : Fin r, τ i ≤ Λ) :
    (r : ℝ) ^ (3 / 2 : ℝ) / √Λ ≤ ∑ i : Fin r, (τ i) ^ (-(1 / 2 : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hcs1 : ((r : ℝ)) ^ 2 ≤
      (∑ i : Fin r, (τ i) ^ (1 / 2 : ℝ)) * (∑ i : Fin r, (τ i) ^ (-(1 / 2 : ℝ))) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
      (fun i => (τ i) ^ (1 / 4 : ℝ)) (fun i => (τ i) ^ (-(1 / 4 : ℝ)))
    have hlhs : ∑ i : Fin r, (τ i) ^ (1 / 4 : ℝ) * (τ i) ^ (-(1 / 4 : ℝ)) = (r : ℝ) := by
      have h1 : ∑ i : Fin r, (τ i) ^ (1 / 4 : ℝ) * (τ i) ^ (-(1 / 4 : ℝ)) =
          ∑ _i : Fin r, (1 : ℝ) :=
        Finset.sum_congr rfl fun i _ => by rw [← rpow_add (hτ i)]; norm_num
      rw [h1]; simp
    have hr1 : ∑ i : Fin r, ((τ i) ^ (1 / 4 : ℝ)) ^ 2 = ∑ i : Fin r, (τ i) ^ (1 / 2 : ℝ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← rpow_natCast, ← rpow_mul (hτ i).le]; norm_num
    have hr2 : ∑ i : Fin r, ((τ i) ^ (-(1 / 4 : ℝ))) ^ 2 =
        ∑ i : Fin r, (τ i) ^ (-(1 / 2 : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← rpow_natCast, ← rpow_mul (hτ i).le]; norm_num
    rw [hlhs, hr1, hr2] at h
    exact h
  have hcs2 : ∑ i : Fin r, (τ i) ^ (1 / 2 : ℝ) ≤ √(r : ℝ) * √Λ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
      (fun _ => (1 : ℝ)) (fun i => (τ i) ^ (1 / 2 : ℝ))
    have hr1 : ∑ _i : Fin r, (1 : ℝ) ^ 2 = (r : ℝ) := by simp
    have hr2 : ∑ i : Fin r, ((τ i) ^ (1 / 2 : ℝ)) ^ 2 = ∑ i : Fin r, τ i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← rpow_natCast, ← rpow_mul (hτ i).le]; norm_num
    have hl : ∑ i : Fin r, (1 : ℝ) * (τ i) ^ (1 / 2 : ℝ) = ∑ i : Fin r, (τ i) ^ (1 / 2 : ℝ) := by
      simp
    rw [hl, hr1, hr2] at h
    have hle : (∑ i : Fin r, (τ i) ^ (1 / 2 : ℝ)) ^ 2 ≤ (r : ℝ) * Λ :=
      h.trans (mul_le_mul_of_nonneg_left hsum hr_pos.le)
    have hnn : 0 ≤ ∑ i : Fin r, (τ i) ^ (1 / 2 : ℝ) :=
      Finset.sum_nonneg fun i _ => rpow_nonneg (hτ i).le _
    calc ∑ i : Fin r, (τ i) ^ (1 / 2 : ℝ)
        = √((∑ i : Fin r, (τ i) ^ (1 / 2 : ℝ)) ^ 2) := (sqrt_sq hnn).symm
      _ ≤ √((r : ℝ) * Λ) := sqrt_le_sqrt hle
      _ = √(r : ℝ) * √Λ := sqrt_mul hr_pos.le Λ
  have hsum_nn : 0 ≤ ∑ i : Fin r, (τ i) ^ (-(1 / 2 : ℝ)) :=
    Finset.sum_nonneg fun i _ => rpow_nonneg (hτ i).le _
  have hcomb : (r : ℝ) ^ 2 ≤ (√(r : ℝ) * √Λ) * ∑ i : Fin r, (τ i) ^ (-(1 / 2 : ℝ)) :=
    hcs1.trans (mul_le_mul_of_nonneg_right hcs2 hsum_nn)
  rw [div_le_iff₀ (sqrt_pos.mpr hΛ)]
  have hr32 : (r : ℝ) ^ (3 / 2 : ℝ) * √(r : ℝ) = (r : ℝ) ^ 2 := by
    rw [sqrt_eq_rpow, ← rpow_add hr_pos, show (3 / 2 : ℝ) + 1 / 2 = (2 : ℕ) by norm_num,
      rpow_natCast]
  have hs_pos : 0 < √(r : ℝ) := sqrt_pos.mpr hr_pos
  have hmul : (r : ℝ) ^ (3 / 2 : ℝ) * √(r : ℝ) ≤
      ((∑ i : Fin r, (τ i) ^ (-(1 / 2 : ℝ))) * √Λ) * √(r : ℝ) := by
    rw [hr32]
    calc (r : ℝ) ^ 2 ≤ (√(r : ℝ) * √Λ) * ∑ i : Fin r, (τ i) ^ (-(1 / 2 : ℝ)) := hcomb
      _ = ((∑ i : Fin r, (τ i) ^ (-(1 / 2 : ℝ))) * √Λ) * √(r : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul hs_pos

/-- Convexity of `x ↦ log (1 + a * x^(-1/2))` on `(0, ∞)` for `a > 0`, giving the
Neumann simplex Jensen lower bound:
`(1 + a √(r / Λ))^r ≤ ∏_{i=1}^r (1 + a τ_i^(-1/2))` whenever `∑ τ_i ≤ Λ`. -/
theorem discrete_jensen_log_one_add {r : ℕ} (hr : 1 ≤ r) {a : ℝ} (ha : 0 < a)
    {τ : Fin r → ℝ} (hτ : ∀ i, 0 < τ i) {Λ : ℝ} (hΛ : 0 < Λ)
    (hsum : ∑ i : Fin r, τ i ≤ Λ) :
    (1 + a * √((r : ℝ) / Λ)) ^ r ≤ ∏ i : Fin r, (1 + a * (τ i) ^ (-(1 / 2 : ℝ))) := by
  let f : ℝ → ℝ := fun x => log (1 + a * x ^ (-(1 / 2 : ℝ)))
  let f' : ℝ → ℝ := fun x => -(a / 2) / (x ^ (3 / 2 : ℝ) + a * x)
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' x) x := by
    intro x hx
    have hx0 : 0 < x := hx
    have h1 : HasDerivAt (fun t : ℝ => t ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) x :=
      hasDerivAt_rpow_const (Or.inl hx0.ne')
    have h2 : HasDerivAt (fun t : ℝ => 1 + a * t ^ (-(1 / 2 : ℝ)))
        (a * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1))) x := by
      simpa using (h1.const_mul a).const_add 1
    have hpos : 0 < 1 + a * x ^ (-(1 / 2 : ℝ)) := by positivity
    have h3 : HasDerivAt f (a * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) /
        (1 + a * x ^ (-(1 / 2 : ℝ)))) x := h2.log hpos.ne'
    convert h3 using 1
    simp only [f']
    have hx32 : x ^ (3 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1) = 1 := by
      rw [← rpow_add hx0]; norm_num
    have hx1 : x * x ^ (-(1 / 2 : ℝ) - 1) = x ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => lhs; rw [← rpow_one x]
      rw [← rpow_add hx0]; congr 1; ring
    have hden1 : 0 < x ^ (3 / 2 : ℝ) + a * x := by positivity
    have hden2 : 0 < 1 + a * x ^ (-(1 / 2 : ℝ)) := hpos
    rw [div_eq_div_iff hden1.ne' hden2.ne']
    calc -(a / 2) * (1 + a * x ^ (-(1 / 2 : ℝ)))
        = -(a / 2) * (x ^ (3 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1) +
            a * (x * x ^ (-(1 / 2 : ℝ) - 1))) := by rw [hx32, hx1]
      _ = a * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) * (x ^ (3 / 2 : ℝ) + a * x) := by ring
  have hmono_deriv : MonotoneOn (deriv f) (Set.Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
    simp only [f']
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    have hden_le : x ^ (3 / 2 : ℝ) + a * x ≤ y ^ (3 / 2 : ℝ) + a * y := by
      have h1 : x ^ (3 / 2 : ℝ) ≤ y ^ (3 / 2 : ℝ) := rpow_le_rpow hx0.le hxy (by norm_num)
      have h2 : a * x ≤ a * y := by gcongr
      linarith
    have hpos_x : 0 < x ^ (3 / 2 : ℝ) + a * x := by positivity
    have hinv : (y ^ (3 / 2 : ℝ) + a * y)⁻¹ ≤ (x ^ (3 / 2 : ℝ) + a * x)⁻¹ :=
      inv_anti₀ hpos_x hden_le
    simp only [div_eq_mul_inv]
    nlinarith
  have hint_eq : interior (Set.Ioi (0 : ℝ)) = Set.Ioi (0 : ℝ) := interior_Ioi
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f :=
    MonotoneOn.convexOn_of_deriv (convex_Ioi 0)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (hint_eq ▸ hx)).differentiableAt.differentiableWithinAt)
      (by rwa [hint_eq])
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have havg_pos : 0 < ∑ i : Fin r, (1 / (r : ℝ)) • τ i := by
    simp only [smul_eq_mul, ← Finset.mul_sum]
    have hsum_pos : 0 < ∑ i : Fin r, τ i :=
      Finset.sum_pos (fun i _ => hτ i) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩)
    positivity
  have hjensen := hconv.map_sum_le (t := Finset.univ) (w := fun _ : Fin r => (1 : ℝ) / (r : ℝ))
    (p := τ) (fun _ _ => by positivity) (by simp [hr_pos.ne']) (fun i _ => hτ i)
  have havg_le : (∑ i : Fin r, (1 / (r : ℝ)) • τ i) ≤ Λ / (r : ℝ) := by
    simp only [smul_eq_mul, ← Finset.mul_sum]
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hsum hr_pos.le
  have hanti : f (Λ / (r : ℝ)) ≤ f (∑ i : Fin r, (1 / (r : ℝ)) • τ i) := by
    simp only [f]
    have hpow : (Λ / (r : ℝ)) ^ (-(1 / 2 : ℝ)) ≤
        (∑ i : Fin r, (1 / (r : ℝ)) • τ i) ^ (-(1 / 2 : ℝ)) := by
      rw [rpow_neg (by positivity), rpow_neg havg_pos.le]
      exact inv_anti₀ (rpow_pos_of_pos havg_pos _) (rpow_le_rpow havg_pos.le havg_le (by norm_num))
    exact log_le_log (by positivity) (by nlinarith)
  have hlog_ineq : (r : ℝ) * f (Λ / (r : ℝ)) ≤ ∑ i : Fin r, f (τ i) := by
    have hstep := hanti.trans hjensen
    simp only [smul_eq_mul, ← Finset.mul_sum] at hstep
    have hmul := mul_le_mul_of_nonneg_left hstep hr_pos.le
    have hcancel : (r : ℝ) * ((1 / (r : ℝ)) * ∑ i : Fin r, f (τ i)) = ∑ i : Fin r, f (τ i) := by
      field_simp
    linarith
  have hbase_eq : (Λ / (r : ℝ)) ^ (-(1 / 2 : ℝ)) = √((r : ℝ) / Λ) := by
    rw [rpow_neg (by positivity), ← sqrt_eq_rpow, sqrt_div hΛ.le, sqrt_div hr_pos.le, inv_div]
  have hlhs_exp : exp ((r : ℝ) * f (Λ / (r : ℝ))) = (1 + a * √((r : ℝ) / Λ)) ^ r := by
    simp only [f, hbase_eq]
    rw [mul_comm, ← rpow_def_of_pos (by positivity), rpow_natCast]
  have hrhs_exp : exp (∑ i : Fin r, f (τ i)) = ∏ i : Fin r, (1 + a * (τ i) ^ (-(1 / 2 : ℝ))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [f]
    have hnn : 0 ≤ a * (τ i) ^ (-(1 / 2 : ℝ)) := mul_nonneg ha.le (rpow_nonneg (hτ i).le _)
    exact exp_log (by linarith)
  rw [← hlhs_exp, ← hrhs_exp]
  exact exp_le_exp.mpr hlog_ineq

/-! ### Part 2: Necessity Direction of Theorem A -/

/-- **Theorem A (Dirichlet Necessity)**:
If Dirichlet Polya `N_n(Λ) ≤ W(M^n; Λ)` holds at even ONE tensor power `n ≥ 1` with a
spectral gap `lam₁ > 0` (`N_n = 0` on `(0, lam₁)`), then the single-factor heat trace
satisfies the STRICT global inequality `Θ(t) < cl(t)` for EVERY `t > 0`. -/
theorem curved_tensor_power_necessity_dirichlet {d : ℕ} {V lam₁ : ℝ} {n : ℕ}
    (_hd : 1 ≤ d) (hV : 0 < V) (_hn : 1 ≤ n) (hlam₁ : 0 < lam₁)
    {Θ N_n : ℝ → ℝ}
    (_hΘ_nn : ∀ t, 0 < t → 0 ≤ Θ t)
    (hN_int : ∀ t, 0 < t → IntegrableOn (fun Λ : ℝ => exp (-t * Λ) * N_n Λ) (Set.Ioi 0))
    (hLap : ∀ t, 0 < t → (Θ t) ^ n = t * ∫ Λ in Set.Ioi (0 : ℝ), exp (-t * Λ) * N_n Λ)
    (hPolya : ∀ Λ, 0 ≤ Λ → N_n Λ ≤ weyl (d : ℝ) V n Λ)
    (hGap : ∀ Λ, 0 < Λ → Λ < lam₁ → N_n Λ = 0) :
    ∀ t, 0 < t → Θ t < clHeat (d : ℝ) V t := by
  intro t ht
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hW_int : IntegrableOn (fun Λ : ℝ => exp (-t * Λ) * weyl (d : ℝ) V n Λ) (Set.Ioi 0) :=
    integrableOn_exp_mul_weyl hd_nn n ht
  have hdiff_int : IntegrableOn
      (fun Λ : ℝ => exp (-t * Λ) * (weyl (d : ℝ) V n Λ - N_n Λ)) (Set.Ioi 0) := by
    have h := hW_int.sub (hN_int t ht)
    refine MeasureTheory.IntegrableOn.congr_fun h (fun Λ _ => ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply]; ring
  set a : ℝ := lam₁ / 2
  have ha_pos : 0 < a := by positivity
  have ha_lt : a < lam₁ := by simp only [a]; linarith
  set c : ℝ := exp (-t * lam₁) * weyl (d : ℝ) V n a
  have hc_pos : 0 < c := mul_pos (exp_pos _) (weyl_pos hd_nn hV n ha_pos)
  have hsub : Set.Ioo a lam₁ ⊆ Set.Ioi (0 : ℝ) := fun Λ hΛ => lt_trans ha_pos hΛ.1
  have hmono_set : ∫ Λ in Set.Ioo a lam₁, exp (-t * Λ) * (weyl (d : ℝ) V n Λ - N_n Λ) ≤
      ∫ Λ in Set.Ioi (0 : ℝ), exp (-t * Λ) * (weyl (d : ℝ) V n Λ - N_n Λ) := by
    refine setIntegral_mono_set hdiff_int ?_ (Filter.Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with Λ hΛ
    exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (hPolya Λ (le_of_lt hΛ)))
  have hsub_ge : c * (lam₁ - a) ≤
      ∫ Λ in Set.Ioo a lam₁, exp (-t * Λ) * (weyl (d : ℝ) V n Λ - N_n Λ) := by
    have hconst : ∫ _Λ in Set.Ioo a lam₁, c = c * (lam₁ - a) := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le ha_lt.le, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (hdiff_int.mono_set hsub) measurableSet_Ioo fun Λ hΛ => ?_
    have hN0 : N_n Λ = 0 := hGap Λ (lt_trans ha_pos hΛ.1) hΛ.2
    rw [hN0, sub_zero]
    have hexp : exp (-t * lam₁) ≤ exp (-t * Λ) := exp_le_exp.mpr (by nlinarith [hΛ.2])
    have hw : weyl (d : ℝ) V n a ≤ weyl (d : ℝ) V n Λ :=
      weyl_mono hd_nn hV.le n ha_pos.le hΛ.1.le
    exact mul_le_mul hexp hw (weyl_nonneg hd_nn hV.le n ha_pos.le) (exp_pos _).le
  have hdiff_pos : 0 < t * ∫ Λ in Set.Ioi (0 : ℝ), exp (-t * Λ) * (weyl (d : ℝ) V n Λ - N_n Λ) :=
    mul_pos ht (lt_of_lt_of_le (mul_pos hc_pos (by linarith)) (hsub_ge.trans hmono_set))
  have hgap_eq : (clHeat (d : ℝ) V t) ^ n - (Θ t) ^ n =
      t * ∫ Λ in Set.Ioi (0 : ℝ), exp (-t * Λ) * (weyl (d : ℝ) V n Λ - N_n Λ) := by
    rw [← laplace_weyl hd_nn n ht, hLap t ht, ← mul_sub, ← integral_sub hW_int (hN_int t ht)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun Λ _ => ?_
    ring
  have hpow_lt : (Θ t) ^ n < (clHeat (d : ℝ) V t) ^ n := by linarith
  by_contra hge
  push Not at hge
  have hpow_ge : (clHeat (d : ℝ) V t) ^ n ≤ (Θ t) ^ n :=
    pow_le_pow_left₀ (clHeat_pos hV ht).le hge n
  linarith

/-- **Corollary (Heat-trace violation kills ALL powers, Dirichlet)**:
Even equality `cl(t₀) ≤ Θ(t₀)` at ONE time `t₀ > 0` rules out Dirichlet Polya at EVERY
tensor power `n ≥ 1`. -/
theorem heat_trace_violation_kills_all_powers_dirichlet {d : ℕ} {V : ℝ}
    (hd : 1 ≤ d) (hV : 0 < V) {Θ : ℝ → ℝ}
    (hΘ_nn : ∀ t, 0 < t → 0 ≤ Θ t)
    (hViol : ∃ t₀, 0 < t₀ ∧ clHeat (d : ℝ) V t₀ ≤ Θ t₀) :
    ∀ (n : ℕ) (N_n : ℝ → ℝ) (lam₁ : ℝ), 1 ≤ n → 0 < lam₁ →
      (∀ t, 0 < t → IntegrableOn (fun Λ : ℝ => exp (-t * Λ) * N_n Λ) (Set.Ioi 0)) →
      (∀ t, 0 < t → (Θ t) ^ n = t * ∫ Λ in Set.Ioi (0 : ℝ), exp (-t * Λ) * N_n Λ) →
      (∀ Λ, 0 < Λ → Λ < lam₁ → N_n Λ = 0) →
      ¬ (∀ Λ, 0 ≤ Λ → N_n Λ ≤ weyl (d : ℝ) V n Λ) := by
  intro n N_n lam₁ hn hlam₁ hN_int hLap hGap hPolya
  obtain ⟨t₀, ht₀, hle⟩ := hViol
  have hlt :=
    curved_tensor_power_necessity_dirichlet hd hV hn hlam₁ hΘ_nn hN_int hLap hPolya hGap t₀ ht₀
  linarith

/-- **Theorem A (Neumann Necessity)**:
If Neumann Polya `W(M^n; Λ) ≤ N_n(Λ)` holds at even ONE tensor power `n ≥ 1` with the
Neumann zero mode (`1 ≤ N_n(Λ)` for `Λ > 0`), then the single-factor heat trace satisfies
the STRICT global inequality `cl(t) < Θ(t)` for EVERY `t > 0`. -/
theorem curved_tensor_power_necessity_neumann {d : ℕ} {V : ℝ} {n : ℕ}
    (hd : 1 ≤ d) (hV : 0 < V) (hn : 1 ≤ n)
    {Θ N_n : ℝ → ℝ}
    (hΘ_nn : ∀ t, 0 < t → 0 ≤ Θ t)
    (hN_int : ∀ t, 0 < t → IntegrableOn (fun Λ : ℝ => exp (-t * Λ) * N_n Λ) (Set.Ioi 0))
    (hLap : ∀ t, 0 < t → (Θ t) ^ n = t * ∫ Λ in Set.Ioi (0 : ℝ), exp (-t * Λ) * N_n Λ)
    (hPolya : ∀ Λ, 0 ≤ Λ → weyl (d : ℝ) V n Λ ≤ N_n Λ)
    (hZero : ∀ Λ, 0 < Λ → 1 ≤ N_n Λ) :
    ∀ t, 0 < t → clHeat (d : ℝ) V t < Θ t := by
  intro t ht
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hW_int : IntegrableOn (fun Λ : ℝ => exp (-t * Λ) * weyl (d : ℝ) V n Λ) (Set.Ioi 0) :=
    integrableOn_exp_mul_weyl hd_nn n ht
  have hdiff_int : IntegrableOn
      (fun Λ : ℝ => exp (-t * Λ) * (N_n Λ - weyl (d : ℝ) V n Λ)) (Set.Ioi 0) := by
    have h := (hN_int t ht).sub hW_int
    refine MeasureTheory.IntegrableOn.congr_fun h (fun Λ _ => ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply]; ring
  have hnd_pos : (0 : ℝ) < (n : ℝ) * (d : ℝ) / 2 := by
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    positivity
  set Cw : ℝ := L 0 ((n : ℝ) * (d : ℝ)) * V ^ n
  have hCw_pos : 0 < Cw := mul_pos (L_pos le_rfl (by positivity)) (pow_pos hV n)
  set δ : ℝ := (1 / (2 * Cw)) ^ (2 / ((n : ℝ) * (d : ℝ)))
  have hδ_pos : 0 < δ := by positivity
  have hwδ : weyl (d : ℝ) V n δ = 1 / 2 := by
    unfold weyl
    have hpow : δ ^ ((n : ℝ) * (d : ℝ) / 2) = 1 / (2 * Cw) := by
      simp only [δ]
      rw [← rpow_mul (by positivity)]
      have hmul : 2 / ((n : ℝ) * (d : ℝ)) * ((n : ℝ) * (d : ℝ) / 2) = 1 := by
        have hne : (n : ℝ) * (d : ℝ) ≠ 0 := by linarith
        field_simp
      rw [hmul, rpow_one]
    rw [show L 0 ((n : ℝ) * (d : ℝ)) * V ^ n = Cw by rfl, hpow]
    field_simp
  have hsub : Set.Ioo (0 : ℝ) δ ⊆ Set.Ioi (0 : ℝ) := fun Λ hΛ => hΛ.1
  have hmono_set : ∫ Λ in Set.Ioo (0 : ℝ) δ, exp (-t * Λ) * (N_n Λ - weyl (d : ℝ) V n Λ) ≤
      ∫ Λ in Set.Ioi (0 : ℝ), exp (-t * Λ) * (N_n Λ - weyl (d : ℝ) V n Λ) := by
    refine setIntegral_mono_set hdiff_int ?_ (Filter.Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with Λ hΛ
    exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (hPolya Λ (le_of_lt hΛ)))
  set c : ℝ := exp (-t * δ) * (1 / 2)
  have hc_pos : 0 < c := by positivity
  have hsub_ge : c * δ ≤
      ∫ Λ in Set.Ioo (0 : ℝ) δ, exp (-t * Λ) * (N_n Λ - weyl (d : ℝ) V n Λ) := by
    have hconst : ∫ _Λ in Set.Ioo (0 : ℝ) δ, c = c * δ := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le hδ_pos.le, sub_zero, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (hdiff_int.mono_set hsub) measurableSet_Ioo fun Λ hΛ => ?_
    have hexp : exp (-t * δ) ≤ exp (-t * Λ) := exp_le_exp.mpr (by nlinarith [hΛ.2])
    have hw : weyl (d : ℝ) V n Λ ≤ 1 / 2 := by
      rw [← hwδ]; exact weyl_mono hd_nn hV.le n hΛ.1.le hΛ.2.le
    have hgap : (1 / 2 : ℝ) ≤ N_n Λ - weyl (d : ℝ) V n Λ := by linarith [hZero Λ hΛ.1]
    exact mul_le_mul hexp hgap (by norm_num) (exp_pos _).le
  have hdiff_pos : 0 < t * ∫ Λ in Set.Ioi (0 : ℝ), exp (-t * Λ) * (N_n Λ - weyl (d : ℝ) V n Λ) :=
    mul_pos ht (lt_of_lt_of_le (mul_pos hc_pos hδ_pos) (hsub_ge.trans hmono_set))
  have hgap_eq : (Θ t) ^ n - (clHeat (d : ℝ) V t) ^ n =
      t * ∫ Λ in Set.Ioi (0 : ℝ), exp (-t * Λ) * (N_n Λ - weyl (d : ℝ) V n Λ) := by
    rw [← laplace_weyl hd_nn n ht, hLap t ht, ← mul_sub, ← integral_sub (hN_int t ht) hW_int]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun Λ _ => ?_
    ring
  have hpow_lt : (clHeat (d : ℝ) V t) ^ n < (Θ t) ^ n := by linarith
  by_contra hle
  push Not at hle
  have hpow_le : (Θ t) ^ n ≤ (clHeat (d : ℝ) V t) ^ n :=
    pow_le_pow_left₀ (hΘ_nn t ht) hle n
  linarith

/-- **Corollary (Heat-trace violation kills ALL powers, Neumann)**:
Even equality `Θ(t₀) ≤ cl(t₀)` at ONE time `t₀ > 0` rules out Neumann Polya at EVERY
tensor power `n ≥ 1`. -/
theorem heat_trace_violation_kills_all_powers_neumann {d : ℕ} {V : ℝ}
    (hd : 1 ≤ d) (hV : 0 < V) {Θ : ℝ → ℝ}
    (hΘ_nn : ∀ t, 0 < t → 0 ≤ Θ t)
    (hViol : ∃ t₀, 0 < t₀ ∧ Θ t₀ ≤ clHeat (d : ℝ) V t₀) :
    ∀ (n : ℕ) (N_n : ℝ → ℝ), 1 ≤ n →
      (∀ t, 0 < t → IntegrableOn (fun Λ : ℝ => exp (-t * Λ) * N_n Λ) (Set.Ioi 0)) →
      (∀ t, 0 < t → (Θ t) ^ n = t * ∫ Λ in Set.Ioi (0 : ℝ), exp (-t * Λ) * N_n Λ) →
      (∀ Λ, 0 < Λ → 1 ≤ N_n Λ) →
      ¬ (∀ Λ, 0 ≤ Λ → weyl (d : ℝ) V n Λ ≤ N_n Λ) := by
  intro n N_n hn hN_int hLap hZero hPolya
  obtain ⟨t₀, ht₀, hle⟩ := hViol
  have hlt :=
    curved_tensor_power_necessity_neumann hd hV hn hΘ_nn hN_int hLap hPolya hZero t₀ ht₀
  linarith

/-! ### Part 3: Analytic Engine for Theorem A Sufficiency -/

/-- Elementary inequality: `m^(3/2) - (m - j)^(3/2) ≤ (3 / 2) * j * √m` for `0 ≤ j ≤ m`. -/
theorem rpow_three_halves_sub_le {m j : ℕ} (hjm : j ≤ m) :
    (m : ℝ) ^ (3 / 2 : ℝ) - ((m - j : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤
      (3 / 2 : ℝ) * (j : ℝ) * √(m : ℝ) := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos_nat
  · have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjm
    subst hj0; simp
  set a : ℝ := √(m : ℝ)
  set b : ℝ := √((m - j : ℕ) : ℝ)
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmj_nn : (0 : ℝ) ≤ ((m - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hba : b ≤ a := sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m j)
  have hb_nn : 0 ≤ b := sqrt_nonneg _
  have ha3 : (m : ℝ) ^ (3 / 2 : ℝ) = a ^ 3 := by
    rw [show a = (m : ℝ) ^ (1 / 2 : ℝ) from sqrt_eq_rpow _, ← rpow_natCast, ← rpow_mul hm_nn]
    norm_num
  have hb3 : ((m - j : ℕ) : ℝ) ^ (3 / 2 : ℝ) = b ^ 3 := by
    rw [show b = ((m - j : ℕ) : ℝ) ^ (1 / 2 : ℝ) from sqrt_eq_rpow _, ← rpow_natCast,
      ← rpow_mul hmj_nn]
    norm_num
  have hdiff_sq : a ^ 2 - b ^ 2 = (j : ℝ) := by
    rw [sq_sqrt hm_nn, sq_sqrt hmj_nn, Nat.cast_sub hjm]; ring
  rw [ha3, hb3]
  have hfact : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  have hab_le : a ^ 2 + a * b + b ^ 2 ≤ (3 / 2 : ℝ) * a * (a + b) := by
    nlinarith [sq_nonneg (a - b)]
  have hab_nn : 0 ≤ a - b := by linarith
  calc a ^ 3 - b ^ 3
      = (a - b) * (a ^ 2 + a * b + b ^ 2) := hfact
    _ ≤ (a - b) * ((3 / 2 : ℝ) * a * (a + b)) := mul_le_mul_of_nonneg_left hab_le hab_nn
    _ = (3 / 2 : ℝ) * (a ^ 2 - b ^ 2) * a := by ring
    _ = (3 / 2 : ℝ) * (j : ℝ) * a := by rw [hdiff_sq]

/-- Explicit constant in the binomial damped Riesz sum. -/
noncomputable def C_bin (d : ℕ) (V a M' g : ℝ) : ℝ :=
  (M' / V) * (2 * π * ((d : ℝ) + 2 * g + 2)) ^ ((d : ℝ) / 2) * exp (3 * a / 2)

theorem C_bin_nonneg {d : ℕ} {V a M' g : ℝ} (hV : 0 < V) (hM' : 0 ≤ M') (hg : 0 ≤ g) :
    0 ≤ C_bin d V a M' g := by
  unfold C_bin; positivity

/-- **Exact `m`-fold binomial damped Riesz sum bound**:
For `d ≥ 2`, `V > 0`, `a > 0`, `M' ≥ 0`, `g ≥ 1`, `m ≥ 1`, `Λ > 0` with `y := √(m / Λ) ≤ 1`:
`∑_{j=0}^m choose(m, j) M'^j exp(-a (m - j)^(3/2) / √Λ) R_g^{cl}(M^{m - j}; Λ)`
`≤ exp(-a m y + C_bin * m * y^2) * R_g^{cl}(M^m; Λ)`. -/
theorem binomial_damped_riesz_bound {d m : ℕ} {V a M' g Λ : ℝ}
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hV : 0 < V) (ha : 0 < a) (hM' : 0 ≤ M')
    (hg : 1 ≤ g) (hΛ : 0 < Λ) (hy1 : √((m : ℝ) / Λ) ≤ 1) :
    ∑ j ∈ Finset.range (m + 1),
      (Nat.choose m j : ℝ) * M' ^ j *
        exp (-a * ((m - j : ℕ) : ℝ) ^ (3 / 2 : ℝ) / √Λ) *
        rieszCl (d : ℝ) V (m - j) g Λ ≤
      exp (-a * (m : ℝ) * √((m : ℝ) / Λ) + C_bin d V a M' g * (m : ℝ) * ((m : ℝ) / Λ)) *
        rieszCl (d : ℝ) V m g Λ := by
  set y : ℝ := √((m : ℝ) / Λ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hy_pos : 0 < y := sqrt_pos.mpr (div_pos hm_pos hΛ)
  have hy_sq : y ^ 2 = (m : ℝ) / Λ := sq_sqrt (div_nonneg hm_pos.le hΛ.le)
  have hml_le1 : (m : ℝ) / Λ ≤ 1 := by
    rw [← hy_sq]; nlinarith
  have hR_pos : 0 < rieszCl (d : ℝ) V m g Λ := by
    unfold rieszCl
    have hLg : 0 < L g ((m : ℝ) * (d : ℝ)) := L_pos (by linarith) (by positivity)
    positivity
  have hmain_exp : -a * (m : ℝ) * y = -a * (m : ℝ) ^ (3 / 2 : ℝ) / √Λ := by
    simp only [y]
    rw [sqrt_div hm_pos.le]
    have hm32 : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * √(m : ℝ) := by
      rw [sqrt_eq_rpow]
      conv_rhs => lhs; rw [← rpow_one (m : ℝ)]
      rw [← rpow_add hm_pos]; norm_num
    rw [hm32]; ring
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (Nat.choose m j : ℝ) * M' ^ j *
        exp (-a * ((m - j : ℕ) : ℝ) ^ (3 / 2 : ℝ) / √Λ) *
        rieszCl (d : ℝ) V (m - j) g Λ ≤
      (Nat.choose m j : ℝ) * (C_bin d V a M' g * ((m : ℝ) / Λ)) ^ j *
        (exp (-a * (m : ℝ) * y) * rieszCl (d : ℝ) V m g Λ) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp_ratio : exp (-a * ((m - j : ℕ) : ℝ) ^ (3 / 2 : ℝ) / √Λ) ≤
        exp (3 * a / 2) ^ j * exp (-a * (m : ℝ) * y) := by
      rw [hmain_exp, ← Real.exp_nat_mul, ← exp_add]
      apply exp_le_exp.mpr
      have hdiff := rpow_three_halves_sub_le hjm
      have hmul : a * ((m : ℝ) ^ (3 / 2 : ℝ) - ((m - j : ℕ) : ℝ) ^ (3 / 2 : ℝ)) / √Λ ≤
          (j : ℝ) * (3 * a / 2) * y := by
        have h1 := mul_le_mul_of_nonneg_left hdiff ha.le
        have h2 := div_le_div_of_nonneg_right h1 (sqrt_pos.mpr hΛ).le
        have hy_eq : √(m : ℝ) / √Λ = y := by simp only [y, sqrt_div hm_pos.le]
        calc a * ((m : ℝ) ^ (3 / 2 : ℝ) - ((m - j : ℕ) : ℝ) ^ (3 / 2 : ℝ)) / √Λ
            ≤ a * ((3 / 2 : ℝ) * (j : ℝ) * √(m : ℝ)) / √Λ := h2
          _ = (j : ℝ) * (3 * a / 2) * (√(m : ℝ) / √Λ) := by ring
          _ = (j : ℝ) * (3 * a / 2) * y := by rw [hy_eq]
      have h3 : (j : ℝ) * (3 * a / 2) * y ≤ (j : ℝ) * (3 * a / 2) := by
        have hnn : 0 ≤ (j : ℝ) * (3 * a / 2) := by positivity
        nlinarith
      have hsub_rew : a * ((m : ℝ) ^ (3 / 2 : ℝ) - ((m - j : ℕ) : ℝ) ^ (3 / 2 : ℝ)) / √Λ =
          -a * ((m - j : ℕ) : ℝ) ^ (3 / 2 : ℝ) / √Λ - (-a * (m : ℝ) ^ (3 / 2 : ℝ) / √Λ) := by
        ring
      linarith
    have hriesz_ratio : rieszCl (d : ℝ) V (m - j) g Λ ≤
        ((1 / V) * (2 * π * ((d : ℝ) + 2 * g + 2)) ^ ((d : ℝ) / 2) * ((m : ℝ) / Λ)) ^ j *
          rieszCl (d : ℝ) V m g Λ := by
      unfold rieszCl
      have hD_nn : (0 : ℝ) ≤ (m : ℝ) * (d : ℝ) := by positivity
      have hk_nn : (0 : ℝ) ≤ (j : ℝ) * (d : ℝ) := by positivity
      have hkD : (j : ℝ) * (d : ℝ) ≤ (m : ℝ) * (d : ℝ) := by
        have : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
        gcongr
      have hsub_eq : ((m - j : ℕ) : ℝ) * (d : ℝ) = (m : ℝ) * (d : ℝ) - (j : ℝ) * (d : ℝ) := by
        rw [Nat.cast_sub hjm]; ring
      have hL_bound := L_div_L_le (γ := g) (D := (m : ℝ) * (d : ℝ)) (k := (j : ℝ) * (d : ℝ))
        (by linarith) hD_nn hk_nn hkD
      have hLg_pos : 0 < L g ((m : ℝ) * (d : ℝ)) := L_pos (by linarith) hD_nn
      have hL_le : L g (((m - j : ℕ) : ℝ) * (d : ℝ)) ≤
          (2 * π * ((m : ℝ) * (d : ℝ) + 2 * g + 2)) ^ ((j : ℝ) * (d : ℝ) / 2) *
            L g ((m : ℝ) * (d : ℝ)) := by
        rw [hsub_eq]; exact (div_le_iff₀ hLg_pos).mp hL_bound
      have hlin : (m : ℝ) * (d : ℝ) + 2 * g + 2 ≤ (m : ℝ) * ((d : ℝ) + 2 * g + 2) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      have hL_le2 : L g (((m - j : ℕ) : ℝ) * (d : ℝ)) ≤
          (2 * π * ((d : ℝ) + 2 * g + 2) * (m : ℝ)) ^ ((j : ℝ) * (d : ℝ) / 2) *
            L g ((m : ℝ) * (d : ℝ)) := by
        refine hL_le.trans (mul_le_mul_of_nonneg_right ?_ hLg_pos.le)
        refine rpow_le_rpow (by positivity) ?_ (by positivity)
        have hpi : 0 < 2 * π := by positivity
        nlinarith
      have hVpow : V ^ (m - j) = V ^ m / V ^ j := by
        rw [eq_div_iff (pow_pos hV j).ne', ← pow_add, Nat.sub_add_cancel hjm]
      have hΛpow : Λ ^ (g + ((m - j : ℕ) : ℝ) * (d : ℝ) / 2) =
          Λ ^ (g + (m : ℝ) * (d : ℝ) / 2) / Λ ^ ((j : ℝ) * (d : ℝ) / 2) := by
        rw [eq_div_iff (rpow_pos_of_pos hΛ _).ne', ← rpow_add hΛ]
        congr 1; rw [Nat.cast_sub hjm]; ring
      have hml_pow : ((m : ℝ) / Λ) ^ ((d : ℝ) / 2) ≤ (m : ℝ) / Λ := by
        have h1 : ((m : ℝ) / Λ) ^ ((d : ℝ) / 2) ≤ ((m : ℝ) / Λ) ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_ge (div_pos hm_pos hΛ) hml_le1 (by linarith)
        rwa [rpow_one] at h1
      have hfactor_eq :
          (2 * π * ((d : ℝ) + 2 * g + 2) * (m : ℝ)) ^ ((j : ℝ) * (d : ℝ) / 2) /
            (V ^ j * Λ ^ ((j : ℝ) * (d : ℝ) / 2)) =
          ((1 / V) * (2 * π * ((d : ℝ) + 2 * g + 2)) ^ ((d : ℝ) / 2) *
            ((m : ℝ) / Λ) ^ ((d : ℝ) / 2)) ^ j := by
        have h1 : ((2 * π * ((d : ℝ) + 2 * g + 2)) ^ ((d : ℝ) / 2)) ^ j =
            (2 * π * ((d : ℝ) + 2 * g + 2)) ^ ((j : ℝ) * (d : ℝ) / 2) := by
          rw [← rpow_natCast, ← rpow_mul (by positivity)]; congr 1; ring
        have h2 : (((m : ℝ) / Λ) ^ ((d : ℝ) / 2)) ^ j =
            ((m : ℝ) / Λ) ^ ((j : ℝ) * (d : ℝ) / 2) := by
          rw [← rpow_natCast, ← rpow_mul (by positivity)]; congr 1; ring
        rw [mul_pow, mul_pow, one_div, inv_pow, h1, h2,
          div_rpow hm_pos.le hΛ.le,
          mul_rpow (by positivity : 0 ≤ 2 * π * ((d : ℝ) + 2 * g + 2)) hm_pos.le]
        ring
      have hfactor_le :
          ((1 / V) * (2 * π * ((d : ℝ) + 2 * g + 2)) ^ ((d : ℝ) / 2) *
            ((m : ℝ) / Λ) ^ ((d : ℝ) / 2)) ^ j ≤
          ((1 / V) * (2 * π * ((d : ℝ) + 2 * g + 2)) ^ ((d : ℝ) / 2) * ((m : ℝ) / Λ)) ^ j := by
        exact pow_le_pow_left₀ (by positivity) (by gcongr) j
      rw [hVpow, hΛpow]
      have hcalc : L g (((m - j : ℕ) : ℝ) * (d : ℝ)) * (V ^ m / V ^ j) *
            (Λ ^ (g + (m : ℝ) * (d : ℝ) / 2) / Λ ^ ((j : ℝ) * (d : ℝ) / 2)) ≤
          ((2 * π * ((d : ℝ) + 2 * g + 2) * (m : ℝ)) ^ ((j : ℝ) * (d : ℝ) / 2) /
            (V ^ j * Λ ^ ((j : ℝ) * (d : ℝ) / 2))) *
            (L g ((m : ℝ) * (d : ℝ)) * V ^ m * Λ ^ (g + (m : ℝ) * (d : ℝ) / 2)) := by
        have hstep := mul_le_mul_of_nonneg_right hL_le2
          (by positivity : 0 ≤ (V ^ m / V ^ j) *
            (Λ ^ (g + (m : ℝ) * (d : ℝ) / 2) / Λ ^ ((j : ℝ) * (d : ℝ) / 2)))
        have heq : (2 * π * ((d : ℝ) + 2 * g + 2) * (m : ℝ)) ^ ((j : ℝ) * (d : ℝ) / 2) *
              L g ((m : ℝ) * (d : ℝ)) *
              ((V ^ m / V ^ j) *
                (Λ ^ (g + (m : ℝ) * (d : ℝ) / 2) / Λ ^ ((j : ℝ) * (d : ℝ) / 2))) =
            ((2 * π * ((d : ℝ) + 2 * g + 2) * (m : ℝ)) ^ ((j : ℝ) * (d : ℝ) / 2) /
              (V ^ j * Λ ^ ((j : ℝ) * (d : ℝ) / 2))) *
              (L g ((m : ℝ) * (d : ℝ)) * V ^ m * Λ ^ (g + (m : ℝ) * (d : ℝ) / 2)) := by
          field_simp
        linarith
      rw [hfactor_eq] at hcalc
      have hRm_nn : 0 ≤ L g ((m : ℝ) * (d : ℝ)) * V ^ m * Λ ^ (g + (m : ℝ) * (d : ℝ) / 2) :=
        hR_pos.le
      exact hcalc.trans (mul_le_mul_of_nonneg_right hfactor_le hRm_nn)
    have hcomb_pow : M' ^ j * exp (3 * a / 2) ^ j *
        ((1 / V) * (2 * π * ((d : ℝ) + 2 * g + 2)) ^ ((d : ℝ) / 2) * ((m : ℝ) / Λ)) ^ j =
        (C_bin d V a M' g * ((m : ℝ) / Λ)) ^ j := by
      rw [← mul_pow, ← mul_pow]
      congr 1; unfold C_bin; ring
    have hprod := mul_le_mul hexp_ratio hriesz_ratio (by
      unfold rieszCl
      have : 0 < L g (((m - j : ℕ) : ℝ) * (d : ℝ)) := L_pos (by linarith) (by positivity)
      positivity) (by positivity)
    calc (Nat.choose m j : ℝ) * M' ^ j *
            exp (-a * ((m - j : ℕ) : ℝ) ^ (3 / 2 : ℝ) / √Λ) *
            rieszCl (d : ℝ) V (m - j) g Λ
        = ((Nat.choose m j : ℝ) * M' ^ j) *
            (exp (-a * ((m - j : ℕ) : ℝ) ^ (3 / 2 : ℝ) / √Λ) *
              rieszCl (d : ℝ) V (m - j) g Λ) := by ring
      _ ≤ ((Nat.choose m j : ℝ) * M' ^ j) *
            ((exp (3 * a / 2) ^ j * exp (-a * (m : ℝ) * y)) *
              (((1 / V) * (2 * π * ((d : ℝ) + 2 * g + 2)) ^ ((d : ℝ) / 2) *
                ((m : ℝ) / Λ)) ^ j * rieszCl (d : ℝ) V m g Λ)) := by
            exact mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (Nat.choose m j : ℝ) *
            (M' ^ j * exp (3 * a / 2) ^ j *
              ((1 / V) * (2 * π * ((d : ℝ) + 2 * g + 2)) ^ ((d : ℝ) / 2) *
                ((m : ℝ) / Λ)) ^ j) *
            (exp (-a * (m : ℝ) * y) * rieszCl (d : ℝ) V m g Λ) := by ring
      _ = (Nat.choose m j : ℝ) * (C_bin d V a M' g * ((m : ℝ) / Λ)) ^ j *
            (exp (-a * (m : ℝ) * y) * rieszCl (d : ℝ) V m g Λ) := by rw [hcomb_pow]
  have hsum_le := Finset.sum_le_sum hterm
  have hbinom : ∑ j ∈ Finset.range (m + 1),
      (Nat.choose m j : ℝ) * (C_bin d V a M' g * ((m : ℝ) / Λ)) ^ j =
      (1 + C_bin d V a M' g * ((m : ℝ) / Λ)) ^ m := by
    rw [add_comm (1 : ℝ), add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  have hexp_bound : (1 + C_bin d V a M' g * ((m : ℝ) / Λ)) ^ m ≤
      exp (C_bin d V a M' g * (m : ℝ) * ((m : ℝ) / Λ)) := by
    have h1 : 1 + C_bin d V a M' g * ((m : ℝ) / Λ) ≤ exp (C_bin d V a M' g * ((m : ℝ) / Λ)) := by
      linarith [Real.add_one_le_exp (C_bin d V a M' g * ((m : ℝ) / Λ))]
    have hpow := pow_le_pow_left₀ (by
      have := C_bin_nonneg (d := d) (a := a) hV hM' (by linarith : 0 ≤ g)
      positivity) h1 m
    rw [← Real.exp_nat_mul] at hpow
    convert hpow using 2; ring
  calc ∑ j ∈ Finset.range (m + 1),
          (Nat.choose m j : ℝ) * M' ^ j *
            exp (-a * ((m - j : ℕ) : ℝ) ^ (3 / 2 : ℝ) / √Λ) *
            rieszCl (d : ℝ) V (m - j) g Λ
      ≤ ∑ j ∈ Finset.range (m + 1),
          (Nat.choose m j : ℝ) * (C_bin d V a M' g * ((m : ℝ) / Λ)) ^ j *
            (exp (-a * (m : ℝ) * y) * rieszCl (d : ℝ) V m g Λ) := hsum_le
    _ = (∑ j ∈ Finset.range (m + 1),
          (Nat.choose m j : ℝ) * (C_bin d V a M' g * ((m : ℝ) / Λ)) ^ j) *
          (exp (-a * (m : ℝ) * y) * rieszCl (d : ℝ) V m g Λ) := by rw [Finset.sum_mul]
    _ = (1 + C_bin d V a M' g * ((m : ℝ) / Λ)) ^ m *
          (exp (-a * (m : ℝ) * y) * rieszCl (d : ℝ) V m g Λ) := by rw [hbinom]
    _ ≤ exp (C_bin d V a M' g * (m : ℝ) * ((m : ℝ) / Λ)) *
          (exp (-a * (m : ℝ) * y) * rieszCl (d : ℝ) V m g Λ) := by
          exact mul_le_mul_of_nonneg_right hexp_bound (by positivity)
    _ = exp (-a * (m : ℝ) * y + C_bin d V a M' g * (m : ℝ) * ((m : ℝ) / Λ)) *
          rieszCl (d : ℝ) V m g Λ := by
          rw [← mul_assoc, ← exp_add]; congr 2; ring

/-- Elementary exponential bound: `exp(-s) ≤ 1 - s / 2` for `0 ≤ s ≤ 1`. -/
theorem exp_neg_le_one_sub_half {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    exp (-s) ≤ 1 - s / 2 := by
  have htaylor : 1 + s + s ^ 2 / 2 ≤ exp s := by
    have h := Real.sum_le_exp_of_nonneg hs0 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hprod : 1 ≤ (1 - s / 2) * exp s := by
    have h1 : (1 - s / 2) * (1 + s + s ^ 2 / 2) ≤ (1 - s / 2) * exp s :=
      mul_le_mul_of_nonneg_left htaylor (by linarith)
    have h2 : 1 ≤ (1 - s / 2) * (1 + s + s ^ 2 / 2) := by
      have : (1 - s / 2) * (1 + s + s ^ 2 / 2) - 1 = s * (2 - s ^ 2) / 4 := by ring
      have : 0 ≤ s * (2 - s ^ 2) / 4 := by nlinarith
      linarith
    linarith
  calc exp (-s) = 1 * exp (-s) := (one_mul _).symm
    _ ≤ ((1 - s / 2) * exp s) * exp (-s) := mul_le_mul_of_nonneg_right hprod (exp_pos _).le
    _ = 1 - s / 2 := by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- Elementary exponential bound: `exp(-2 z) ≤ 1 - z` for `0 ≤ z ≤ 1 / 2`. -/
theorem exp_neg_two_mul_le_one_sub {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    exp (-2 * z) ≤ 1 - z := by
  have hpos : 0 < 1 - z := by linarith
  have hlog : -2 * z ≤ log (1 - z) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hpos
    have h2 : -2 * z ≤ 1 - (1 - z)⁻¹ := by
      rw [show (1 : ℝ) - (1 - z)⁻¹ = -z / (1 - z) by field_simp; ring]
      rw [le_div_iff₀ hpos]
      nlinarith
    linarith
  calc exp (-2 * z) ≤ exp (log (1 - z)) := exp_le_exp.mpr hlog
    _ = 1 - z := exp_log hpos

/-- Uniform Dirichlet heat-trace gap on `[t₁, ∞)`:
strict heat control `Θ(t) < cl(t)`, continuity on `(0, ∞)`, and `Θ(t) / cl(t) → 0`
as `t → ∞` yield a uniform ratio `q < 1` on `[t₁, ∞)`. -/
theorem exists_uniform_heat_ratio_lt_one {d : ℕ} {V t₁ : ℝ}
    (hV : 0 < V) (ht₁ : 0 < t₁) {Θ : ℝ → ℝ}
    (hΘ_nn : ∀ t, 0 < t → 0 ≤ Θ t)
    (hΘ_cont : ContinuousOn Θ (Set.Ioi 0))
    (hΘ_strict : ∀ t, 0 < t → Θ t < clHeat (d : ℝ) V t)
    (hΘ_decay : Filter.Tendsto (fun t => Θ t / clHeat (d : ℝ) V t) Filter.atTop (nhds 0)) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ t, t₁ ≤ t → Θ t ≤ q * clHeat (d : ℝ) V t := by
  have hev := (Metric.tendsto_atTop.mp hΘ_decay) (1 / 2) (by norm_num)
  obtain ⟨T₀, hT₀⟩ := hev
  set T : ℝ := max t₁ T₀
  have hle_T : t₁ ≤ T := le_max_left _ _
  have hsub : Set.Icc t₁ T ⊆ Set.Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le ht₁ ht.1
  have hcl_cont : ContinuousOn (fun t : ℝ => clHeat (d : ℝ) V t) (Set.Icc t₁ T) := by
    unfold clHeat
    refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun t ht => Or.inl ?_)
    · exact (continuous_const.mul continuous_id).continuousOn
    · have ht0 : 0 < t := hsub ht
      positivity
  have hratio_cont : ContinuousOn (fun t : ℝ => Θ t / clHeat (d : ℝ) V t) (Set.Icc t₁ T) :=
    (hΘ_cont.mono hsub).div hcl_cont fun t ht => (clHeat_pos hV (hsub ht)).ne'
  obtain ⟨t_star, ht_star_mem, ht_star_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hle_T) hratio_cont
  set q : ℝ := max (1 / 2) (Θ t_star / clHeat (d : ℝ) V t_star)
  have ht_star_pos : 0 < t_star := hsub ht_star_mem
  have hq_lt : q < 1 := by
    simp only [q, max_lt_iff]
    exact ⟨by norm_num, (div_lt_one (clHeat_pos hV ht_star_pos)).mpr (hΘ_strict t_star ht_star_pos)⟩
  refine ⟨q, le_trans (by norm_num) (le_max_left _ _), hq_lt, fun t ht => ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ht₁ ht
  have hcl_pos : 0 < clHeat (d : ℝ) V t := clHeat_pos hV ht_pos
  rw [← div_le_iff₀ hcl_pos]
  by_cases hle : t ≤ T
  · exact le_trans (ht_star_max ⟨ht, hle⟩) (le_max_right _ _)
  · push Not at hle
    have htT₀ : T₀ ≤ t := le_trans (le_max_right t₁ T₀) hle.le
    have hdist := hT₀ t htT₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hΘ_nn t ht_pos) hcl_pos.le)] at hdist
    exact le_trans hdist.le (le_max_left _ _)

/-- Uniform Neumann heat-trace gap on any compact `[t_min, t_max] ⊂ (0, ∞)`. -/
theorem exists_uniform_heat_ratio_gt_one {d : ℕ} {V t_min t_max : ℝ}
    (hV : 0 < V) (ht_min : 0 < t_min) (hle : t_min ≤ t_max) {Θ : ℝ → ℝ}
    (hΘ_cont : ContinuousOn Θ (Set.Ioi 0))
    (hΘ_strict : ∀ t, 0 < t → clHeat (d : ℝ) V t < Θ t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Icc t_min t_max, (1 + ε) * clHeat (d : ℝ) V t ≤ Θ t := by
  have hsub : Set.Icc t_min t_max ⊆ Set.Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le ht_min ht.1
  have hcl_cont : ContinuousOn (fun t : ℝ => clHeat (d : ℝ) V t) (Set.Icc t_min t_max) := by
    unfold clHeat
    refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun t ht => Or.inl ?_)
    · exact (continuous_const.mul continuous_id).continuousOn
    · have ht0 : 0 < t := hsub ht
      positivity
  have hratio_cont : ContinuousOn (fun t : ℝ => Θ t / clHeat (d : ℝ) V t) (Set.Icc t_min t_max) :=
    (hΘ_cont.mono hsub).div hcl_cont fun t ht => (clHeat_pos hV (hsub ht)).ne'
  obtain ⟨t_star, ht_star_mem, ht_star_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hle) hratio_cont
  have ht_star_pos : 0 < t_star := hsub ht_star_mem
  have hgt : 1 < Θ t_star / clHeat (d : ℝ) V t_star :=
    (one_lt_div (clHeat_pos hV ht_star_pos)).mpr (hΘ_strict t_star ht_star_pos)
  refine ⟨Θ t_star / clHeat (d : ℝ) V t_star - 1, by linarith, fun t ht => ?_⟩
  have hcl_pos : 0 < clHeat (d : ℝ) V t := clHeat_pos hV (hsub ht)
  have hle' : Θ t_star / clHeat (d : ℝ) V t_star ≤ Θ t / clHeat (d : ℝ) V t := ht_star_min ht
  rw [le_div_iff₀ hcl_pos] at hle'
  linarith

/-- For `0 ≤ q < 1` and `A, B ≥ 0`, `q^n * (A * n + B) < 1` for all sufficiently large `n`. -/
theorem exists_nat_pow_mul_linear_lt_one {q A B : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (_hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → q ^ n * (A * (n : ℝ) + B) < 1 := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · refine ⟨1, le_rfl, fun n hn => ?_⟩
    rw [zero_pow (by omega), zero_mul]; norm_num
  set r : ℝ := 1 / q - 1
  have hr_pos : 0 < r := by
    have : 1 < 1 / q := (one_lt_div hq_pos).mpr hq1
    linarith
  have hinv_eq : (1 + r) = q⁻¹ := by simp [r]
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max 2 (2 * (A + B + 1) / r ^ 2 + 2))
  refine ⟨max 2 n₀, le_trans (by norm_num) (le_max_left 2 n₀), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left 2 n₀) hn
  have hn_gt : 2 * (A + B + 1) / r ^ 2 + 2 < (n : ℝ) := by
    have h1 : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right 2 n₀) hn
    linarith [le_max_right (2 : ℝ) (2 * (A + B + 1) / r ^ 2 + 2)]
  have hbinom : ((n : ℝ) * ((n : ℝ) - 1) / 2) * r ^ 2 ≤ (1 + r) ^ n := by
    rw [add_comm (1 : ℝ), add_pow]
    have hmem : 2 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hterm := Finset.single_le_sum (f := fun j => r ^ j * (1 : ℝ) ^ (n - j) * (Nat.choose n j : ℝ))
      (fun j _ => by positivity) hmem
    have hchoose : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have hdiv : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
      have hcast : ((n * (n - 1) / 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) / 2 := by
        rw [Nat.cast_div hdiv (by norm_num), Nat.cast_ofNat]
      rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [one_pow, mul_one, hchoose] at hterm
    linarith
  have hlt_rhs : A * (n : ℝ) + B < ((n : ℝ) * ((n : ℝ) - 1) / 2) * r ^ 2 := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h1 : (A + B + 1) * (n : ℝ) < ((n : ℝ) * ((n : ℝ) - 1) / 2) * r ^ 2 := by
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      have hstep : 2 * (A + B + 1) < ((n : ℝ) - 1) * r ^ 2 := by
        have := (div_lt_iff₀ hr2).mp (by linarith : 2 * (A + B + 1) / r ^ 2 < (n : ℝ) - 1)
        linarith
      nlinarith
    nlinarith
  have hpow_gt : A * (n : ℝ) + B < (1 + r) ^ n := lt_of_lt_of_le hlt_rhs hbinom
  rw [hinv_eq, inv_pow] at hpow_gt
  have hqn_pos : 0 < q ^ n := pow_pos hq_pos n
  calc q ^ n * (A * (n : ℝ) + B) < q ^ n * (q ^ n)⁻¹ := mul_lt_mul_of_pos_left hpow_gt hqn_pos
    _ = 1 := mul_inv_cancel₀ hqn_pos.ne'

/-- For `ε > 0` and `K ≥ 0`, `2 * exp(K * n^(3/4)) < (1 + ε)^n` for all large `n`. -/
theorem exists_nat_two_exp_rpow_lt_pow {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      2 * exp (K * (n : ℝ) ^ (3 / 4 : ℝ)) < (1 + ε) ^ n := by
  set c : ℝ := log (1 + ε)
  have hc_pos : 0 < c := log_pos (by linarith)
  set M : ℝ := max (2 * log 2 / c + 1) ((2 * K / c + 1) ^ 4)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max 1 M)
  refine ⟨max 1 n₀, le_max_left 1 n₀, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 n₀) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_gt : M < (n : ℝ) := by
    have h1 : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right 1 n₀) hn
    linarith [le_max_right (1 : ℝ) M]
  have hlog2 : log 2 < (c / 2) * (n : ℝ) := by
    have h1 : 2 * log 2 / c + 1 < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_gt
    have h2 : 2 * log 2 < c * (n : ℝ) := by
      have := (div_lt_iff₀ hc_pos).mp (by linarith : 2 * log 2 / c < (n : ℝ))
      linarith
    linarith
  have hK_bound : K * (n : ℝ) ^ (3 / 4 : ℝ) < (c / 2) * (n : ℝ) := by
    have h1 : (2 * K / c + 1) ^ 4 < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn_gt
    have hroot : 2 * K / c + 1 < (n : ℝ) ^ (1 / 4 : ℝ) := by
      have hpos_b : 0 ≤ 2 * K / c + 1 := by positivity
      have h4 : ((2 * K / c + 1) ^ 4) ^ (1 / 4 : ℝ) = 2 * K / c + 1 := by
        rw [← rpow_natCast, ← rpow_mul hpos_b]; norm_num
      rw [← h4]
      exact rpow_lt_rpow (by positivity) h1 (by norm_num)
    have hK_lt : K < (c / 2) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h2 : 2 * K / c < (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
      have h3 := (div_lt_iff₀ hc_pos).mp h2
      linarith
    have hsplit : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) := by
      rw [← rpow_add hn_pos]; norm_num
    calc K * (n : ℝ) ^ (3 / 4 : ℝ)
        < ((c / 2) * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ) :=
          mul_lt_mul_of_pos_right hK_lt (rpow_pos_of_pos hn_pos _)
      _ = (c / 2) * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) := by ring
      _ = (c / 2) * (n : ℝ) := by rw [hsplit]
  have hlog_tot : log (2 * exp (K * (n : ℝ) ^ (3 / 4 : ℝ))) < log ((1 + ε) ^ n) := by
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp, log_pow]
    simp only [c] at hlog2 hK_bound
    linarith
  exact (log_lt_log_iff (by positivity) (pow_pos (by linarith) n)).mp hlog_tot

/-! ### Part 4: Theorem A Sufficiency (Dirichlet) -/

/-- Spectral data for a smooth compact Riemannian manifold `M` with boundary (`d ≥ 2`, volume `V`)
satisfying strict Dirichlet heat-trace control `Θ(t) < cl(t)`, two-term Riesz comparison `(R)`,
and single-factor sharp remainder `(H)` (matching Theorem A(D)). -/
structure DirichletManifoldData (d : ℕ) (V a M' C_H : ℝ) where
  /-- Dirichlet eigenvalue counting function `N_D(M^n; Λ)`. -/
  N : ℕ → ℝ → ℝ
  /-- Dirichlet Riesz mean `R_γ^D(M^n; Λ)`. -/
  Rm : ℕ → ℝ → ℝ → ℝ
  /-- Single-factor Dirichlet heat trace `Θ_D(t)`. -/
  Θ : ℝ → ℝ
  /-- Zero eigenvalues at `Λ = 0` for `n ≥ 1`. -/
  N_zero : ∀ n, 1 ≤ n → N n 0 = 0
  /-- Nonnegativity of `Θ`. -/
  Θ_nonneg : ∀ t, 0 < t → 0 ≤ Θ t
  /-- Continuity of `Θ` on `(0, ∞)`. -/
  Θ_cont : ContinuousOn Θ (Set.Ioi 0)
  /-- Strict global heat-trace inequality `Θ(t) < cl(t)` for all `t > 0`. -/
  Θ_strict : ∀ t, 0 < t → Θ t < clHeat (d : ℝ) V t
  /-- Exponential large-time decay relative to `cl(t)` (from `λ₁ > 0`). -/
  Θ_decay : Filter.Tendsto (fun t => Θ t / clHeat (d : ℝ) V t) Filter.atTop (nhds 0)
  /-- Chernoff upper bound on `M^n`: `N(M^n; Λ) ≤ exp(t Λ) Θ(t)^n`. -/
  chernoff : ∀ n t Λ, 1 ≤ n → 0 < t → 0 ≤ Λ → N n Λ ≤ exp (t * Λ) * (Θ t) ^ n
  /-- Step D1-D2 binomial comparison against `s^{*m}` (`s = v + M' δ_0`). -/
  damped_riesz_bound : ∀ (m : ℕ) (g Λ : ℝ), 1 ≤ m → 1 ≤ g → 0 < Λ →
    Rm m g Λ ≤ ∑ j ∈ Finset.range (m + 1),
      (Nat.choose m j : ℝ) * M' ^ j *
        exp (-a * ((m - j : ℕ) : ℝ) ^ (3 / 2 : ℝ) / √Λ) *
        rieszCl (d : ℝ) V (m - j) g Λ
  /-- Step D3 one-factor peeling with `(H)`. -/
  one_factor_slice_HD : ∀ (n : ℕ) (Λ : ℝ), 2 ≤ n → 0 < Λ →
    N n Λ ≤ L 0 (d : ℝ) * V * Rm (n - 1) ((d : ℝ) / 2) Λ +
      C_H * (Rm (n - 1) (((d : ℝ) - 1) / 2) Λ + N (n - 1) Λ)
  /-- Markov bound `N(M^m; Λ) ≤ R_1(M^m; Λ + D) / D`. -/
  markov_one : ∀ (m : ℕ) (D Λ : ℝ), 1 ≤ m → 0 < D → 0 < Λ → N m Λ ≤ Rm m 1 (Λ + D) / D
  /-- Elementary AM-GM bound for `d = 2`: `R_{1/2}(Λ) ≤ R_1(Λ + D) / (2 √D)`. -/
  riesz_half_le_one : ∀ (m : ℕ) (D Λ : ℝ), 1 ≤ m → 0 < D → 0 < Λ →
    Rm m (1 / 2) Λ ≤ (1 / (2 * √D)) * Rm m 1 (Λ + D)

private lemma rieszCl_one_shifted_div_le {d n : ℕ} {V Λ : ℝ}
    (hd : 2 ≤ d) (hn : 2 ≤ n) (hV : 0 < V) (hΛ : 0 < Λ) :
    let m := n - 1
    let D := Λ / (n : ℝ)
    let C_N1 := 2 * exp (1 + (d : ℝ) / 2) * (2 * π * ((d : ℝ) + 2)) ^ ((d : ℝ) / 2) / V
    rieszCl (d : ℝ) V m 1 (Λ + D) / D ≤
      C_N1 * (√((n : ℝ) / Λ)) ^ (d : ℝ) * weyl (d : ℝ) V n Λ := by
  intro m D C_N1
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hm_eq : (m : ℝ) = (n : ℝ) - 1 := by simp only [m]; rw [Nat.cast_sub hn1, Nat.cast_one]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm_ge_half : (n : ℝ) / 2 ≤ (m : ℝ) := by
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  unfold rieszCl weyl
  have hΛD_eq : Λ + D = (1 + 1 / (n : ℝ)) * Λ := by simp only [D]; field_simp
  have hpow_split : (Λ + D) ^ (1 + (m : ℝ) * (d : ℝ) / 2) =
      (1 + 1 / (n : ℝ)) ^ (1 + (m : ℝ) * (d : ℝ) / 2) *
        Λ ^ (1 + (m : ℝ) * (d : ℝ) / 2) := by
    rw [hΛD_eq, mul_rpow (by positivity) hΛ.le]
  have hone_add_le : (1 + 1 / (n : ℝ)) ^ (1 + (m : ℝ) * (d : ℝ) / 2) ≤
      exp (1 + (d : ℝ) / 2) := by
    have hlog : log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (x := 1 + 1 / (n : ℝ)) (by positivity)]
    rw [rpow_def_of_pos (by positivity)]
    apply exp_le_exp.mpr
    have hmul : log (1 + 1 / (n : ℝ)) * (1 + (m : ℝ) * (d : ℝ) / 2) ≤
        (1 / (n : ℝ)) * (1 + (m : ℝ) * (d : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hlog (by positivity)
    have hfrac : (1 / (n : ℝ)) * (1 + (m : ℝ) * (d : ℝ) / 2) ≤ 1 + (d : ℝ) / 2 := by
      rw [one_div_mul_eq_div, div_le_iff₀ hn_pos]
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith
    exact hmul.trans hfrac
  have hL1_eq : L 1 ((m : ℝ) * (d : ℝ)) =
      L 0 ((m : ℝ) * (d : ℝ)) / (1 + (m : ℝ) * (d : ℝ) / 2) :=
    L_one_eq_L_zero_div (by positivity)
  have hL0_ratio : L 0 ((m : ℝ) * (d : ℝ)) ≤
      (2 * π * ((d : ℝ) + 2)) ^ ((d : ℝ) / 2) * (n : ℝ) ^ ((d : ℝ) / 2) *
        L 0 ((n : ℝ) * (d : ℝ)) := by
    have hD_nn : (0 : ℝ) ≤ (n : ℝ) * (d : ℝ) := by positivity
    have hkD : (d : ℝ) ≤ (n : ℝ) * (d : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith
    have hsub : (n : ℝ) * (d : ℝ) - (d : ℝ) = (m : ℝ) * (d : ℝ) := by rw [hm_eq]; ring
    have hbd := L_div_L_le (γ := 0) (D := (n : ℝ) * (d : ℝ)) (k := (d : ℝ))
      le_rfl hD_nn hd_pos.le hkD
    rw [hsub] at hbd
    have hL0_pos : 0 < L 0 ((n : ℝ) * (d : ℝ)) := L_pos le_rfl hD_nn
    have h1 := (div_le_iff₀ hL0_pos).mp hbd
    have hsplit : (2 * π * ((n : ℝ) * ((d : ℝ) + 2))) ^ ((d : ℝ) / 2) =
        (2 * π * ((d : ℝ) + 2)) ^ ((d : ℝ) / 2) * (n : ℝ) ^ ((d : ℝ) / 2) := by
      rw [show 2 * π * ((n : ℝ) * ((d : ℝ) + 2)) = (2 * π * ((d : ℝ) + 2)) * (n : ℝ) by ring,
        mul_rpow (by positivity) hn_pos.le]
    rw [← hsplit]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hL0_pos.le)
    refine rpow_le_rpow (by positivity) ?_ (by positivity)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hpi : 0 < 2 * π := by positivity
    nlinarith
  have hcancel_n : (n : ℝ) / (1 + (m : ℝ) * (d : ℝ) / 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hΛ_ratio : Λ ^ (1 + (m : ℝ) * (d : ℝ) / 2) / Λ =
      Λ ^ ((n : ℝ) * (d : ℝ) / 2) * Λ ^ (-(d : ℝ) / 2) := by
    rw [div_eq_mul_inv, ← rpow_neg_one Λ, ← rpow_add hΛ, ← rpow_add hΛ]
    congr 1; rw [hm_eq]; ring
  have hV_ratio : V ^ m = V ^ n / V := by
    rw [eq_div_iff hV.ne', ← pow_succ, show m + 1 = n by omega]
  have hy_d : (√((n : ℝ) / Λ)) ^ (d : ℝ) = (n : ℝ) ^ ((d : ℝ) / 2) * Λ ^ (-(d : ℝ) / 2) := by
    rw [sqrt_eq_rpow, ← rpow_mul (by positivity), div_rpow hn_pos.le hΛ.le,
      div_eq_mul_inv, ← rpow_neg hΛ.le]
    congr 1 <;> congr 1 <;> ring
  rw [hpow_split, hL1_eq, hV_ratio]
  have hrew : L 0 ((m : ℝ) * (d : ℝ)) / (1 + (m : ℝ) * (d : ℝ) / 2) * (V ^ n / V) *
        ((1 + 1 / (n : ℝ)) ^ (1 + (m : ℝ) * (d : ℝ) / 2) *
          Λ ^ (1 + (m : ℝ) * (d : ℝ) / 2)) / D =
      ((n : ℝ) / (1 + (m : ℝ) * (d : ℝ) / 2)) *
        (1 + 1 / (n : ℝ)) ^ (1 + (m : ℝ) * (d : ℝ) / 2) *
        L 0 ((m : ℝ) * (d : ℝ)) * (1 / V) * V ^ n *
        (Λ ^ (1 + (m : ℝ) * (d : ℝ) / 2) / Λ) := by
    simp only [D]; field_simp
  rw [hrew, hΛ_ratio]
  have hstep1 : ((n : ℝ) / (1 + (m : ℝ) * (d : ℝ) / 2)) *
        (1 + 1 / (n : ℝ)) ^ (1 + (m : ℝ) * (d : ℝ) / 2) *
        L 0 ((m : ℝ) * (d : ℝ)) ≤
      2 * exp (1 + (d : ℝ) / 2) *
        ((2 * π * ((d : ℝ) + 2)) ^ ((d : ℝ) / 2) * (n : ℝ) ^ ((d : ℝ) / 2) *
          L 0 ((n : ℝ) * (d : ℝ))) := by
    have ha1 := mul_le_mul hcancel_n hone_add_le (by positivity) (by norm_num)
    exact mul_le_mul ha1 hL0_ratio (L_pos le_rfl (by positivity)).le (by positivity)
  have htail_nn : 0 ≤ (1 / V) * V ^ n * (Λ ^ ((n : ℝ) * (d : ℝ) / 2) * Λ ^ (-(d : ℝ) / 2)) := by
    positivity
  have hmul := mul_le_mul_of_nonneg_right hstep1 htail_nn
  calc ((n : ℝ) / (1 + (m : ℝ) * (d : ℝ) / 2)) *
          (1 + 1 / (n : ℝ)) ^ (1 + (m : ℝ) * (d : ℝ) / 2) *
          L 0 ((m : ℝ) * (d : ℝ)) * (1 / V) * V ^ n *
          (Λ ^ ((n : ℝ) * (d : ℝ) / 2) * Λ ^ (-(d : ℝ) / 2))
      = (((n : ℝ) / (1 + (m : ℝ) * (d : ℝ) / 2)) *
          (1 + 1 / (n : ℝ)) ^ (1 + (m : ℝ) * (d : ℝ) / 2) *
          L 0 ((m : ℝ) * (d : ℝ))) *
          ((1 / V) * V ^ n * (Λ ^ ((n : ℝ) * (d : ℝ) / 2) * Λ ^ (-(d : ℝ) / 2))) := by ring
    _ ≤ (2 * exp (1 + (d : ℝ) / 2) *
          ((2 * π * ((d : ℝ) + 2)) ^ ((d : ℝ) / 2) * (n : ℝ) ^ ((d : ℝ) / 2) *
            L 0 ((n : ℝ) * (d : ℝ)))) *
          ((1 / V) * V ^ n * (Λ ^ ((n : ℝ) * (d : ℝ) / 2) * Λ ^ (-(d : ℝ) / 2))) := hmul
    _ = C_N1 * ((n : ℝ) ^ ((d : ℝ) / 2) * Λ ^ (-(d : ℝ) / 2)) *
          (L 0 ((n : ℝ) * (d : ℝ)) * V ^ n * Λ ^ ((n : ℝ) * (d : ℝ) / 2)) := by
          simp only [C_N1]; ring
    _ = C_N1 * (√((n : ℝ) / Λ)) ^ (d : ℝ) *
          (L 0 ((n : ℝ) * (d : ℝ)) * V ^ n * Λ ^ ((n : ℝ) * (d : ℝ) / 2)) := by rw [hy_d]

private lemma rieszCl_half_div_weyl_le {d n : ℕ} {V Λ : ℝ}
    (hd : 3 ≤ d) (hn : 2 ≤ n) (hV : 0 < V) (hΛ : 0 < Λ) :
    let m := n - 1
    rieszCl (d : ℝ) V m (((d : ℝ) - 1) / 2) Λ ≤
      ((1 / L 0 ((d : ℝ) - 1)) * (2 * π * ((d : ℝ) + 2)) ^ (1 / 2 : ℝ) / V) *
        √((n : ℝ) / Λ) * weyl (d : ℝ) V n Λ := by
  intro m
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hm_eq : (m : ℝ) = (n : ℝ) - 1 := by simp only [m]; rw [Nat.cast_sub hn1, Nat.cast_one]
  have hd3_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold rieszCl weyl
  have hLmul : L 0 ((d : ℝ) - 1) * L (((d : ℝ) - 1) / 2) ((m : ℝ) * (d : ℝ) + 1) =
      L 0 ((n : ℝ) * (d : ℝ)) := by
    have h := L_mul (γ := 0) (a := (d : ℝ) - 1) (b := (m : ℝ) * (d : ℝ) + 1)
      le_rfl (by linarith)
    rw [zero_add] at h
    rw [h, hm_eq]; congr 1; ring
  have hLratio : L (((d : ℝ) - 1) / 2) ((m : ℝ) * (d : ℝ)) /
      L (((d : ℝ) - 1) / 2) ((m : ℝ) * (d : ℝ) + 1) ≤
      (2 * π * ((n : ℝ) * ((d : ℝ) + 2))) ^ (1 / 2 : ℝ) := by
    have hmd_nn : (0 : ℝ) ≤ (m : ℝ) * (d : ℝ) := by positivity
    have hbd := L_div_L_le (γ := ((d : ℝ) - 1) / 2) (D := (m : ℝ) * (d : ℝ) + 1) (k := 1)
      (by linarith) (by linarith) (by norm_num) (by linarith)
    rw [add_sub_cancel_right] at hbd
    refine hbd.trans (rpow_le_rpow (mul_nonneg (by positivity) (by linarith)) ?_ (by norm_num))
    have hpi : 0 < 2 * π := by positivity
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hlin : (m : ℝ) * (d : ℝ) + 1 + 2 * (((d : ℝ) - 1) / 2) + 2 ≤
        (n : ℝ) * ((d : ℝ) + 2) := by rw [hm_eq]; nlinarith
    nlinarith
  have hLd1_pos : 0 < L 0 ((d : ℝ) - 1) := L_pos le_rfl (by linarith)
  have hLmd1_pos : 0 < L (((d : ℝ) - 1) / 2) ((m : ℝ) * (d : ℝ) + 1) := by
    have hmd_nn : (0 : ℝ) ≤ (m : ℝ) * (d : ℝ) := by positivity
    exact L_pos (by linarith) (by linarith)
  have hL_bound : L (((d : ℝ) - 1) / 2) ((m : ℝ) * (d : ℝ)) ≤
      (1 / L 0 ((d : ℝ) - 1)) * (2 * π * ((d : ℝ) + 2)) ^ (1 / 2 : ℝ) *
        (n : ℝ) ^ (1 / 2 : ℝ) * L 0 ((n : ℝ) * (d : ℝ)) := by
    have h1 := (div_le_iff₀ hLmd1_pos).mp hLratio
    have h2 : L (((d : ℝ) - 1) / 2) ((m : ℝ) * (d : ℝ) + 1) =
        L 0 ((n : ℝ) * (d : ℝ)) / L 0 ((d : ℝ) - 1) := by
      rw [eq_div_iff hLd1_pos.ne', mul_comm, hLmul]
    rw [h2] at h1
    have hsplit : (2 * π * ((n : ℝ) * ((d : ℝ) + 2))) ^ (1 / 2 : ℝ) =
        (2 * π * ((d : ℝ) + 2)) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show 2 * π * ((n : ℝ) * ((d : ℝ) + 2)) = (2 * π * ((d : ℝ) + 2)) * (n : ℝ) by ring,
        mul_rpow (by positivity) hn_pos.le]
    rw [hsplit] at h1
    calc L (((d : ℝ) - 1) / 2) ((m : ℝ) * (d : ℝ))
        ≤ (2 * π * ((d : ℝ) + 2)) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) *
            (L 0 ((n : ℝ) * (d : ℝ)) / L 0 ((d : ℝ) - 1)) := h1
      _ = (1 / L 0 ((d : ℝ) - 1)) * (2 * π * ((d : ℝ) + 2)) ^ (1 / 2 : ℝ) *
            (n : ℝ) ^ (1 / 2 : ℝ) * L 0 ((n : ℝ) * (d : ℝ)) := by ring
  have hV_ratio : V ^ m = V ^ n / V := by
    rw [eq_div_iff hV.ne', ← pow_succ, show m + 1 = n by omega]
  have hΛ_ratio : Λ ^ (((d : ℝ) - 1) / 2 + (m : ℝ) * (d : ℝ) / 2) =
      Λ ^ ((n : ℝ) * (d : ℝ) / 2) * Λ ^ (-(1 / 2 : ℝ)) := by
    rw [← rpow_add hΛ]; congr 1; rw [hm_eq]; ring
  have hy_eq : (n : ℝ) ^ (1 / 2 : ℝ) * Λ ^ (-(1 / 2 : ℝ)) = √((n : ℝ) / Λ) := by
    rw [sqrt_eq_rpow, div_rpow hn_pos.le hΛ.le, rpow_neg hΛ.le, ← div_eq_mul_inv]
  rw [hV_ratio, hΛ_ratio]
  have htail_nn : 0 ≤ (V ^ n / V) * (Λ ^ ((n : ℝ) * (d : ℝ) / 2) * Λ ^ (-(1 / 2 : ℝ))) := by
    positivity
  have hmul := mul_le_mul_of_nonneg_right hL_bound htail_nn
  calc L (((d : ℝ) - 1) / 2) ((m : ℝ) * (d : ℝ)) * (V ^ n / V) *
          (Λ ^ ((n : ℝ) * (d : ℝ) / 2) * Λ ^ (-(1 / 2 : ℝ)))
      = L (((d : ℝ) - 1) / 2) ((m : ℝ) * (d : ℝ)) *
          ((V ^ n / V) * (Λ ^ ((n : ℝ) * (d : ℝ) / 2) * Λ ^ (-(1 / 2 : ℝ)))) := by ring
    _ ≤ ((1 / L 0 ((d : ℝ) - 1)) * (2 * π * ((d : ℝ) + 2)) ^ (1 / 2 : ℝ) *
          (n : ℝ) ^ (1 / 2 : ℝ) * L 0 ((n : ℝ) * (d : ℝ))) *
          ((V ^ n / V) * (Λ ^ ((n : ℝ) * (d : ℝ) / 2) * Λ ^ (-(1 / 2 : ℝ)))) := hmul
    _ = (1 / L 0 ((d : ℝ) - 1)) * (2 * π * ((d : ℝ) + 2)) ^ (1 / 2 : ℝ) / V *
          ((n : ℝ) ^ (1 / 2 : ℝ) * Λ ^ (-(1 / 2 : ℝ))) *
          (L 0 ((n : ℝ) * (d : ℝ)) * V ^ n * Λ ^ ((n : ℝ) * (d : ℝ) / 2)) := by ring
    _ = (1 / L 0 ((d : ℝ) - 1)) * (2 * π * ((d : ℝ) + 2)) ^ (1 / 2 : ℝ) / V *
          √((n : ℝ) / Λ) *
          (L 0 ((n : ℝ) * (d : ℝ)) * V ^ n * Λ ^ ((n : ℝ) * (d : ℝ) / 2)) := by rw [hy_eq]

private lemma rieszCl_main_tele {d n : ℕ} {V Λ : ℝ} (hn : 1 ≤ n) :
    L 0 (d : ℝ) * V * rieszCl (d : ℝ) V (n - 1) ((d : ℝ) / 2) Λ = weyl (d : ℝ) V n Λ := by
  unfold rieszCl weyl
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hLm := L_regimeB_main hd_nn hn
  have hVm : V * V ^ (n - 1) = V ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hexp : (d : ℝ) / 2 + ((n - 1 : ℕ) : ℝ) * (d : ℝ) / 2 = (n : ℝ) * (d : ℝ) / 2 := by
    rw [Nat.cast_sub hn, Nat.cast_one]; ring
  rw [hexp]
  calc L 0 (d : ℝ) * V * (L ((d : ℝ) / 2) (((n - 1 : ℕ) : ℝ) * (d : ℝ)) * V ^ (n - 1) *
          Λ ^ ((n : ℝ) * (d : ℝ) / 2))
      = (L 0 (d : ℝ) * L ((d : ℝ) / 2) (((n - 1 : ℕ) : ℝ) * (d : ℝ))) * (V * V ^ (n - 1)) *
          Λ ^ ((n : ℝ) * (d : ℝ) / 2) := by ring
    _ = L 0 ((n : ℝ) * (d : ℝ)) * V ^ n * Λ ^ ((n : ℝ) * (d : ℝ) / 2) := by rw [hLm, hVm]

/-- **Theorem A (Dirichlet Sufficiency)**:
For any `M` (`d ≥ 2`, `V > 0`) satisfying `DirichletManifoldData`, there exists `n₀ ≥ 2`
such that Dirichlet Polya `N_D(M^n; Λ) ≤ W(M^n; Λ)` holds for ALL `n ≥ n₀` and ALL `Λ ≥ 0`. -/
theorem curved_tensor_power_sufficiency_dirichlet {d : ℕ} {V a M' C_H : ℝ}
    (M : DirichletManifoldData d V a M' C_H)
    (hd : 2 ≤ d) (hV : 0 < V) (ha : 0 < a) (hM' : 0 ≤ M') (hCH : 0 ≤ C_H) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ Λ : ℝ, 0 ≤ Λ →
      M.N n Λ ≤ weyl (d : ℝ) V n Λ := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  set C_b : ℝ := max (C_bin d V a M' ((d : ℝ) / 2))
    (max (C_bin d V a M' 1) (C_bin d V a M' (((d : ℝ) - 1) / 2)))
  have hCb_nn : 0 ≤ C_b := le_trans (C_bin_nonneg hV hM' (by linarith)) (le_max_left _ _)
  set C_N1 : ℝ := 2 * exp (1 + (d : ℝ) / 2) * (2 * π * ((d : ℝ) + 2)) ^ ((d : ℝ) / 2) / V
  have hCN1_nn : 0 ≤ C_N1 := by positivity
  set C_half : ℝ :=
    if d = 2 then C_N1 / 2
    else (1 / L 0 ((d : ℝ) - 1)) * (2 * π * ((d : ℝ) + 2)) ^ (1 / 2 : ℝ) / V
  have hChalf_nn : 0 ≤ C_half := by
    simp only [C_half]
    split_ifs
    · positivity
    · have : 0 < L 0 ((d : ℝ) - 1) := L_pos le_rfl (by linarith)
      positivity
  set C_rem : ℝ := C_H * (C_half + C_N1)
  have hCrem_nn : 0 ≤ C_rem := by positivity
  set y₀ : ℝ := min 1 (min (a / (2 * (C_b + 1))) (1 / (2 * (C_rem + 1))))
  have hy₀_pos : 0 < y₀ := by
    simp only [y₀, lt_min_iff]
    exact ⟨by norm_num, by positivity, by positivity⟩
  have hy₀_le1 : y₀ ≤ 1 := min_le_left _ _
  have hy₀_Cb : C_b * y₀ ≤ a / 2 := by
    have h1 : y₀ ≤ a / (2 * (C_b + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : (C_b + 1) * y₀ ≤ a / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C_b + 1))).mp h1
      linarith
    nlinarith
  have hy₀_Crem : C_rem * y₀ ≤ 1 / 2 := by
    have h1 : y₀ ≤ 1 / (2 * (C_rem + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 : (C_rem + 1) * y₀ ≤ 1 / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C_rem + 1))).mp h1
      linarith
    nlinarith
  set B : ℝ := 1 / y₀ ^ 2
  set t₁ : ℝ := (d : ℝ) / (2 * B)
  have ht₁_pos : 0 < t₁ := by positivity
  obtain ⟨q, hq0, hq1, hq_bound⟩ :=
    exists_uniform_heat_ratio_lt_one hV ht₁_pos M.Θ_nonneg M.Θ_cont M.Θ_strict M.Θ_decay
  obtain ⟨n_low, _, hn_low_bound⟩ :=
    exists_nat_pow_mul_linear_lt_one hq0 hq1 (A := exp 2 * (d : ℝ)) (B := 0)
      (by positivity) le_rfl
  obtain ⟨n_high, hn_high⟩ := exists_nat_gt (16 * C_rem / a + 2)
  set n₀ : ℕ := max 2 (max n_low n_high)
  refine ⟨n₀, le_max_left _ _, fun n hn Λ hΛ => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by omega
  rcases eq_or_lt_of_le hΛ with rfl | hΛ_pos
  · rw [M.N_zero n hn1, weyl_zero hd_pos hn1]
  by_cases hlow : Λ ≤ B * (n : ℝ)
  · -- Step D5: Low energy via Chernoff
    set t : ℝ := (n : ℝ) * (d : ℝ) / (2 * Λ)
    have ht_ge : t₁ ≤ t := by
      simp only [t₁, t]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have ht_pos : 0 < t := lt_of_lt_of_le ht₁_pos ht_ge
    have hΘ_le : M.Θ t ≤ q * clHeat (d : ℝ) V t := hq_bound t ht_ge
    have hpow : (M.Θ t) ^ n ≤ q ^ n * (clHeat (d : ℝ) V t) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (M.Θ_nonneg t ht_pos) hΘ_le n
    have hnd1 : 1 ≤ (n : ℝ) * (d : ℝ) / 2 := by
      have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith
    have hcw := chernoff_clHeat_le_weyl hd_pos hV hnd1 hΛ_pos
    have hn_ge_low : n_low ≤ n :=
      le_trans (le_trans (le_max_left n_low n_high) (le_max_right 2 _)) hn
    have hdecay := hn_low_bound n hn_ge_low
    simp only [add_zero] at hdecay
    have hcoeff_eq : 2 * exp 2 * ((n : ℝ) * (d : ℝ) / 2) = exp 2 * (d : ℝ) * (n : ℝ) := by ring
    have hw_pos : 0 < weyl (d : ℝ) V n Λ := weyl_pos hd_pos.le hV n hΛ_pos
    calc M.N n Λ ≤ exp (t * Λ) * (M.Θ t) ^ n := M.chernoff n t Λ hn1 ht_pos hΛ_pos.le
      _ ≤ exp (t * Λ) * (q ^ n * (clHeat (d : ℝ) V t) ^ n) :=
            mul_le_mul_of_nonneg_left hpow (exp_pos _).le
      _ = q ^ n * (exp (t * Λ) * (clHeat (d : ℝ) V t) ^ n) := by ring
      _ ≤ q ^ n * ((2 * exp 2 * ((n : ℝ) * (d : ℝ) / 2)) * weyl (d : ℝ) V n Λ) :=
            mul_le_mul_of_nonneg_left hcw (pow_nonneg hq0 n)
      _ = (q ^ n * (exp 2 * (d : ℝ) * (n : ℝ))) * weyl (d : ℝ) V n Λ := by
            rw [hcoeff_eq]; ring
      _ ≤ 1 * weyl (d : ℝ) V n Λ := mul_le_mul_of_nonneg_right hdecay.le hw_pos.le
      _ = weyl (d : ℝ) V n Λ := one_mul _
  · -- Steps D2-D4: High energy
    push Not at hlow
    set m : ℕ := n - 1
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hm_eq : (m : ℝ) = (n : ℝ) - 1 := by simp only [m]; rw [Nat.cast_sub hn1, Nat.cast_one]
    have hm_ge_half : (n : ℝ) / 2 ≤ (m : ℝ) := by
      have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    set y : ℝ := √((n : ℝ) / Λ)
    have hy_pos : 0 < y := sqrt_pos.mpr (div_pos hn_pos hΛ_pos)
    have hy_le : y ≤ y₀ := by
      have hsq : (n : ℝ) / Λ ≤ y₀ ^ 2 := by
        rw [div_le_iff₀ hΛ_pos]
        have h1 : (n : ℝ) / y₀ ^ 2 < Λ := by
          simpa only [B, one_div, inv_mul_eq_div] using hlow
        have := (div_lt_iff₀ (sq_pos_of_pos hy₀_pos)).mp h1
        linarith
      calc y = √((n : ℝ) / Λ) := rfl
        _ ≤ √(y₀ ^ 2) := sqrt_le_sqrt hsq
        _ = y₀ := sqrt_sq hy₀_pos.le
    have hy_le1 : y ≤ 1 := hy_le.trans hy₀_le1
    set y_m : ℝ := √((m : ℝ) / Λ)
    have hym_pos : 0 < y_m := sqrt_pos.mpr (div_pos hm_pos hΛ_pos)
    have hym_le_y : y_m ≤ y := sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hΛ_pos.le)
    have hym_le1 : y_m ≤ 1 := hym_le_y.trans hy_le1
    have hym_ge : y / 2 ≤ y_m := by
      have h1 : (n : ℝ) / (4 * Λ) ≤ (m : ℝ) / Λ := by
        rw [div_le_div_iff₀ (by positivity) hΛ_pos]; nlinarith
      calc y / 2 = √((n : ℝ) / (4 * Λ)) := by
            simp only [y]
            rw [show (n : ℝ) / (4 * Λ) = ((n : ℝ) / Λ) / 4 by ring, sqrt_div (by positivity)]
            norm_num
        _ ≤ √((m : ℝ) / Λ) := sqrt_le_sqrt h1
    have hw_pos : 0 < weyl (d : ℝ) V n Λ := weyl_pos hd_pos.le hV n hΛ_pos
    -- Bound 1: Main term
    have hmain_bound : L 0 (d : ℝ) * V * M.Rm m ((d : ℝ) / 2) Λ ≤
        exp (-(a / 4) * (m : ℝ) * y) * weyl (d : ℝ) V n Λ := by
      have h3 := (M.damped_riesz_bound m ((d : ℝ) / 2) Λ hm1 (by linarith) hΛ_pos).trans
        (binomial_damped_riesz_bound hd hm1 hV ha hM' (by linarith : (1 : ℝ) ≤ (d : ℝ) / 2)
          hΛ_pos hym_le1)
      have hCb_ym : C_bin d V a M' ((d : ℝ) / 2) * y_m ≤ a / 2 :=
        le_trans (mul_le_mul (le_max_left _ _) (hym_le_y.trans hy_le) hym_pos.le hCb_nn) hy₀_Cb
      have hsq_eq : (m : ℝ) / Λ = y_m ^ 2 := (sq_sqrt (div_nonneg hm_pos.le hΛ_pos.le)).symm
      have hexp_le : -a * (m : ℝ) * y_m + C_bin d V a M' ((d : ℝ) / 2) * (m : ℝ) * ((m : ℝ) / Λ) ≤
          -(a / 4) * (m : ℝ) * y := by
        rw [hsq_eq]
        have hstep1 : C_bin d V a M' ((d : ℝ) / 2) * (m : ℝ) * y_m ^ 2 ≤
            (a / 2) * (m : ℝ) * y_m := by
          have := mul_le_mul_of_nonneg_right hCb_ym (mul_nonneg hm_pos.le hym_pos.le)
          linarith
        have hstep2 : (a / 4) * (m : ℝ) * y ≤ (a / 2) * (m : ℝ) * y_m := by
          have := mul_le_mul_of_nonneg_left hym_ge (mul_nonneg (by linarith : 0 ≤ a / 2) hm_pos.le)
          linarith
        linarith
      calc L 0 (d : ℝ) * V * M.Rm m ((d : ℝ) / 2) Λ
          ≤ L 0 (d : ℝ) * V *
              (exp (-a * (m : ℝ) * y_m + C_bin d V a M' ((d : ℝ) / 2) * (m : ℝ) * ((m : ℝ) / Λ)) *
                rieszCl (d : ℝ) V m ((d : ℝ) / 2) Λ) :=
            mul_le_mul_of_nonneg_left h3 (mul_nonneg (L_pos le_rfl hd_pos.le).le hV.le)
        _ = exp (-a * (m : ℝ) * y_m + C_bin d V a M' ((d : ℝ) / 2) * (m : ℝ) * ((m : ℝ) / Λ)) *
              (L 0 (d : ℝ) * V * rieszCl (d : ℝ) V m ((d : ℝ) / 2) Λ) := by ring
        _ = exp (-a * (m : ℝ) * y_m + C_bin d V a M' ((d : ℝ) / 2) * (m : ℝ) * ((m : ℝ) / Λ)) *
              weyl (d : ℝ) V n Λ := by rw [rieszCl_main_tele hn1]
        _ ≤ exp (-(a / 4) * (m : ℝ) * y) * weyl (d : ℝ) V n Λ :=
            mul_le_mul_of_nonneg_right (exp_le_exp.mpr hexp_le) hw_pos.le
    -- Bound 2: Shifted `R_1` at `Λ + D`, `D = Λ / n`
    set D : ℝ := Λ / (n : ℝ)
    have hD_pos : 0 < D := div_pos hΛ_pos hn_pos
    have hR1_shifted : M.Rm m 1 (Λ + D) / D ≤ C_N1 * y ^ (d : ℝ) * weyl (d : ℝ) V n Λ := by
      have hΛD_pos : 0 < Λ + D := by linarith
      set yD : ℝ := √((m : ℝ) / (Λ + D))
      have hyD_le : yD ≤ y₀ :=
        le_trans (sqrt_le_sqrt (div_le_div_of_nonneg_left hm_pos.le hΛ_pos (by linarith)))
          (hym_le_y.trans hy_le)
      have h3 := (M.damped_riesz_bound m 1 (Λ + D) hm1 le_rfl hΛD_pos).trans
        (binomial_damped_riesz_bound hd hm1 hV ha hM' le_rfl hΛD_pos (hyD_le.trans hy₀_le1))
      have hexp_le1 : exp (-a * (m : ℝ) * yD + C_bin d V a M' 1 * (m : ℝ) * ((m : ℝ) / (Λ + D))) ≤ 1 := by
        have hCb_le : C_bin d V a M' 1 ≤ C_b := le_trans (le_max_left _ _) (le_max_right _ _)
        have hyD_nn : 0 ≤ yD := sqrt_nonneg ((m : ℝ) / (Λ + D))
        have hstep : C_bin d V a M' 1 * yD ≤ a / 2 :=
          le_trans (mul_le_mul hCb_le hyD_le hyD_nn hCb_nn) hy₀_Cb
        have hsq : (m : ℝ) / (Λ + D) = yD ^ 2 := (sq_sqrt (div_nonneg hm_pos.le hΛD_pos.le)).symm
        have harg : -a * (m : ℝ) * yD + C_bin d V a M' 1 * (m : ℝ) * ((m : ℝ) / (Λ + D)) ≤ 0 := by
          rw [hsq]
          have hmul := mul_le_mul_of_nonneg_right hstep (mul_nonneg hm_pos.le hyD_nn)
          have hrew : C_bin d V a M' 1 * yD * ((m : ℝ) * yD) = C_bin d V a M' 1 * (m : ℝ) * yD ^ 2 := by ring
          have hnn : 0 ≤ a * (m : ℝ) * yD := by positivity
          linarith
        calc exp (-a * (m : ℝ) * yD + C_bin d V a M' 1 * (m : ℝ) * ((m : ℝ) / (Λ + D)))
            ≤ exp 0 := exp_le_exp.mpr harg
          _ = 1 := exp_zero
      have hRnn : 0 ≤ rieszCl (d : ℝ) V m 1 (Λ + D) := by
        unfold rieszCl
        have := L_pos (γ := 1) (m := (m : ℝ) * (d : ℝ)) (by norm_num) (by positivity)
        positivity
      have hRm_le : M.Rm m 1 (Λ + D) ≤ rieszCl (d : ℝ) V m 1 (Λ + D) :=
        h3.trans (by nlinarith)
      exact (div_le_div_of_nonneg_right hRm_le hD_pos.le).trans
        (rieszCl_one_shifted_div_le hd hn2 hV hΛ_pos)
    -- Bound 3: `N m Λ ≤ C_N1 * y * weyl`
    have hN_m_bound : M.N m Λ ≤ C_N1 * y * weyl (d : ℝ) V n Λ := by
      have hyd : y ^ (d : ℝ) ≤ y := by
        have h1 : y ^ (d : ℝ) ≤ y ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_ge hy_pos hy_le1 (by linarith)
        rwa [rpow_one] at h1
      calc M.N m Λ ≤ M.Rm m 1 (Λ + D) / D := M.markov_one m D Λ hm1 hD_pos hΛ_pos
        _ ≤ C_N1 * y ^ (d : ℝ) * weyl (d : ℝ) V n Λ := hR1_shifted
        _ ≤ C_N1 * y * weyl (d : ℝ) V n Λ := by gcongr
    -- Bound 4: `Rm m ((d - 1) / 2) Λ ≤ C_half * y * weyl`
    have hRhalf_bound : M.Rm m (((d : ℝ) - 1) / 2) Λ ≤ C_half * y * weyl (d : ℝ) V n Λ := by
      by_cases hd2 : d = 2
      · subst hd2
        simp only [C_half, ↓reduceIte]
        have heq_half : (((2 : ℕ) : ℝ) - 1) / 2 = (1 / 2 : ℝ) := by norm_num
        rw [heq_half]
        have hsqrtD : √D = 1 / y := by
          simp only [D, y]
          rw [sqrt_div hΛ_pos.le, sqrt_div hn_pos.le]; field_simp
        have hD_eq : D = 1 / y ^ 2 := by
          simp only [D, y, sq_sqrt (div_nonneg hn_pos.le hΛ_pos.le)]; field_simp
        have hrew : (1 / (2 * √D)) * M.Rm m 1 (Λ + D) = (1 / (2 * y)) * (M.Rm m 1 (Λ + D) / D) := by
          rw [hsqrtD, hD_eq]; field_simp
        have hy2 : y ^ ((2 : ℕ) : ℝ) = y ^ 2 := by rw [Nat.cast_ofNat, rpow_two]
        calc M.Rm m (1 / 2) Λ
            ≤ (1 / (2 * √D)) * M.Rm m 1 (Λ + D) := M.riesz_half_le_one m D Λ hm1 hD_pos hΛ_pos
          _ = (1 / (2 * y)) * (M.Rm m 1 (Λ + D) / D) := hrew
          _ ≤ (1 / (2 * y)) * (C_N1 * y ^ ((2 : ℕ) : ℝ) * weyl ((2 : ℕ) : ℝ) V n Λ) :=
                mul_le_mul_of_nonneg_left hR1_shifted (by positivity)
          _ = C_N1 / 2 * y * weyl ((2 : ℕ) : ℝ) V n Λ := by rw [hy2]; field_simp
      · have hd3 : 3 ≤ d := by omega
        have hd3_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
        have hg_ge1 : (1 : ℝ) ≤ ((d : ℝ) - 1) / 2 := by linarith
        simp only [C_half, hd2, ↓reduceIte]
        have h3 := (M.damped_riesz_bound m (((d : ℝ) - 1) / 2) Λ hm1 hg_ge1 hΛ_pos).trans
          (binomial_damped_riesz_bound hd hm1 hV ha hM' hg_ge1 hΛ_pos hym_le1)
        have hexp_le1 : exp (-a * (m : ℝ) * y_m +
            C_bin d V a M' (((d : ℝ) - 1) / 2) * (m : ℝ) * ((m : ℝ) / Λ)) ≤ 1 := by
          have hCb_le : C_bin d V a M' (((d : ℝ) - 1) / 2) ≤ C_b :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          have hstep : C_bin d V a M' (((d : ℝ) - 1) / 2) * y_m ≤ a / 2 :=
            le_trans (mul_le_mul hCb_le (hym_le_y.trans hy_le) hym_pos.le hCb_nn) hy₀_Cb
          have hsq : (m : ℝ) / Λ = y_m ^ 2 := (sq_sqrt (div_nonneg hm_pos.le hΛ_pos.le)).symm
          have harg : -a * (m : ℝ) * y_m +
              C_bin d V a M' (((d : ℝ) - 1) / 2) * (m : ℝ) * ((m : ℝ) / Λ) ≤ 0 := by
            rw [hsq]
            have hmul := mul_le_mul_of_nonneg_right hstep (mul_nonneg hm_pos.le hym_pos.le)
            have hrew : C_bin d V a M' (((d : ℝ) - 1) / 2) * y_m * ((m : ℝ) * y_m) =
                C_bin d V a M' (((d : ℝ) - 1) / 2) * (m : ℝ) * y_m ^ 2 := by ring
            have hnn : 0 ≤ a * (m : ℝ) * y_m := by positivity
            linarith
          calc exp (-a * (m : ℝ) * y_m +
                C_bin d V a M' (((d : ℝ) - 1) / 2) * (m : ℝ) * ((m : ℝ) / Λ))
              ≤ exp 0 := exp_le_exp.mpr harg
            _ = 1 := exp_zero
        have hRnn : 0 ≤ rieszCl (d : ℝ) V m (((d : ℝ) - 1) / 2) Λ := by
          unfold rieszCl
          have := L_pos (γ := ((d : ℝ) - 1) / 2) (m := (m : ℝ) * (d : ℝ))
            (by linarith) (by positivity)
          positivity
        have hRm_le : M.Rm m (((d : ℝ) - 1) / 2) Λ ≤
            rieszCl (d : ℝ) V m (((d : ℝ) - 1) / 2) Λ := by
          calc M.Rm m (((d : ℝ) - 1) / 2) Λ
              ≤ exp (-a * (m : ℝ) * y_m +
                  C_bin d V a M' (((d : ℝ) - 1) / 2) * (m : ℝ) * ((m : ℝ) / Λ)) *
                  rieszCl (d : ℝ) V m (((d : ℝ) - 1) / 2) Λ := h3
            _ ≤ 1 * rieszCl (d : ℝ) V m (((d : ℝ) - 1) / 2) Λ :=
                  mul_le_mul_of_nonneg_right hexp_le1 hRnn
            _ = rieszCl (d : ℝ) V m (((d : ℝ) - 1) / 2) Λ := one_mul _
        exact hRm_le.trans (rieszCl_half_div_weyl_le hd3 hn2 hV hΛ_pos)
    -- Step D4: Combine main term + remainder
    have hcomb : M.N n Λ ≤ (exp (-(a / 4) * (m : ℝ) * y) + C_rem * y) * weyl (d : ℝ) V n Λ := by
      have hslice := M.one_factor_slice_HD n Λ hn2 hΛ_pos
      have herr : C_H * (M.Rm m (((d : ℝ) - 1) / 2) Λ + M.N m Λ) ≤
          C_rem * y * weyl (d : ℝ) V n Λ := by
        have hadd := add_le_add hRhalf_bound hN_m_bound
        have hmul := mul_le_mul_of_nonneg_left hadd hCH
        calc C_H * (M.Rm m (((d : ℝ) - 1) / 2) Λ + M.N m Λ)
            ≤ C_H * (C_half * y * weyl (d : ℝ) V n Λ + C_N1 * y * weyl (d : ℝ) V n Λ) := hmul
          _ = C_rem * y * weyl (d : ℝ) V n Λ := by simp only [C_rem]; ring
      calc M.N n Λ
          ≤ L 0 (d : ℝ) * V * M.Rm m ((d : ℝ) / 2) Λ +
              C_H * (M.Rm m (((d : ℝ) - 1) / 2) Λ + M.N m Λ) := hslice
        _ ≤ exp (-(a / 4) * (m : ℝ) * y) * weyl (d : ℝ) V n Λ +
              C_rem * y * weyl (d : ℝ) V n Λ := add_le_add hmain_bound herr
        _ = (exp (-(a / 4) * (m : ℝ) * y) + C_rem * y) * weyl (d : ℝ) V n Λ := by ring
    set s : ℝ := (a / 4) * (m : ℝ) * y
    have hs_nn : 0 ≤ s := by positivity
    have hcoeff_le1 : exp (-s) + C_rem * y ≤ 1 := by
      by_cases hs1 : s ≤ 1
      · have hexp := exp_neg_le_one_sub_half hs_nn hs1
        have hn_ge_high : n_high ≤ n :=
          le_trans (le_trans (le_max_right n_low n_high) (le_max_right 2 _)) hn
        have hm_gt : 8 * C_rem / a ≤ (m : ℝ) := by
          have h1 : 16 * C_rem / a + 2 < (n : ℝ) :=
            lt_of_lt_of_le hn_high (by exact_mod_cast hn_ge_high)
          have h2 : 0 ≤ 8 * C_rem / a := by positivity
          have h3 : 16 * C_rem / a = 2 * (8 * C_rem / a) := by ring
          linarith [hm_eq]
        have hbeat : C_rem * y ≤ s / 2 := by
          simp only [s]
          have h1 : 8 * C_rem ≤ a * (m : ℝ) := by
            rw [mul_comm a]; exact (div_le_iff₀ ha).mp hm_gt
          have h2 := mul_le_mul_of_nonneg_right h1 hy_pos.le
          linarith
        linarith
      · push Not at hs1
        have hexp_lt : exp (-s) ≤ 1 / 2 := by
          have h1 : exp (-s) ≤ exp (-1) := exp_le_exp.mpr (by linarith)
          have h2 : exp (-1) ≤ 1 / 2 := by
            rw [exp_neg]
            have he : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            rw [inv_le_comm₀ (exp_pos 1) (by norm_num)]
            linarith
          exact h1.trans h2
        have hrem_le : C_rem * y ≤ 1 / 2 :=
          le_trans (mul_le_mul_of_nonneg_left hy_le hCrem_nn) hy₀_Crem
        linarith
    have hneg_s : -(a / 4) * (m : ℝ) * y = -s := by simp only [s]; ring
    rw [hneg_s] at hcomb
    calc M.N n Λ ≤ (exp (-s) + C_rem * y) * weyl (d : ℝ) V n Λ := hcomb
      _ ≤ 1 * weyl (d : ℝ) V n Λ := mul_le_mul_of_nonneg_right hcoeff_le1 hw_pos.le
      _ = weyl (d : ℝ) V n Λ := one_mul _

/-! ### Part 5: Theorem A Sufficiency (Neumann) -/

/-- Spectral data for a smooth compact Riemannian manifold `M` with boundary (`d ≥ 2`, volume `V`)
satisfying strict Neumann heat-trace control `cl(t) < Θ(t)`, two-term Riesz comparison `(R)`,
sharp remainder `(H)`, doubling, and Gibbs-tilted Chebyshev control (Theorem A(N)). -/
structure NeumannManifoldData (d : ℕ) (V a_N C_N C_H C_dbl : ℝ) where
  /-- Neumann eigenvalue counting function `N_N(M^n; Λ)`. -/
  N : ℕ → ℝ → ℝ
  /-- Neumann Riesz mean `R_γ^N(M^n; Λ)`. -/
  Rm : ℕ → ℝ → ℝ → ℝ
  /-- Single-factor Neumann heat trace `Θ_N(t)`. -/
  Θ : ℝ → ℝ
  /-- Zero-mode count at `Λ = 0`: `1 ≤ N_N(M^n; 0)`. -/
  N_zero_ge_one : ∀ n, 1 ≤ N n 0
  /-- Monotonicity of `N_N(M^n; ·)`. -/
  N_mono : ∀ n Λ₁ Λ₂, 0 ≤ Λ₁ → Λ₁ ≤ Λ₂ → N n Λ₁ ≤ N n Λ₂
  /-- Continuity of `Θ` on `(0, ∞)`. -/
  Θ_cont : ContinuousOn Θ (Set.Ioi 0)
  /-- Strict global heat-trace inequality `cl(t) < Θ(t)` for all `t > 0`. -/
  Θ_strict : ∀ t, 0 < t → clHeat (d : ℝ) V t < Θ t
  /-- Step N1-N2 exponentially amplified Riesz lower bound from Jensen + translation. -/
  amplified_riesz_lower : ∀ (m : ℕ) (Λ : ℝ), 1 ≤ m → 0 < Λ → 2 * (m : ℝ) * C_N ≤ Λ →
    exp (a_N * (m : ℝ) * √((m : ℝ) / Λ) - C_N * (m : ℝ) * ((m : ℝ) / Λ)) *
      rieszCl (d : ℝ) V m ((d : ℝ) / 2) Λ ≤ Rm m ((d : ℝ) / 2) Λ
  /-- Step N3 one-factor peeling lower bound with `(H)`. -/
  one_factor_slice_HN : ∀ (n : ℕ) (Λ : ℝ), 2 ≤ n → 0 < Λ →
    L 0 (d : ℝ) * V * Rm (n - 1) ((d : ℝ) / 2) Λ -
      C_H * (Rm (n - 1) (((d : ℝ) - 1) / 2) Λ + N (n - 1) Λ) ≤ N n Λ
  /-- Pointwise Riesz splitting bound. -/
  riesz_split : ∀ (m : ℕ) (D Λ : ℝ), 1 ≤ m → 0 < D → 0 < Λ →
    Rm m (((d : ℝ) - 1) / 2) Λ ≤
      D ^ (-(1 / 2 : ℝ)) * Rm m ((d : ℝ) / 2) Λ + D ^ (((d : ℝ) - 1) / 2) * N m Λ
  /-- Markov bound `N(M^m; Λ) ≤ D^(-d/2) R_{d/2}(M^m; Λ + D)`. -/
  markov_half : ∀ (m : ℕ) (D Λ : ℝ), 1 ≤ m → 0 < D → 0 < Λ →
    N m Λ ≤ D ^ (-((d : ℝ) / 2)) * Rm m ((d : ℝ) / 2) (Λ + D)
  /-- Uniform doubling bound at dilation `1 + 1 / n`. -/
  doubling_riesz : ∀ (n : ℕ) (Λ : ℝ), 2 ≤ n → 0 < Λ →
    Rm (n - 1) ((d : ℝ) / 2) (Λ + Λ / (n : ℝ)) ≤ C_dbl * Rm (n - 1) ((d : ℝ) / 2) Λ
  /-- Uniform Gibbs-tilt Chebyshev lower bound on any compact energy density `[x₀, B]`. -/
  gibbs_tilt_chebyshev : ∀ x₀ B, 0 < x₀ → x₀ ≤ B →
    ∃ t_min t_max : ℝ, ∃ n_tilt : ℕ, 0 < t_min ∧ t_min ≤ t_max ∧
      ∀ (n : ℕ) (Λ : ℝ), n_tilt ≤ n → x₀ * (n : ℝ) ≤ Λ → Λ ≤ B * (n : ℝ) →
        ∃ t ∈ Set.Icc t_min t_max,
          (1 / 2 : ℝ) * exp (-3 * t * (n : ℝ) ^ (3 / 4 : ℝ)) *
            (exp (t * (Λ / (n : ℝ))) * Θ t) ^ n ≤ N n Λ

private lemma neumann_very_low_cutoff {d : ℕ} {V B : ℝ}
    (hd : 2 ≤ d) (hV : 0 < V) (hB : 1 ≤ B) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ ≤ B ∧
      exp ((d : ℝ) / 2) * clHeat (d : ℝ) V ((d : ℝ) / (2 * x₀)) < 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set A_low : ℝ := (2 * exp ((d : ℝ) / 2) * V) ^ (2 / (d : ℝ)) + 1
  have hAlow_pos : 0 < A_low := by positivity
  set x₀ : ℝ := min B ((2 * π * (d : ℝ)) / A_low)
  have hx₀_pos : 0 < x₀ := lt_min (by linarith) (by positivity)
  refine ⟨x₀, hx₀_pos, min_le_left _ _, ?_⟩
  unfold clHeat
  have h4pi : 4 * π * ((d : ℝ) / (2 * x₀)) = (2 * π * (d : ℝ)) / x₀ := by field_simp; ring
  have hneg : -(d : ℝ) / 2 = -((d : ℝ) / 2) := by ring
  rw [h4pi, hneg, rpow_neg (by positivity), inv_eq_one_div, div_rpow (by positivity) hx₀_pos.le,
    one_div_div, ← div_rpow hx₀_pos.le (by positivity)]
  have hx_le : x₀ / (2 * π * (d : ℝ)) < 1 / ((2 * exp ((d : ℝ) / 2) * V) ^ (2 / (d : ℝ))) := by
    have h1 : x₀ ≤ (2 * π * (d : ℝ)) / A_low := min_le_right _ _
    have h2 : x₀ / (2 * π * (d : ℝ)) ≤ 1 / A_low := by
      rw [div_le_div_iff₀ (by positivity) hAlow_pos]
      have := (le_div_iff₀ hAlow_pos).mp h1
      linarith
    have h3 : 1 / A_low < 1 / ((2 * exp ((d : ℝ) / 2) * V) ^ (2 / (d : ℝ))) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      simp only [A_low]; linarith
    exact lt_of_le_of_lt h2 h3
  have hpow_lt : (x₀ / (2 * π * (d : ℝ))) ^ ((d : ℝ) / 2) <
      (1 / ((2 * exp ((d : ℝ) / 2) * V) ^ (2 / (d : ℝ)))) ^ ((d : ℝ) / 2) :=
    rpow_lt_rpow (by positivity) hx_le (by positivity)
  have hrhs_eq : (1 / ((2 * exp ((d : ℝ) / 2) * V) ^ (2 / (d : ℝ)))) ^ ((d : ℝ) / 2) =
      1 / (2 * exp ((d : ℝ) / 2) * V) := by
    rw [one_div, inv_rpow (by positivity), ← rpow_mul (by positivity)]
    have hmul : 2 / (d : ℝ) * ((d : ℝ) / 2) = 1 := by field_simp
    rw [hmul, rpow_one, one_div]
  rw [hrhs_eq] at hpow_lt
  have hmul := mul_lt_mul_of_pos_left hpow_lt (show 0 < exp ((d : ℝ) / 2) * V by positivity)
  have hsimp : exp ((d : ℝ) / 2) * V * (1 / (2 * exp ((d : ℝ) / 2) * V)) = 1 / 2 := by field_simp
  linarith

private lemma neumann_high_energy_step {d n : ℕ} {V a_N C_N C_H C_dbl y₀ B Λ : ℝ}
    (M : NeumannManifoldData d V a_N C_N C_H C_dbl)
    (hd : 2 ≤ d) (hn : 2 ≤ n) (hV : 0 < V) (haN : 0 < a_N) (hCN : 0 ≤ C_N)
    (hCH : 0 ≤ C_H) (hCdbl : 0 ≤ C_dbl)
    (hy₀_pos : 0 < y₀) (hB_ge1 : 1 ≤ B) (hB_ge2CN : 2 * C_N ≤ B) (hB_gey : 1 / y₀ ^ 2 ≤ B)
    (hy₀_CN : C_N * y₀ ≤ a_N / 8)
    (hy₀_Cerr : (C_H * (1 + 2 * C_dbl) / (L 0 (d : ℝ) * V)) * y₀ ≤ 1 / 2)
    (hn_high : 16 * (C_H * (1 + 2 * C_dbl) / (L 0 (d : ℝ) * V)) / a_N + 2 < (n : ℝ))
    (hΛ_gt : B * (n : ℝ) < Λ) :
    weyl (d : ℝ) V n Λ < M.N n Λ := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hLd_pos : 0 < L 0 (d : ℝ) := L_pos le_rfl hd_pos.le
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hB_pos : 0 < B := by linarith
  have hΛ_pos : 0 < Λ := lt_trans (mul_pos hB_pos hn_pos) hΛ_gt
  set C_err : ℝ := C_H * (1 + 2 * C_dbl) / (L 0 (d : ℝ) * V)
  have hCerr_nn : 0 ≤ C_err := by positivity
  set m : ℕ := n - 1
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm_eq : (m : ℝ) = (n : ℝ) - 1 := by simp only [m]; rw [Nat.cast_sub hn1, Nat.cast_one]
  have hm_ge_half : (n : ℝ) / 2 ≤ (m : ℝ) := by
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set D : ℝ := Λ / (n : ℝ)
  have hD_ge1 : 1 ≤ D := by
    simp only [D]; rw [le_div_iff₀ hn_pos]; nlinarith
  have hD_pos : 0 < D := by linarith
  set y : ℝ := √((n : ℝ) / Λ)
  have hy_pos : 0 < y := sqrt_pos.mpr (div_pos hn_pos hΛ_pos)
  have hy_eq_D : D ^ (-(1 / 2 : ℝ)) = y := by
    simp only [D, y]
    rw [rpow_neg hD_pos.le, ← sqrt_eq_rpow, sqrt_div hΛ_pos.le, sqrt_div hn_pos.le, inv_div]
  have hy_le : y ≤ y₀ := by
    have hsq : (n : ℝ) / Λ ≤ y₀ ^ 2 := by
      rw [div_le_iff₀ hΛ_pos]
      have h1 : (n : ℝ) / y₀ ^ 2 < Λ := by
        have hstep : (1 / y₀ ^ 2) * (n : ℝ) ≤ B * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hB_gey hn_pos.le
        have hrew : (1 / y₀ ^ 2) * (n : ℝ) = (n : ℝ) / y₀ ^ 2 := by ring
        linarith
      have := (div_lt_iff₀ (sq_pos_of_pos hy₀_pos)).mp h1
      linarith
    calc y = √((n : ℝ) / Λ) := rfl
      _ ≤ √(y₀ ^ 2) := sqrt_le_sqrt hsq
      _ = y₀ := sqrt_sq hy₀_pos.le
  have h2mCN : 2 * (m : ℝ) * C_N ≤ Λ := by
    have h1 : 2 * (m : ℝ) * C_N ≤ B * (n : ℝ) := by
      have : (m : ℝ) ≤ (n : ℝ) := by linarith
      nlinarith
    linarith
  have hamp := M.amplified_riesz_lower m Λ hm1 hΛ_pos h2mCN
  have hRm_nn : 0 ≤ M.Rm m ((d : ℝ) / 2) Λ := by
    have hRnn : 0 ≤ rieszCl (d : ℝ) V m ((d : ℝ) / 2) Λ := by
      unfold rieszCl
      have := L_pos (γ := (d : ℝ) / 2) (m := (m : ℝ) * (d : ℝ)) (by positivity) (by positivity)
      positivity
    exact le_trans (mul_nonneg (exp_pos _).le hRnn) hamp
  have hNm_le : M.N m Λ ≤ D ^ (-((d : ℝ) / 2)) * (C_dbl * M.Rm m ((d : ℝ) / 2) Λ) :=
    (M.markov_half m D Λ hm1 hD_pos hΛ_pos).trans
      (mul_le_mul_of_nonneg_left (M.doubling_riesz n Λ hn hΛ_pos) (rpow_nonneg hD_pos.le _))
  have hD_pow1 : D ^ (((d : ℝ) - 1) / 2) * D ^ (-((d : ℝ) / 2)) = y := by
    rw [← rpow_add hD_pos, show (((d : ℝ) - 1) / 2) + -((d : ℝ) / 2) = -(1 / 2 : ℝ) by ring,
      hy_eq_D]
  have hD_pow2 : D ^ (-((d : ℝ) / 2)) ≤ y := by
    rw [← hy_eq_D]
    exact rpow_le_rpow_of_exponent_le hD_ge1 (by linarith)
  have herr_rel : M.Rm m (((d : ℝ) - 1) / 2) Λ + M.N m Λ ≤
      (1 + 2 * C_dbl) * y * M.Rm m ((d : ℝ) / 2) Λ := by
    have hsplit := M.riesz_split m D Λ hm1 hD_pos hΛ_pos
    rw [hy_eq_D] at hsplit
    have ht1 : D ^ (((d : ℝ) - 1) / 2) * M.N m Λ ≤ y * (C_dbl * M.Rm m ((d : ℝ) / 2) Λ) := by
      calc D ^ (((d : ℝ) - 1) / 2) * M.N m Λ
          ≤ D ^ (((d : ℝ) - 1) / 2) *
              (D ^ (-((d : ℝ) / 2)) * (C_dbl * M.Rm m ((d : ℝ) / 2) Λ)) :=
            mul_le_mul_of_nonneg_left hNm_le (rpow_nonneg hD_pos.le _)
        _ = (D ^ (((d : ℝ) - 1) / 2) * D ^ (-((d : ℝ) / 2))) *
              (C_dbl * M.Rm m ((d : ℝ) / 2) Λ) := by ring
        _ = y * (C_dbl * M.Rm m ((d : ℝ) / 2) Λ) := by rw [hD_pow1]
    have ht2 : M.N m Λ ≤ y * (C_dbl * M.Rm m ((d : ℝ) / 2) Λ) :=
      hNm_le.trans (mul_le_mul_of_nonneg_right hD_pow2 (mul_nonneg hCdbl hRm_nn))
    linarith
  have hslice_rel : (1 - C_err * y) * (L 0 (d : ℝ) * V * M.Rm m ((d : ℝ) / 2) Λ) ≤ M.N n Λ := by
    have h1 := M.one_factor_slice_HN n Λ hn hΛ_pos
    have h2 : C_H * (M.Rm m (((d : ℝ) - 1) / 2) Λ + M.N m Λ) ≤
        C_err * y * (L 0 (d : ℝ) * V * M.Rm m ((d : ℝ) / 2) Λ) := by
      have hm' := mul_le_mul_of_nonneg_left herr_rel hCH
      have hCe : C_err * (L 0 (d : ℝ) * V) = C_H * (1 + 2 * C_dbl) := by
        simp only [C_err]; field_simp
      calc C_H * (M.Rm m (((d : ℝ) - 1) / 2) Λ + M.N m Λ)
          ≤ C_H * ((1 + 2 * C_dbl) * y * M.Rm m ((d : ℝ) / 2) Λ) := hm'
        _ = (C_H * (1 + 2 * C_dbl)) * y * M.Rm m ((d : ℝ) / 2) Λ := by ring
        _ = (C_err * (L 0 (d : ℝ) * V)) * y * M.Rm m ((d : ℝ) / 2) Λ := by rw [← hCe]
        _ = C_err * y * (L 0 (d : ℝ) * V * M.Rm m ((d : ℝ) / 2) Λ) := by ring
    linarith
  set y_m : ℝ := √((m : ℝ) / Λ)
  have hym_le_y : y_m ≤ y := sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hΛ_pos.le)
  have hym_ge : y / 2 ≤ y_m := by
    have h1 : (n : ℝ) / (4 * Λ) ≤ (m : ℝ) / Λ := by
      rw [div_le_div_iff₀ (by positivity) hΛ_pos]; nlinarith
    calc y / 2 = √((n : ℝ) / (4 * Λ)) := by
          simp only [y]
          rw [show (n : ℝ) / (4 * Λ) = ((n : ℝ) / Λ) / 4 by ring, sqrt_div (by positivity)]
          norm_num
      _ ≤ √((m : ℝ) / Λ) := sqrt_le_sqrt h1
  have hCerr_y_le : C_err * y ≤ 1 / 2 :=
    le_trans (mul_le_mul_of_nonneg_left hy_le hCerr_nn) hy₀_Cerr
  have h1sub : exp (-2 * C_err * y) ≤ 1 - C_err * y := by
    simpa [mul_assoc] using exp_neg_two_mul_le_one_sub (by positivity : 0 ≤ C_err * y) hCerr_y_le
  have hexp_pos_arg : 0 < a_N * (m : ℝ) * y_m - C_N * (m : ℝ) * ((m : ℝ) / Λ) - 2 * C_err * y := by
    have hsq : (m : ℝ) / Λ = y_m ^ 2 := (sq_sqrt (div_nonneg hm_pos.le hΛ_pos.le)).symm
    have hCN_ym : C_N * y_m ≤ a_N / 8 :=
      le_trans (mul_le_mul_of_nonneg_left (hym_le_y.trans hy_le) hCN) hy₀_CN
    have hm_gt : 16 * C_err / a_N < (m : ℝ) := by linarith
    have hbeat : 2 * C_err < (a_N / 8) * (m : ℝ) := by
      have h1 := (div_lt_iff₀ haN).mp hm_gt
      linarith
    rw [hsq]
    have h1 : C_N * (m : ℝ) * y_m ^ 2 ≤ (a_N / 8) * (m : ℝ) * y_m := by
      have hym_nn : 0 ≤ y_m := sqrt_nonneg ((m : ℝ) / Λ)
      have := mul_le_mul_of_nonneg_right hCN_ym (mul_nonneg hm_pos.le hym_nn)
      linarith
    have h2 : (a_N / 2) * (m : ℝ) * y ≤ a_N * (m : ℝ) * y_m := by
      have := mul_le_mul_of_nonneg_left hym_ge (mul_nonneg haN.le hm_pos.le)
      linarith
    have h3 : (a_N / 8) * (m : ℝ) * y_m ≤ (a_N / 8) * (m : ℝ) * y := by
      have := mul_le_mul_of_nonneg_left hym_le_y (mul_nonneg (by linarith : 0 ≤ a_N / 8) hm_pos.le)
      linarith
    have h4 : 2 * C_err * y < (a_N / 8) * (m : ℝ) * y :=
      mul_lt_mul_of_pos_right hbeat hy_pos
    linarith
  have hgt1 : 1 < exp (-2 * C_err * y) *
      exp (a_N * (m : ℝ) * y_m - C_N * (m : ℝ) * ((m : ℝ) / Λ)) := by
    rw [← exp_add, ← exp_zero]
    exact exp_lt_exp.mpr (by linarith)
  have hw_pos : 0 < weyl (d : ℝ) V n Λ := weyl_pos hd_pos.le hV n hΛ_pos
  have hmain_ge : exp (a_N * (m : ℝ) * y_m - C_N * (m : ℝ) * ((m : ℝ) / Λ)) *
      weyl (d : ℝ) V n Λ ≤ L 0 (d : ℝ) * V * M.Rm m ((d : ℝ) / 2) Λ := by
    rw [← rieszCl_main_tele hn1]
    have := mul_le_mul_of_nonneg_left hamp (mul_nonneg hLd_pos.le hV.le)
    linarith
  calc weyl (d : ℝ) V n Λ
      = 1 * weyl (d : ℝ) V n Λ := (one_mul _).symm
    _ < (exp (-2 * C_err * y) *
          exp (a_N * (m : ℝ) * y_m - C_N * (m : ℝ) * ((m : ℝ) / Λ))) *
          weyl (d : ℝ) V n Λ := mul_lt_mul_of_pos_right hgt1 hw_pos
    _ = exp (-2 * C_err * y) *
          (exp (a_N * (m : ℝ) * y_m - C_N * (m : ℝ) * ((m : ℝ) / Λ)) *
            weyl (d : ℝ) V n Λ) := by ring
    _ ≤ (1 - C_err * y) * (L 0 (d : ℝ) * V * M.Rm m ((d : ℝ) / 2) Λ) :=
          mul_le_mul h1sub hmain_ge (by positivity) (by linarith)
    _ ≤ M.N n Λ := hslice_rel

/-- **Theorem A (Neumann Sufficiency)**:
For any `M` (`d ≥ 2`, `V > 0`) satisfying `NeumannManifoldData`, there exists `n₀ ≥ 2`
such that strict Neumann Polya `W(M^n; Λ) < N_N(M^n; Λ)` holds for ALL `n ≥ n₀` and ALL `Λ ≥ 0`. -/
theorem curved_tensor_power_sufficiency_neumann {d : ℕ} {V a_N C_N C_H C_dbl : ℝ}
    (M : NeumannManifoldData d V a_N C_N C_H C_dbl)
    (hd : 2 ≤ d) (hV : 0 < V) (haN : 0 < a_N) (hCN : 0 ≤ C_N) (hCH : 0 ≤ C_H) (hCdbl : 0 ≤ C_dbl) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ Λ : ℝ, 0 ≤ Λ →
      weyl (d : ℝ) V n Λ < M.N n Λ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hLd_pos : 0 < L 0 (d : ℝ) := L_pos le_rfl hd_pos.le
  set C_err : ℝ := C_H * (1 + 2 * C_dbl) / (L 0 (d : ℝ) * V)
  have hCerr_nn : 0 ≤ C_err := by positivity
  set y₀ : ℝ := min 1 (min (a_N / (8 * (C_N + 1))) (1 / (2 * (C_err + 1))))
  have hy₀_pos : 0 < y₀ := by
    simp only [y₀, lt_min_iff]
    exact ⟨by norm_num, by positivity, by positivity⟩
  have hy₀_CN : C_N * y₀ ≤ a_N / 8 := by
    have h1 : y₀ ≤ a_N / (8 * (C_N + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : (C_N + 1) * y₀ ≤ a_N / 8 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (C_N + 1))).mp h1
      linarith
    nlinarith
  have hy₀_Cerr : C_err * y₀ ≤ 1 / 2 := by
    have h1 : y₀ ≤ 1 / (2 * (C_err + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 : (C_err + 1) * y₀ ≤ 1 / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C_err + 1))).mp h1
      linarith
    nlinarith
  set B : ℝ := max (max 1 (2 * C_N)) (1 / y₀ ^ 2)
  have hB_ge1 : 1 ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
  have hB_ge2CN : 2 * C_N ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
  have hB_gey : 1 / y₀ ^ 2 ≤ B := le_max_right _ _
  obtain ⟨x₀, hx₀_pos, hx₀_leB, hx₀_bound⟩ := neumann_very_low_cutoff hd hV hB_ge1
  obtain ⟨t_min, t_max, n_tilt, ht_min, ht_le, htilt⟩ := M.gibbs_tilt_chebyshev x₀ B hx₀_pos hx₀_leB
  obtain ⟨ε, hε_pos, hε_gap⟩ :=
    exists_uniform_heat_ratio_gt_one hV ht_min ht_le M.Θ_cont M.Θ_strict
  obtain ⟨n_mid, _, hn_mid⟩ :=
    exists_nat_two_exp_rpow_lt_pow hε_pos (K := 3 * t_max) (by linarith)
  obtain ⟨n_high, hn_high⟩ := exists_nat_gt (16 * C_err / a_N + 2)
  set n₀ : ℕ := max 2 (max (max n_tilt n_mid) n_high)
  refine ⟨n₀, le_max_left _ _, fun n hn Λ hΛ => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  by_cases hvery_low : Λ ≤ x₀ * (n : ℝ)
  · -- Step N5: Very low energy `0 ≤ Λ ≤ x₀ * n`
    set t₀ : ℝ := (d : ℝ) / (2 * x₀)
    have ht₀_pos : 0 < t₀ := by positivity
    have hmono : weyl (d : ℝ) V n Λ ≤ weyl (d : ℝ) V n (x₀ * (n : ℝ)) :=
      weyl_mono hd_pos.le hV.le n hΛ hvery_low
    have hlap := weyl_le_exp_mul_clHeat hd_pos.le hV n ht₀_pos (by positivity : 0 ≤ x₀ * (n : ℝ))
    have hexp_eq : exp (t₀ * (x₀ * (n : ℝ))) * (clHeat (d : ℝ) V t₀) ^ n =
        (exp ((d : ℝ) / 2) * clHeat (d : ℝ) V t₀) ^ n := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; simp only [t₀]; field_simp
    rw [hexp_eq] at hlap
    have hlt1 : (exp ((d : ℝ) / 2) * clHeat (d : ℝ) V t₀) ^ n < 1 :=
      pow_lt_one₀ (mul_nonneg (exp_pos _).le (clHeat_pos hV ht₀_pos).le) hx₀_bound (by omega)
    have hN_ge1 : 1 ≤ M.N n Λ := le_trans (M.N_zero_ge_one n) (M.N_mono n 0 Λ le_rfl hΛ)
    linarith
  · push Not at hvery_low
    by_cases hmid : Λ ≤ B * (n : ℝ)
    · -- Step N4: Intermediate energy `x₀ * n < Λ ≤ B * n`
      have hn_ge_tilt : n_tilt ≤ n :=
        le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right 2 _) hn))
      have hn_ge_mid : n_mid ≤ n :=
        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right 2 _) hn))
      obtain ⟨t, ht_mem, ht_lower⟩ := htilt n Λ hn_ge_tilt hvery_low.le hmid
      have ht_pos : 0 < t := lt_of_lt_of_le ht_min ht_mem.1
      have hgap := hε_gap t ht_mem
      have hlap := weyl_le_exp_mul_clHeat hd_pos.le hV n ht_pos hΛ
      have hmid_lt := hn_mid n hn_ge_mid
      have ht_exp_le : exp (3 * t * (n : ℝ) ^ (3 / 4 : ℝ)) ≤
          exp (3 * t_max * (n : ℝ) ^ (3 / 4 : ℝ)) := by
        apply exp_le_exp.mpr
        have h1 : 0 ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by positivity
        nlinarith [ht_mem.2]
      have hratio_gt : 1 < (1 / 2 : ℝ) * exp (-3 * t * (n : ℝ) ^ (3 / 4 : ℝ)) * (1 + ε) ^ n := by
        have hlt : 2 * exp (3 * t * (n : ℝ) ^ (3 / 4 : ℝ)) < (1 + ε) ^ n :=
          lt_of_le_of_lt (by linarith) hmid_lt
        have hinv : (1 / 2 : ℝ) * exp (-3 * t * (n : ℝ) ^ (3 / 4 : ℝ)) *
            (2 * exp (3 * t * (n : ℝ) ^ (3 / 4 : ℝ))) = 1 := by
          rw [show (1 / 2 : ℝ) * exp (-3 * t * (n : ℝ) ^ (3 / 4 : ℝ)) *
              (2 * exp (3 * t * (n : ℝ) ^ (3 / 4 : ℝ))) =
              exp (-3 * t * (n : ℝ) ^ (3 / 4 : ℝ)) * exp (3 * t * (n : ℝ) ^ (3 / 4 : ℝ)) by ring,
            ← exp_add, show -3 * t * (n : ℝ) ^ (3 / 4 : ℝ) + 3 * t * (n : ℝ) ^ (3 / 4 : ℝ) = 0 by ring,
            exp_zero]
        calc (1 : ℝ) = (1 / 2 : ℝ) * exp (-3 * t * (n : ℝ) ^ (3 / 4 : ℝ)) *
                (2 * exp (3 * t * (n : ℝ) ^ (3 / 4 : ℝ))) := hinv.symm
          _ < (1 / 2 : ℝ) * exp (-3 * t * (n : ℝ) ^ (3 / 4 : ℝ)) * (1 + ε) ^ n :=
                mul_lt_mul_of_pos_left hlt (by positivity)
      have hcl_exp : exp (t * Λ) * (clHeat (d : ℝ) V t) ^ n =
          (exp (t * (Λ / (n : ℝ))) * clHeat (d : ℝ) V t) ^ n := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2; field_simp
      have hbase_pos : 0 < (exp (t * (Λ / (n : ℝ))) * clHeat (d : ℝ) V t) ^ n :=
        pow_pos (mul_pos (exp_pos _) (clHeat_pos hV ht_pos)) n
      have hΘ_pow : (1 + ε) ^ n * (exp (t * (Λ / (n : ℝ))) * clHeat (d : ℝ) V t) ^ n ≤
          (exp (t * (Λ / (n : ℝ))) * M.Θ t) ^ n := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (mul_nonneg (by positivity)
          (mul_nonneg (exp_pos (t * (Λ / (n : ℝ)))).le (clHeat_pos hV ht_pos).le)) ?_ n
        have := mul_le_mul_of_nonneg_left hgap (exp_pos (t * (Λ / (n : ℝ)))).le
        linarith
      calc weyl (d : ℝ) V n Λ
          ≤ exp (t * Λ) * (clHeat (d : ℝ) V t) ^ n := hlap
        _ = 1 * (exp (t * (Λ / (n : ℝ))) * clHeat (d : ℝ) V t) ^ n := by rw [hcl_exp, one_mul]
        _ < ((1 / 2 : ℝ) * exp (-3 * t * (n : ℝ) ^ (3 / 4 : ℝ)) * (1 + ε) ^ n) *
              (exp (t * (Λ / (n : ℝ))) * clHeat (d : ℝ) V t) ^ n :=
              mul_lt_mul_of_pos_right hratio_gt hbase_pos
        _ = (1 / 2 : ℝ) * exp (-3 * t * (n : ℝ) ^ (3 / 4 : ℝ)) *
              ((1 + ε) ^ n * (exp (t * (Λ / (n : ℝ))) * clHeat (d : ℝ) V t) ^ n) := by ring
        _ ≤ (1 / 2 : ℝ) * exp (-3 * t * (n : ℝ) ^ (3 / 4 : ℝ)) *
              (exp (t * (Λ / (n : ℝ))) * M.Θ t) ^ n :=
              mul_le_mul_of_nonneg_left hΘ_pow (by positivity)
        _ ≤ M.N n Λ := ht_lower
    · -- Step N3: High energy `B * n < Λ`
      push Not at hmid
      have hn_ge_high : n_high ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right 2 _) hn)
      have hn_gt : 16 * C_err / a_N + 2 < (n : ℝ) :=
        lt_of_lt_of_le hn_high (by exact_mod_cast hn_ge_high)
      exact neumann_high_energy_step M hd hn2 hV haN hCN hCH hCdbl hy₀_pos hB_ge1 hB_ge2CN hB_gey
        hy₀_CN hy₀_Cerr hn_gt hmid

/-! ### Part 6: Upward Closure Lemma -/

/-- **Upward Closure Lemma (Dirichlet)**:
If Dirichlet Polya holds at power `n` (`N n Λ ≤ W(M^n; Λ)`) and the single factor satisfies
the Riesz bound at order `g = n d / 2`, then slicing `N_{n+1}(Λ) ≤ L_{0, nd} V^n R_{nd/2}(M; Λ)`
immediately gives Dirichlet Polya at power `n + 1`. -/
theorem upward_closure_dirichlet {d : ℕ} {V : ℝ} {n : ℕ}
    (hd : 0 ≤ (d : ℝ)) (hV : 0 ≤ V) {N_next R_single : ℝ → ℝ}
    (hslice : ∀ Λ, 0 ≤ Λ →
      N_next Λ ≤ L 0 ((n : ℝ) * (d : ℝ)) * V ^ n * R_single Λ)
    (hRiesz : ∀ Λ, 0 ≤ Λ →
      R_single Λ ≤ rieszCl (d : ℝ) V 1 ((n : ℝ) * (d : ℝ) / 2) Λ) :
    ∀ Λ, 0 ≤ Λ → N_next Λ ≤ weyl (d : ℝ) V (n + 1) Λ := by
  intro Λ hΛ
  have h1 := hslice Λ hΛ
  have h2 := hRiesz Λ hΛ
  have hcoeff_nn : 0 ≤ L 0 ((n : ℝ) * (d : ℝ)) * V ^ n :=
    mul_nonneg (L_pos le_rfl (by positivity)).le (pow_nonneg hV n)
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 hcoeff_nn).trans ?_)
  unfold rieszCl weyl
  have hL := L_mixed_product (d := (d : ℝ)) (m := (d : ℝ)) hd n
  have hcast : ((n + 1 : ℕ) : ℝ) * (d : ℝ) = (n : ℝ) * (d : ℝ) + (d : ℝ) := by
    push_cast; ring
  have hexp : (n : ℝ) * (d : ℝ) / 2 + 1 * (d : ℝ) / 2 = ((n + 1 : ℕ) : ℝ) * (d : ℝ) / 2 := by
    rw [hcast]; ring
  rw [Nat.cast_one, pow_one, hexp, hcast]
  have hpow : V ^ n * V = V ^ (n + 1) := by rw [pow_succ]
  calc L 0 ((n : ℝ) * (d : ℝ)) * V ^ n *
          (L ((n : ℝ) * (d : ℝ) / 2) (1 * (d : ℝ)) * V * Λ ^ (((n : ℝ) * (d : ℝ) + (d : ℝ)) / 2))
      = (L 0 ((n : ℝ) * (d : ℝ)) * L ((n : ℝ) * (d : ℝ) / 2) (d : ℝ)) * (V ^ n * V) *
          Λ ^ (((n : ℝ) * (d : ℝ) + (d : ℝ)) / 2) := by rw [one_mul]; ring
    _ = L 0 ((n : ℝ) * (d : ℝ) + (d : ℝ)) * V ^ (n + 1) *
          Λ ^ (((n : ℝ) * (d : ℝ) + (d : ℝ)) / 2) := by rw [hL, hpow]
    _ ≤ L 0 ((n : ℝ) * (d : ℝ) + (d : ℝ)) * V ^ (n + 1) *
          Λ ^ (((n : ℝ) * (d : ℝ) + (d : ℝ)) / 2) := le_rfl

end CurvedTensorPowerPolya
