module

public import CurvedTensorPowerPolya.HemisphereCertificates

@[expose] public section

/-!
# Sharp Dirichlet Polya Classification for Tensor Powers of Unit Round Hemispheres `(S^d_+)^n`

This module establishes the complete, sharp threshold table for Dirichlet Polya on
`(S^d_+)^n` across ALL dimensions `d ≥ 2` and ALL tensor powers `n ≥ 1`:
- `d = 2`: holds for all `n ≥ 1` (`n_0 = 1`)
- `d = 3`: fails for `n = 1`, holds for all `n ≥ 2` (`n_0 = 2`)
- `d = 4`: fails for `n = 1`, holds for all `n ≥ 2` (`n_0 = 2`)
- `d = 5`: fails for `n = 1, 2`, holds for all `n ≥ 3` (`n_0 = 3`)
- `d = 6`: fails for all `1 ≤ n ≤ 10`, holds for all `n ≥ 11` (`n_0 = 11`)
- `d ≥ 7`: fails for EVERY `n ≥ 1` (`n_0 = none`), proved both by strict heat-trace
  violation at `t = 1/2` (killing all powers via Theorem A necessity) and by the
  explicit concrete witness `hemiWeyl d n (n * d) < hemiCount d n (n * d)`.
-/

namespace CurvedTensorPowerPolya

open Real Finset

/-! ### Part 1: Rational Beta-Integral and Tail-Reduction Helpers -/

private lemma Gamma_add_nat_succ {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Gamma (a + (k : ℝ) + 1) = (∏ j ∈ Finset.range (k + 1), (a + (j : ℝ))) * Gamma a := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero, zero_add, Finset.range_one, Finset.prod_singleton]
    exact Gamma_add_one ha.ne'
  | succ m ih =>
    rw [Finset.prod_range_succ]
    have hpos : 0 < a + (m : ℝ) + 1 := by positivity
    have hrew : a + ((m + 1 : ℕ) : ℝ) + 1 = (a + (m : ℝ) + 1) + 1 := by push_cast; ring
    rw [hrew, Gamma_add_one hpos.ne', ih]
    have hcast : a + ((m + 1 : ℕ) : ℝ) = a + (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]; ring

private lemma betaI_nat (p k : ℕ) :
    betaI p (k : ℝ) =
      (1 / 2 : ℝ) * (Nat.factorial k : ℝ) /
        ∏ j ∈ Finset.range (k + 1), (((p : ℝ) + 1) / 2 + (j : ℝ)) := by
  unfold betaI
  have ha : (0 : ℝ) < ((p : ℝ) + 1) / 2 := by positivity
  have hG_num : Gamma ((k : ℝ) + 1) = (Nat.factorial k : ℝ) := Gamma_nat_eq_factorial k
  have hG_den : Gamma (((p : ℝ) + 1) / 2 + (k : ℝ) + 1) =
      (∏ j ∈ Finset.range (k + 1), (((p : ℝ) + 1) / 2 + (j : ℝ))) * Gamma (((p : ℝ) + 1) / 2) :=
    Gamma_add_nat_succ ha k
  have hGne : Gamma (((p : ℝ) + 1) / 2) ≠ 0 := (Gamma_pos_of_pos ha).ne'
  rw [← add_assoc, hG_num, hG_den]
  field_simp

private lemma betaI_nat_double (p k : ℕ) :
    betaI p (k : ℝ) =
      (2 : ℝ) ^ k * (Nat.factorial k : ℝ) /
        ((∏ j ∈ Finset.range (k + 1), (p + 1 + 2 * j) : ℕ) : ℝ) := by
  rw [betaI_nat]
  have hprod : ∏ j ∈ Finset.range (k + 1), (((p : ℝ) + 1) / 2 + (j : ℝ)) =
      ((∏ j ∈ Finset.range (k + 1), (p + 1 + 2 * j) : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by
    have hterm : ∏ j ∈ Finset.range (k + 1), (((p : ℝ) + 1) / 2 + (j : ℝ)) =
        ∏ j ∈ Finset.range (k + 1), (((p + 1 + 2 * j : ℕ) : ℝ) / 2) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      push_cast; ring
    rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, Nat.cast_prod]
  rw [hprod, pow_succ]
  have h2ne : (2 : ℝ) ^ k * 2 ≠ 0 := by positivity
  field_simp

private lemma betaM_le_of_sq_le {p gn : ℕ} {q : ℝ}
    (hp : 1 ≤ p) (hgn : 1 ≤ gn) (hq : 0 ≤ q)
    (hsq : ((p : ℝ) / ((p : ℝ) + (gn : ℝ))) ^ p * ((gn : ℝ) / ((p : ℝ) + (gn : ℝ))) ^ gn ≤ q ^ 2) :
    betaM p ((gn : ℝ) / 2) ≤ q := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hgn_pos : (0 : ℝ) < (gn : ℝ) := by exact_mod_cast hgn
  have hden_pos : (0 : ℝ) < (p : ℝ) + (gn : ℝ) := by linarith
  have hbm_nn : 0 ≤ betaM p ((gn : ℝ) / 2) := by
    unfold betaM
    have h2g : 2 * ((gn : ℝ) / 2) = (gn : ℝ) := by ring
    rw [h2g]
    exact mul_nonneg (rpow_nonneg (by positivity) _) (rpow_nonneg (by positivity) _)
  have hbm_sq : (betaM p ((gn : ℝ) / 2)) ^ 2 =
      ((p : ℝ) / ((p : ℝ) + (gn : ℝ))) ^ p * ((gn : ℝ) / ((p : ℝ) + (gn : ℝ))) ^ gn := by
    unfold betaM
    have h2g : 2 * ((gn : ℝ) / 2) = (gn : ℝ) := by ring
    rw [h2g, mul_pow, ← rpow_natCast _ 2, ← rpow_natCast _ 2,
      ← rpow_mul (by positivity), ← rpow_mul (by positivity)]
    have he1 : (p : ℝ) / 2 * (2 : ℕ) = (p : ℕ) := by norm_num
    have he2 : (gn : ℝ) / 2 * (2 : ℕ) = (gn : ℕ) := by norm_num
    rw [he1, he2, rpow_natCast, rpow_natCast]
  nlinarith [sq_nonneg (betaM p ((gn : ℝ) / 2) - q)]

/-- Unified one-factor tail reduction: if `hemiCount d n u ≤ hemiWeyl d n (u + a)` for all `u ≥ 0`
and the analytic tail sum with exponent `g = n * d / 2` is bounded by `rieszCl d |S^d_+| 1 g (Λ + s)`,
then `hemiCount d (n + 1) Λ ≤ hemiWeyl d (n + 1) (Λ + s)`. -/
theorem hemiCount_succ_le_of_tail {d n : ℕ} {a s Λ : ℝ}
    (hd : 1 ≤ d) (_hn : 1 ≤ n) (_ha : 0 ≤ a) (_hs : 0 ≤ s) (hΛ : 0 ≤ Λ)
    (hprev : ∀ u : ℝ, 0 ≤ u → hemiCount d n u ≤ hemiWeyl d n (u + a))
    (htail : ∑ l ∈ Finset.Icc 1 (Nat.sqrt ⌊Λ⌋₊),
      (if (hemiEig d l : ℝ) ≤ Λ then
        (hemiMult d l : ℝ) * (Λ + a - (hemiEig d l : ℝ)) ^ ((n : ℝ) * (d : ℝ) / 2)
      else 0) ≤
      rieszCl (d : ℝ) (hemisphereVol d) 1 ((n : ℝ) * (d : ℝ) / 2) (Λ + s)) :
    hemiCount d (n + 1) Λ ≤ hemiWeyl d (n + 1) (Λ + s) := by
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hV_pos : 0 < hemisphereVol d := hemisphereVol_pos d
  unfold hemiCount
  simp only [not_lt.mpr hΛ, ↓reduceIte]
  rw [hemiCountNat_succ_eq_sum_sqrt hd, Nat.cast_sum]
  set C : ℝ := L 0 ((n : ℝ) * (d : ℝ)) * (hemisphereVol d) ^ n
  have hC_nn : 0 ≤ C := mul_nonneg (L_pos le_rfl (by positivity)).le (pow_nonneg hV_pos.le n)
  have hsum_le : ∑ l ∈ Finset.Icc 1 (Nat.sqrt ⌊Λ⌋₊),
        ((if hemiEig d l ≤ ⌊Λ⌋₊ then hemiMult d l * hemiCountNat d n (⌊Λ⌋₊ - hemiEig d l) else 0 : ℕ) : ℝ) ≤
      C * ∑ l ∈ Finset.Icc 1 (Nat.sqrt ⌊Λ⌋₊),
        (if (hemiEig d l : ℝ) ≤ Λ then
          (hemiMult d l : ℝ) * (Λ + a - (hemiEig d l : ℝ)) ^ ((n : ℝ) * (d : ℝ) / 2)
        else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hfl_le : (⌊Λ⌋₊ : ℝ) ≤ Λ := Nat.floor_le hΛ
    by_cases hle : hemiEig d l ≤ ⌊Λ⌋₊
    · have hle_r : (hemiEig d l : ℝ) ≤ Λ := le_trans (by exact_mod_cast hle) hfl_le
      simp only [hle, hle_r, ↓reduceIte, Nat.cast_mul]
      have h1 := hprev ((⌊Λ⌋₊ - hemiEig d l : ℕ) : ℝ) (Nat.cast_nonneg _)
      unfold hemiCount at h1
      simp only [not_lt.mpr (Nat.cast_nonneg _), ↓reduceIte, Nat.floor_natCast] at h1
      have hsub_le : ((⌊Λ⌋₊ - hemiEig d l : ℕ) : ℝ) + a ≤ Λ + a - (hemiEig d l : ℝ) := by
        rw [Nat.cast_sub hle]; linarith
      have hw_mono : hemiWeyl d n (((⌊Λ⌋₊ - hemiEig d l : ℕ) : ℝ) + a) ≤
          hemiWeyl d n (Λ + a - (hemiEig d l : ℝ)) :=
        weyl_mono hd_nn hV_pos.le n (by positivity) hsub_le
      have hterm := le_trans h1 hw_mono
      unfold hemiWeyl weyl at hterm
      calc (hemiMult d l : ℝ) * (hemiCountNat d n (⌊Λ⌋₊ - hemiEig d l) : ℝ)
          ≤ (hemiMult d l : ℝ) * (C * (Λ + a - (hemiEig d l : ℝ)) ^ ((n : ℝ) * (d : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg _)
        _ = C * ((hemiMult d l : ℝ) * (Λ + a - (hemiEig d l : ℝ)) ^ ((n : ℝ) * (d : ℝ) / 2)) := by ring
    · simp only [hle, ↓reduceIte, Nat.cast_zero]
      split_ifs with hle_r
      · exact mul_nonneg hC_nn (mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg (by linarith) _))
      · exact mul_nonneg hC_nn le_rfl
  have hprod_eq : C * rieszCl (d : ℝ) (hemisphereVol d) 1 ((n : ℝ) * (d : ℝ) / 2) (Λ + s) =
      hemiWeyl d (n + 1) (Λ + s) := by
    unfold rieszCl hemiWeyl weyl
    simp only [C, pow_one]
    have hL := L_mixed_product (d := (d : ℝ)) (m := (d : ℝ)) hd_nn n
    have hrew1 : (n : ℝ) * (d : ℝ) + (d : ℝ) = ((n + 1 : ℕ) : ℝ) * (d : ℝ) := by push_cast; ring
    have hrew2 : (n : ℝ) * (d : ℝ) / 2 + (d : ℝ) / 2 = ((n + 1 : ℕ) : ℝ) * (d : ℝ) / 2 := by
      push_cast; ring
    rw [hrew1] at hL
    rw [Nat.cast_one, one_mul, hrew2, pow_succ]
    calc L 0 ((n : ℝ) * (d : ℝ)) * hemisphereVol d ^ n *
            (L ((n : ℝ) * (d : ℝ) / 2) (d : ℝ) * hemisphereVol d *
              (Λ + s) ^ (((n + 1 : ℕ) : ℝ) * (d : ℝ) / 2))
        = (L 0 ((n : ℝ) * (d : ℝ)) * L ((n : ℝ) * (d : ℝ) / 2) (d : ℝ)) *
            (hemisphereVol d ^ n * hemisphereVol d) *
            (Λ + s) ^ (((n + 1 : ℕ) : ℝ) * (d : ℝ) / 2) := by ring
      _ = L 0 (((n + 1 : ℕ) : ℝ) * (d : ℝ)) * (hemisphereVol d ^ n * hemisphereVol d) *
            (Λ + s) ^ (((n + 1 : ℕ) : ℝ) * (d : ℝ) / 2) := by rw [hL]
  exact hsum_le.trans ((mul_le_mul_of_nonneg_left htail hC_nn).trans hprod_eq.le)

/-! ### Part 2: Exact Failure Witnesses (`d = 3..6` below threshold, AND ALL `d ≥ 7, n ≥ 1`) -/

/-- For EVERY `d ≥ 3` and EVERY `l ≥ 1`, the single hemisphere `S^d_+` (`n = 1`) strictly
violates Dirichlet Polya at eigenvalue `λ_l = l (l + d - 1)`. -/
theorem hemi_fails_n1_ge3 {d l : ℕ} (hd : 3 ≤ d) (hl : 1 ≤ l) :
    hemiWeyl d 1 (hemiEig d l : ℝ) < hemiCount d 1 (hemiEig d l : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  unfold hemiCount
  simp only [not_lt.mpr (Nat.cast_nonneg _), ↓reduceIte, Nat.floor_natCast,
    hemiCountNat_one_at_eig hd1]
  rw [hemiWeyl_one_eq]
  have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
  rw [div_lt_iff₀ hfac_pos]
  set E : ℝ := (hemiEig d l : ℝ)
  have hE_pos : 0 < E := by
    simp only [E, hemiEig]
    have hpos_n : 0 < l * (l + d - 1) := Nat.mul_pos hl (by omega)
    exact_mod_cast hpos_n
  have hE_eq : E = ((l * (l + d - 1) : ℕ) : ℝ) := rfl
  -- Compare squares: `E^d < (choose(l + d - 1, d) * d!)^2`
  have hsq_lt : E ^ d < ((Nat.choose (l + d - 1) d : ℝ) * (Nat.factorial d : ℝ)) ^ 2 := by
    have hcast : ((Nat.choose (l + d - 1) d : ℝ) * (Nat.factorial d : ℝ)) ^ 2 =
        ((Nat.choose (l + d - 1) d * Nat.factorial d : ℕ) : ℝ) ^ 2 := by push_cast; rfl
    rw [hcast, choose_mul_factorial_sq_eq_prod hd1 l]
    have hconst : E ^ d = ∏ _i ∈ Finset.range d, E := by simp [Finset.prod_const]
    rw [hconst]
    have h1mem : 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
    rw [← Finset.mul_prod_erase (Finset.range d) _ h1mem,
      ← Finset.mul_prod_erase (Finset.range d) _ h1mem]
    have h1_lt : E < ((l * (l + d - 1) : ℕ) : ℝ) + (1 : ℝ) * ((d - 1 - 1 : ℕ) : ℝ) := by
      rw [← hE_eq]
      have hpos1 : (0 : ℝ) < ((d - 1 - 1 : ℕ) : ℝ) := by
        have : 0 < d - 1 - 1 := by omega
        exact_mod_cast this
      linarith
    have hrest_le : ∏ _i ∈ (Finset.range d).erase 1, E ≤
        ∏ i ∈ (Finset.range d).erase 1,
          (((l * (l + d - 1) : ℕ) : ℝ) + (i : ℝ) * ((d - 1 - i : ℕ) : ℝ)) := by
      have hmono : ∀ s : Finset ℕ, ∏ _i ∈ s, E ≤
          ∏ i ∈ s, (((l * (l + d - 1) : ℕ) : ℝ) + (i : ℝ) * ((d - 1 - i : ℕ) : ℝ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have hterm : E ≤ ((l * (l + d - 1) : ℕ) : ℝ) + (a : ℝ) * ((d - 1 - a : ℕ) : ℝ) := by
            rw [← hE_eq]; exact le_add_of_nonneg_right (by positivity)
          exact mul_le_mul hterm ih (Finset.prod_nonneg fun _ _ => hE_pos.le) (le_trans hE_pos.le hterm)
      exact hmono _
    have hrest_pos : 0 < ∏ _i ∈ (Finset.range d).erase 1, E :=
      Finset.prod_pos fun _ _ => hE_pos
    have h1_nn : 0 ≤ ((l * (l + d - 1) : ℕ) : ℝ) + (1 : ℝ) * ((d - 1 - 1 : ℕ) : ℝ) :=
      le_trans hE_pos.le h1_lt.le
    have hstep1 : E * (∏ _i ∈ (Finset.range d).erase 1, E) <
        (((l * (l + d - 1) : ℕ) : ℝ) + (1 : ℝ) * ((d - 1 - 1 : ℕ) : ℝ)) *
          (∏ _i ∈ (Finset.range d).erase 1, E) :=
      mul_lt_mul_of_pos_right h1_lt hrest_pos
    have hstep2 : (((l * (l + d - 1) : ℕ) : ℝ) + (1 : ℝ) * ((d - 1 - 1 : ℕ) : ℝ)) *
          (∏ _i ∈ (Finset.range d).erase 1, E) ≤
        (((l * (l + d - 1) : ℕ) : ℝ) + (1 : ℝ) * ((d - 1 - 1 : ℕ) : ℝ)) *
          (∏ i ∈ (Finset.range d).erase 1,
            (((l * (l + d - 1) : ℕ) : ℝ) + (i : ℝ) * ((d - 1 - i : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left hrest_le h1_nn
    have hcast1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
    rw [hcast1]
    exact lt_of_lt_of_le hstep1 hstep2
  have hEd : (E ^ ((d : ℝ) / 2)) ^ 2 = E ^ d := by
    rw [← rpow_natCast _ 2, ← rpow_mul hE_pos.le]
    have : (d : ℝ) / 2 * (2 : ℕ) = (d : ℕ) := by norm_num
    rw [this, rpow_natCast]
  have hnn1 : 0 ≤ E ^ ((d : ℝ) / 2) := rpow_nonneg hE_pos.le _
  have hnn2 : 0 ≤ (Nat.choose (l + d - 1) d : ℝ) * (Nat.factorial d : ℝ) := by positivity
  nlinarith [sq_nonneg ((Nat.choose (l + d - 1) d : ℝ) * (Nat.factorial d : ℝ) - E ^ ((d : ℝ) / 2))]

theorem hemi_d3_n1_fails : hemiWeyl 3 1 3 < hemiCount 3 1 3 := by
  simpa [hemiEig] using hemi_fails_n1_ge3 (d := 3) (l := 1) (by omega) le_rfl

theorem hemi_d4_n1_fails : hemiWeyl 4 1 4 < hemiCount 4 1 4 := by
  simpa [hemiEig] using hemi_fails_n1_ge3 (d := 4) (l := 1) (by omega) le_rfl

theorem hemi_d5_n1_fails : hemiWeyl 5 1 5 < hemiCount 5 1 5 := by
  simpa [hemiEig] using hemi_fails_n1_ge3 (d := 5) (l := 1) (by omega) le_rfl

theorem hemi_d6_n1_fails : hemiWeyl 6 1 6 < hemiCount 6 1 6 := by
  simpa [hemiEig] using hemi_fails_n1_ge3 (d := 6) (l := 1) (by omega) le_rfl

/-- Explicit failure witness for `(S^5_+)^2` at the ground state `Λ = 10`. -/
theorem hemi_d5_n2_fails : hemiWeyl 5 2 10 < hemiCount 5 2 10 := by
  rw [hemiWeyl_d5_n2 (by norm_num)]
  unfold hemiCount
  simp only [not_lt.mpr (by norm_num : (0 : ℝ) ≤ 10), ↓reduceIte]
  have hfl : ⌊(10 : ℝ)⌋₊ = 10 := by norm_num
  rw [hfl]
  have h1 : 1 ≤ hemiCountNat 5 2 10 := hemiCountNat_ground_ge_one (by omega) 2 10 (by omega)
  have h1_r : (1 : ℝ) ≤ (hemiCountNat 5 2 10 : ℝ) := by exact_mod_cast h1
  have hpi : π < 22 / 7 := pi_lt_22_div_7
  linarith

/-- Explicit failure witnesses for `(S^6_+)^n` for ALL `1 ≤ n ≤ 10`:
- `n = 1`: fails at `Λ = 6`,
- `2 ≤ n ≤ 10`: fails at the first excited energy `Λ = 6 * n + 8`. -/
theorem hemi_d6_le10_fails {n : ℕ} (hn1 : 1 ≤ n) (hn10 : n ≤ 10) :
    ∃ Λ : ℝ, 0 < Λ ∧ hemiWeyl 6 n Λ < hemiCount 6 n Λ := by
  by_cases h1 : n = 1
  · subst h1; exact ⟨6, by norm_num, hemi_d6_n1_fails⟩
  · refine ⟨((6 * n + 8 : ℕ) : ℝ), by positivity, ?_⟩
    rw [hemiWeyl_d6 n (Nat.cast_nonneg _)]
    unfold hemiCount
    simp only [not_lt.mpr (Nat.cast_nonneg _), ↓reduceIte, Nat.floor_natCast]
    have hcount := hemiCountNat_d6_excited_ge n hn1
    have hcount_r : ((1 + 6 * n : ℕ) : ℝ) ≤ (hemiCountNat 6 n (6 * n + 8) : ℝ) := by
      exact_mod_cast hcount
    have hden_pos : (0 : ℝ) < (120 : ℝ) ^ n * (Nat.factorial (3 * n) : ℝ) := by
      have : (0 : ℝ) < (Nat.factorial (3 * n) : ℝ) := by exact_mod_cast Nat.factorial_pos (3 * n)
      positivity
    rw [div_lt_iff₀ hden_pos]
    have hnat : (6 * n + 8) ^ (3 * n) < (1 + 6 * n) * (120 ^ n * Nat.factorial (3 * n)) := by
      have hn2 : 2 ≤ n := by omega
      interval_cases n <;> decide
    have hreal : ((6 * n + 8 : ℕ) : ℝ) ^ (3 * n) <
        ((1 + 6 * n : ℕ) : ℝ) * ((120 : ℝ) ^ n * (Nat.factorial (3 * n) : ℝ)) := by
      exact_mod_cast hnat
    have hmul : ((1 + 6 * n : ℕ) : ℝ) * ((120 : ℝ) ^ n * (Nat.factorial (3 * n) : ℝ)) ≤
        (hemiCountNat 6 n (6 * n + 8) : ℝ) * ((120 : ℝ) ^ n * (Nat.factorial (3 * n) : ℝ)) :=
      mul_le_mul_of_nonneg_right hcount_r hden_pos.le
    exact lt_of_lt_of_le hreal hmul

/-- Exact summability of the single-factor hemisphere heat trace `hemiHeatTrace d t` for all `t > 0`. -/
theorem hemiHeatTrace_summable (d : ℕ) (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) :
    Summable (fun l : ℕ => if l = 0 then (0 : ℝ) else (hemiMult d l : ℝ) * exp (-t * (hemiEig d l : ℝ))) := by
  -- Bound each term `l ≥ 1` by `C / l^2` using `choose(l + d - 2, d - 1) ≤ (l + d)^d` and `exp(x) ≥ x^d / d!`
  set k : ℕ := d + 1
  set C : ℝ := ((d : ℝ) + 1) ^ d * (Nat.factorial k : ℝ) / t ^ k
  have hbase : Summable (fun l : ℕ => C * (1 / ((l : ℝ) ^ 2))) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left C
  refine Summable.of_nonneg_of_le (fun l => by split_ifs <;> positivity) (fun l => ?_) hbase
  by_cases hl0 : l = 0
  · subst hl0; simp
  · simp only [hl0, ↓reduceIte]
    have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
    have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
    -- `hemiMult d l = choose(l + d - 2, d - 1) ≤ (l + d - 2)^(d - 1) ≤ ((d + 1) * l)^d`
    have hmult_le : (hemiMult d l : ℝ) ≤ ((d : ℝ) + 1) ^ d * (l : ℝ) ^ d := by
      unfold hemiMult
      have h1 : Nat.choose (l + d - 2) (d - 1) ≤ (l + d - 2) ^ (d - 1) := by
        have hch := Nat.choose_le_pow (d - 1) (l + d - 2)
        -- `Nat.choose n r ≤ n^r` via `choose_mul_factorial_eq_prod`
        have h2 : Nat.choose (l + d - 2) (d - 1) ≤ Nat.choose (l + d - 2) (d - 1) * Nat.factorial (d - 1) :=
          Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
        have h3 : Nat.choose (l + d - 2) (d - 1) * Nat.factorial (d - 1) ≤ (l + d - 2) ^ (d - 1) := by
          have hsub : l + d - 2 = (l - 1) + (d - 1) := by omega
          -- Each factor of `∏_{i=0}^{d-2} (l + i)` is `≤ l + d - 2`
          have hp := choose_mul_factorial_eq_prod (d - 1) l
          have heq : l + (d - 1) - 1 = l + d - 2 := by omega
          rw [heq] at hp
          rw [hp]
          calc ∏ i ∈ Finset.range (d - 1), (l + i)
              ≤ ∏ _i ∈ Finset.range (d - 1), (l + d - 2) := by
                refine Finset.prod_le_prod fun i hi => ?_
                have : i < d - 1 := Finset.mem_range.mp hi
                omega
            _ = (l + d - 2) ^ (d - 1) := by simp [Finset.prod_const]
        exact le_trans h2 h3
      have h1_r : (Nat.choose (l + d - 2) (d - 1) : ℝ) ≤ ((l + d - 2 : ℕ) : ℝ) ^ (d - 1) := by
        exact_mod_cast h1
      have hld : ((l + d - 2 : ℕ) : ℝ) ≤ ((d : ℝ) + 1) * (l : ℝ) := by
        have hdl : d ≤ d * l := Nat.le_mul_of_pos_right d hl1
        have hnat : l + d - 2 ≤ (d + 1) * l := by
          have : (d + 1) * l = d * l + l := by ring
          omega
        exact_mod_cast hnat
      have hpow1 : ((l + d - 2 : ℕ) : ℝ) ^ (d - 1) ≤ (((d : ℝ) + 1) * (l : ℝ)) ^ (d - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hld (d - 1)
      have hpow2 : (((d : ℝ) + 1) * (l : ℝ)) ^ (d - 1) ≤ (((d : ℝ) + 1) * (l : ℝ)) ^ d := by
        have hge1 : 1 ≤ ((d : ℝ) + 1) * (l : ℝ) := by nlinarith
        exact pow_le_pow_right₀ hge1 (Nat.sub_le d 1)
      conv_rhs at hpow2 => rw [mul_pow]
      exact h1_r.trans (hpow1.trans hpow2)
    -- `exp(-t * hemiEig d l) ≤ exp(-t * l^2) ≤ k! / (t * l^2)^k`
    have heig_ge : (l : ℝ) ^ 2 ≤ (hemiEig d l : ℝ) := by
      have := hemiEig_ge_sq (l := l) hd
      have hcast : ((l * l : ℕ) : ℝ) ≤ (hemiEig d l : ℝ) := by exact_mod_cast this
      simpa [sq] using hcast
    have hexp_le : exp (-t * (hemiEig d l : ℝ)) ≤ (Nat.factorial k : ℝ) / (t * (l : ℝ) ^ 2) ^ k := by
      have hx : 0 < t * (l : ℝ) ^ 2 := by positivity
      have h1 : exp (-t * (hemiEig d l : ℝ)) ≤ exp (-(t * (l : ℝ) ^ 2)) :=
        exp_le_exp.mpr (by nlinarith)
      have h2 : (t * (l : ℝ) ^ 2) ^ k / (Nat.factorial k : ℝ) ≤ exp (t * (l : ℝ) ^ 2) :=
        Real.pow_div_factorial_le_exp (t * (l : ℝ) ^ 2) hx.le k
      have h3 : exp (-(t * (l : ℝ) ^ 2)) ≤ (Nat.factorial k : ℝ) / (t * (l : ℝ) ^ 2) ^ k := by
        rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) (pow_pos hx k)]
        have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
        have hmul := mul_le_mul_of_nonneg_right h2 hfac_pos.le
        rw [div_mul_cancel₀ _ hfac_pos.ne'] at hmul
        linarith
      exact h1.trans h3
    have hcomb := mul_le_mul hmult_le hexp_le (exp_pos _).le (by positivity)
    -- Simplify `((d+1)^d * l^d) * (k! / (t^k * l^(2k))) = C * (l^d / l^(2d+2)) ≤ C / l^2`
    have hpow_l : (l : ℝ) ^ d / ((l : ℝ) ^ 2) ^ k ≤ 1 / (l : ℝ) ^ 2 := by
      rw [← pow_mul, div_le_div_iff₀ (pow_pos hl_pos _) (sq_pos_of_pos hl_pos), one_mul]
      have h2k : 2 * k = d + 2 + d := by simp only [k]; omega
      have hge1 : 1 ≤ (l : ℝ) ^ d := one_le_pow₀ hl_ge1
      calc (l : ℝ) ^ d * (l : ℝ) ^ 2 = (l : ℝ) ^ (d + 2) := (pow_add _ _ _).symm
        _ = (l : ℝ) ^ (d + 2) * 1 := (mul_one _).symm
        _ ≤ (l : ℝ) ^ (d + 2) * (l : ℝ) ^ d := mul_le_mul_of_nonneg_left hge1 (by positivity)
        _ = (l : ℝ) ^ (2 * k) := by rw [← pow_add, h2k]
    calc (hemiMult d l : ℝ) * exp (-t * (hemiEig d l : ℝ))
        ≤ ((d : ℝ) + 1) ^ d * (l : ℝ) ^ d * ((Nat.factorial k : ℝ) / (t * (l : ℝ) ^ 2) ^ k) := hcomb
      _ = C * ((l : ℝ) ^ d / ((l : ℝ) ^ 2) ^ k) := by
            simp only [C, mul_pow]; field_simp
      _ ≤ C * (1 / (l : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hpow_l (by positivity)

/-- Key algebraic decay theorem for ALL `d ≥ 7`:
`(Gamma (1 + d/2) / d!) * (2 e)^(d/2) < 1`. -/
theorem hemi_A_mul_2e_lt_one :
    ∀ d : ℕ, 7 ≤ d →
      (Gamma (1 + (d : ℝ) / 2) / (Nat.factorial d : ℝ)) * (2 * exp 1) ^ ((d : ℝ) / 2) < 1 := by
  -- Induction by steps of 2 from bases `d = 7` and `d = 8`
  have hbase7 : (Gamma (1 + ((7 : ℕ) : ℝ) / 2) / (Nat.factorial 7 : ℝ)) *
      (2 * exp 1) ^ (((7 : ℕ) : ℝ) / 2) < 1 := by
    have hG92 : Gamma (1 + ((7 : ℕ) : ℝ) / 2) = 105 * √π / 16 := by
      rw [show (1 : ℝ) + ((7 : ℕ) : ℝ) / 2 = 7 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
        show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
        show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
        Gamma_one_half_eq]
      ring
    have hf7 : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
    set X : ℝ := (Gamma (1 + ((7 : ℕ) : ℝ) / 2) / (Nat.factorial 7 : ℝ)) *
        (2 * exp 1) ^ (((7 : ℕ) : ℝ) / 2)
    have hX_nn : 0 ≤ X := by
      simp only [X, hG92, hf7]; positivity
    have hX_sq : X ^ 2 = π * (exp 1) ^ 7 / 4608 := by
      simp only [X, hG92, hf7]
      rw [mul_pow]
      have hpow2e : ((2 * exp 1) ^ (((7 : ℕ) : ℝ) / 2)) ^ 2 = 2 ^ 7 * (exp 1) ^ 7 := by
        rw [← rpow_natCast _ 2, ← rpow_mul (by positivity)]
        have he : ((7 : ℕ) : ℝ) / 2 * (2 : ℕ) = (7 : ℕ) := by norm_num
        rw [he, rpow_natCast, mul_pow]
      rw [hpow2e]
      have hsq : √π ^ 2 = π := sq_sqrt pi_pos.le
      calc (105 * √π / 16 / 5040) ^ 2 * (2 ^ 7 * exp 1 ^ 7)
          = (105 / (16 * 5040)) ^ 2 * 2 ^ 7 * (√π ^ 2) * exp 1 ^ 7 := by ring
        _ = π * exp 1 ^ 7 / 4608 := by rw [hsq]; ring
    have hpi : π < 22 / 7 := pi_lt_22_div_7
    have he1 : exp 1 < 272 / 100 := exp_one_lt_272_div_100
    have he7 : (exp 1) ^ 7 < (272 / 100 : ℝ) ^ 7 :=
      pow_lt_pow_left₀ he1 (exp_pos 1).le (by norm_num)
    have hprod : π * (exp 1) ^ 7 < (22 / 7 : ℝ) * (272 / 100 : ℝ) ^ 7 :=
      mul_lt_mul'' hpi he7 pi_pos.le (by positivity)
    have hnum : (22 / 7 : ℝ) * (272 / 100 : ℝ) ^ 7 / 4608 < 1 := by norm_num
    have hX_sq_lt : X ^ 2 < 1 := by rw [hX_sq]; linarith
    nlinarith [sq_nonneg (X - 1)]
  have hbase8 : (Gamma (1 + ((8 : ℕ) : ℝ) / 2) / (Nat.factorial 8 : ℝ)) *
      (2 * exp 1) ^ (((8 : ℕ) : ℝ) / 2) < 1 := by
    have hG5 : Gamma (1 + ((8 : ℕ) : ℝ) / 2) = (Nat.factorial 4 : ℝ) := by
      rw [show (1 : ℝ) + ((8 : ℕ) : ℝ) / 2 = ((4 : ℕ) : ℝ) + 1 by norm_num, Gamma_nat_eq_factorial]
    have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    have hf8 : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
    have he4 : ((8 : ℕ) : ℝ) / 2 = (4 : ℕ) := by norm_num
    rw [hG5, hf4, hf8, he4, rpow_natCast, mul_pow]
    have he1 : exp 1 < 272 / 100 := exp_one_lt_272_div_100
    have he4_lt : (exp 1) ^ 4 < (272 / 100 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ he1 (exp_pos 1).le (by norm_num)
    have hnum : (24 / 40320 : ℝ) * (2 ^ 4 * (272 / 100 : ℝ) ^ 4) < 1 := by norm_num
    linarith
  have hstep : ∀ d : ℕ, 7 ≤ d →
      (Gamma (1 + ((d + 2 : ℕ) : ℝ) / 2) / (Nat.factorial (d + 2) : ℝ)) *
        (2 * exp 1) ^ (((d + 2 : ℕ) : ℝ) / 2) ≤
      (Gamma (1 + (d : ℝ) / 2) / (Nat.factorial d : ℝ)) *
        (2 * exp 1) ^ ((d : ℝ) / 2) := by
    intro d hd
    have hG : Gamma (1 + ((d + 2 : ℕ) : ℝ) / 2) = (1 + (d : ℝ) / 2) * Gamma (1 + (d : ℝ) / 2) := by
      rw [show (1 : ℝ) + ((d + 2 : ℕ) : ℝ) / 2 = (1 + (d : ℝ) / 2) + 1 by push_cast; ring]
      exact Gamma_add_one (by positivity)
    have hfac : (Nat.factorial (d + 2) : ℝ) = ((d : ℝ) + 2) * ((d : ℝ) + 1) * (Nat.factorial d : ℝ) := by
      have : Nat.factorial (d + 2) = (d + 2) * ((d + 1) * Nat.factorial d) := by
        simp only [Nat.factorial]
      have hcast : (Nat.factorial (d + 2) : ℝ) = ((d + 2 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) * (Nat.factorial d : ℝ)) := by
        exact_mod_cast this
      rw [hcast]; push_cast; ring
    have hpow : (2 * exp 1) ^ (((d + 2 : ℕ) : ℝ) / 2) =
        (2 * exp 1) ^ ((d : ℝ) / 2) * (2 * exp 1) := by
      rw [show ((d + 2 : ℕ) : ℝ) / 2 = (d : ℝ) / 2 + 1 by push_cast; ring,
        rpow_add (by positivity), rpow_one]
    have hratio : (Gamma (1 + ((d + 2 : ℕ) : ℝ) / 2) / (Nat.factorial (d + 2) : ℝ)) *
          (2 * exp 1) ^ (((d + 2 : ℕ) : ℝ) / 2) =
        (exp 1 / ((d : ℝ) + 1)) *
          ((Gamma (1 + (d : ℝ) / 2) / (Nat.factorial d : ℝ)) * (2 * exp 1) ^ ((d : ℝ) / 2)) := by
      rw [hG, hfac, hpow]
      have hne1 : (d : ℝ) + 2 ≠ 0 := by positivity
      have hne2 : (d : ℝ) + 1 ≠ 0 := by positivity
      have hne3 : (Nat.factorial d : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
      field_simp; ring
    rw [hratio]
    have hle1 : exp 1 / ((d : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hd7 : (7 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith [exp_one_lt_272_div_100]
    have hnn : 0 ≤ (Gamma (1 + (d : ℝ) / 2) / (Nat.factorial d : ℝ)) * (2 * exp 1) ^ ((d : ℝ) / 2) := by
      have := Gamma_pos_of_pos (by positivity : (0 : ℝ) < 1 + (d : ℝ) / 2)
      positivity
    calc exp 1 / ((d : ℝ) + 1) *
            ((Gamma (1 + (d : ℝ) / 2) / (Nat.factorial d : ℝ)) * (2 * exp 1) ^ ((d : ℝ) / 2))
        ≤ 1 * ((Gamma (1 + (d : ℝ) / 2) / (Nat.factorial d : ℝ)) * (2 * exp 1) ^ ((d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hle1 hnn
      _ = _ := one_mul _
  -- Strong induction by parity from `d = 7` and `d = 8`
  intro d hd
  obtain ⟨k, rfl⟩ : ∃ k, d = 7 + k := ⟨d - 7, by omega⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => exact hbase7
    | 1 => exact hbase8
    | m + 2 =>
      have hlt : m < m + 2 := by omega
      have hprev := ih m hlt (by omega)
      have hle := hstep (7 + m) (by omega)
      have hrew : 7 + m + 2 = 7 + (m + 2) := by omega
      rw [hrew] at hle
      exact lt_of_le_of_lt hle hprev

/-- Exact heat-trace formula for the classical Weyl heat trace on `S^d_+`:
`clHeat d |S^d_+| t = (Gamma (1 + d/2) / d!) * t^(-d/2)`. -/
theorem clHeat_hemisphere_eq (d : ℕ) {t : ℝ} (ht : 0 < t) :
    clHeat (d : ℝ) (hemisphereVol d) t =
      (Gamma (1 + (d : ℝ) / 2) / (Nat.factorial d : ℝ)) * t ^ (-((d : ℝ) / 2)) := by
  unfold clHeat hemisphereVol
  have h4pi : (0 : ℝ) < 4 * π := by positivity
  rw [neg_div, mul_rpow h4pi.le ht.le]
  have hcancel : (4 * π) ^ ((d : ℝ) / 2) * (4 * π) ^ (-((d : ℝ) / 2)) = 1 := by
    rw [← rpow_add h4pi, add_neg_cancel, rpow_zero]
  calc (4 * π) ^ ((d : ℝ) / 2) * Gamma (1 + (d : ℝ) / 2) / (Nat.factorial d : ℝ) *
          ((4 * π) ^ (-((d : ℝ) / 2)) * t ^ (-((d : ℝ) / 2)))
      = ((4 * π) ^ ((d : ℝ) / 2) * (4 * π) ^ (-((d : ℝ) / 2))) *
          ((Gamma (1 + (d : ℝ) / 2) / (Nat.factorial d : ℝ)) * t ^ (-((d : ℝ) / 2))) := by ring
    _ = (Gamma (1 + (d : ℝ) / 2) / (Nat.factorial d : ℝ)) * t ^ (-((d : ℝ) / 2)) := by
          rw [hcancel, one_mul]

/-- **Strict Heat-Trace Violation for EVERY `d ≥ 7`**:
At `t = 1/2`, `clHeat d |S^d_+| (1/2) < exp(-d/2) ≤ hemiHeatTrace d (1/2)`. -/
theorem hemi_heat_trace_violation_ge7 {d : ℕ} (hd : 7 ≤ d) :
    clHeat (d : ℝ) (hemisphereVol d) (1 / 2) < hemiHeatTrace d (1 / 2) := by
  have hd1 : 1 ≤ d := by omega
  have h1 : clHeat (d : ℝ) (hemisphereVol d) (1 / 2) < exp (-((d : ℝ) / 2)) := by
    rw [clHeat_hemisphere_eq d (by norm_num)]
    have h2pow : (1 / 2 : ℝ) ^ (-((d : ℝ) / 2)) = (2 : ℝ) ^ ((d : ℝ) / 2) := by
      rw [one_div, inv_rpow (by norm_num), rpow_neg (by norm_num), inv_inv]
    rw [h2pow]
    have hlt := hemi_A_mul_2e_lt_one d hd
    rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (exp_pos 1).le] at hlt
    have hexp_pow : (exp 1) ^ ((d : ℝ) / 2) = exp ((d : ℝ) / 2) := by
      rw [← Real.exp_mul, one_mul]
    rw [hexp_pow] at hlt
    have hmul : (Gamma (1 + (d : ℝ) / 2) / (Nat.factorial d : ℝ)) * 2 ^ ((d : ℝ) / 2) *
        exp ((d : ℝ) / 2) < 1 := by linarith
    rw [Real.exp_neg, ← one_div, lt_div_iff₀ (exp_pos _)]
    exact hmul
  have h2 : exp (-((d : ℝ) / 2)) ≤ hemiHeatTrace d (1 / 2) := by
    unfold hemiHeatTrace
    have hsum := hemiHeatTrace_summable d hd1 (t := 1 / 2) (by norm_num)
    have hle := hsum.le_tsum 1 (fun l _ => by split_ifs <;> positivity)
    have hm1 : hemiMult d 1 = 1 := by
      unfold hemiMult
      have : 1 + d - 2 = d - 1 := by omega
      rw [this, Nat.choose_self]
    have he1 : hemiEig d 1 = d := by unfold hemiEig; omega
    simp only [one_ne_zero, ↓reduceIte, hm1, he1, Nat.cast_one, one_mul] at hle
    have harg : -(1 / 2 : ℝ) * (d : ℝ) = -((d : ℝ) / 2) := by ring
    rwa [harg] at hle
  exact lt_of_lt_of_le h1 h2

/-- **All-Powers Failure for `d ≥ 7` (Direct Concrete Witness)**:
For EVERY `d ≥ 7` and EVERY `n ≥ 1`, Dirichlet Polya FAILS on `(S^d_+)^n` at the ground
state energy `Λ = n * d`. -/
theorem hemisphere_dirichlet_fails_ge7_all_n {d n : ℕ} (hd : 7 ≤ d) (hn : 1 ≤ n) :
    hemiWeyl d n ((n * d : ℕ) : ℝ) < hemiCount d n ((n * d : ℕ) : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hV_pos : 0 < hemisphereVol d := hemisphereVol_pos d
  -- Upper bound `hemiWeyl d n (n * d)` via `weyl_le_exp_mul_clHeat` at `t = 1 / 2`!
  have hw_le : hemiWeyl d n ((n * d : ℕ) : ℝ) ≤
      exp ((1 / 2 : ℝ) * ((n * d : ℕ) : ℝ)) * (clHeat (d : ℝ) (hemisphereVol d) (1 / 2)) ^ n :=
    weyl_le_exp_mul_clHeat (Nat.cast_nonneg d) hV_pos n (by norm_num) (Nat.cast_nonneg _)
  have hexp_pow : exp ((1 / 2 : ℝ) * ((n * d : ℕ) : ℝ)) = (exp ((d : ℝ) / 2)) ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hprod_lt : exp ((d : ℝ) / 2) * clHeat (d : ℝ) (hemisphereVol d) (1 / 2) < 1 := by
    rw [clHeat_hemisphere_eq d (by norm_num)]
    have h2pow : (1 / 2 : ℝ) ^ (-((d : ℝ) / 2)) = (2 : ℝ) ^ ((d : ℝ) / 2) := by
      rw [one_div, inv_rpow (by norm_num), rpow_neg (by norm_num), inv_inv]
    have hlt := hemi_A_mul_2e_lt_one d hd
    rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (exp_pos 1).le] at hlt
    have hexp_d : (exp 1) ^ ((d : ℝ) / 2) = exp ((d : ℝ) / 2) := by
      rw [← Real.exp_mul, one_mul]
    rw [h2pow]
    rw [hexp_d] at hlt
    linarith
  have hw_lt1 : hemiWeyl d n ((n * d : ℕ) : ℝ) < 1 := by
    rw [hexp_pow, ← mul_pow] at hw_le
    have hnn : 0 ≤ exp ((d : ℝ) / 2) * clHeat (d : ℝ) (hemisphereVol d) (1 / 2) :=
      mul_nonneg (exp_pos _).le (clHeat_pos hV_pos (by norm_num)).le
    have hpow_lt : (exp ((d : ℝ) / 2) * clHeat (d : ℝ) (hemisphereVol d) (1 / 2)) ^ n < 1 ^ n :=
      pow_lt_pow_left₀ hprod_lt hnn (by omega)
    rw [one_pow] at hpow_lt
    exact lt_of_le_of_lt hw_le hpow_lt
  have hc_ge1 : (1 : ℝ) ≤ hemiCount d n ((n * d : ℕ) : ℝ) := by
    unfold hemiCount
    simp only [not_lt.mpr (Nat.cast_nonneg _), ↓reduceIte, Nat.floor_natCast]
    exact_mod_cast hemiCountNat_ground_ge_one hd1 n (n * d) le_rfl
  exact lt_of_lt_of_le hw_lt1 hc_ge1

/-- **All-Powers Failure for `d ≥ 7` via Theorem A Necessity**:
The strict heat-trace violation `hemi_heat_trace_violation_ge7` immediately triggers
`heat_trace_violation_kills_all_powers_dirichlet` to rule out Dirichlet Polya at EVERY `n ≥ 1`. -/
theorem hemisphere_dirichlet_fails_ge7_via_necessity {d : ℕ} (hd : 7 ≤ d) :
    ∀ (n : ℕ) (N_n : ℝ → ℝ) (lam₁ : ℝ), 1 ≤ n → 0 < lam₁ →
      (∀ t, 0 < t → MeasureTheory.IntegrableOn (fun Λ : ℝ => exp (-t * Λ) * N_n Λ) (Set.Ioi 0)) →
      (∀ t, 0 < t → (hemiHeatTrace d t) ^ n = t * ∫ Λ in Set.Ioi (0 : ℝ), exp (-t * Λ) * N_n Λ) →
      (∀ Λ, 0 < Λ → Λ < lam₁ → N_n Λ = 0) →
      ¬ (∀ Λ, 0 ≤ Λ → N_n Λ ≤ hemiWeyl d n Λ) := by
  have hΘ_nn : ∀ t, 0 < t → 0 ≤ hemiHeatTrace d t := fun t _ => by
    unfold hemiHeatTrace
    exact tsum_nonneg fun l => by split_ifs <;> positivity
  exact heat_trace_violation_kills_all_powers_dirichlet (by omega) (hemisphereVol_pos d) hΘ_nn
    ⟨1 / 2, by norm_num, (hemi_heat_trace_violation_ge7 hd).le⟩

/-! ### Part 3: Complete Positivity Proofs (`d = 2, 3, 4, 5, 6`) -/

/-- **`d = 2`, ALL `n ≥ 1`**: `hemiCount 2 n Λ ≤ hemiWeyl 2 n Λ` for all `Λ ≥ 0`. -/
theorem hemi_d2_all_n :
    ∀ n : ℕ, 1 ≤ n → ∀ Λ : ℝ, 0 ≤ Λ → hemiCount 2 n Λ ≤ hemiWeyl 2 n Λ := by
  have hbase : ∀ Λ : ℝ, 0 ≤ Λ → hemiCount 2 1 Λ ≤ hemiWeyl 2 1 Λ := by
    intro Λ hΛ
    unfold hemiCount
    simp only [not_lt.mpr hΛ, ↓reduceIte]
    rw [hemiWeyl_one_eq]
    have h1 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [h1, rpow_one, hf2]
    set N : ℕ := ⌊Λ⌋₊
    have hN_le : (N : ℝ) ≤ Λ := Nat.floor_le hΛ
    -- Find largest `l` with `hemiEig 2 l = l * (l + 1) ≤ N`
    let S := (Finset.range (N + 2)).filter fun j => hemiEig 2 j ≤ N
    have h0_mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [hemiEig]⟩
    set l : ℕ := S.max' ⟨0, h0_mem⟩
    have hl_eig : hemiEig 2 l ≤ N := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0_mem⟩)).2
    have hcount_eq : hemiCountNat 2 1 N = hemiCountNat 2 1 (hemiEig 2 l) := by
      apply le_antisymm
      · rw [hemiCountNat_succ_eq_sum_of_ge (by omega : 1 ≤ 2) (M := max l (Nat.sqrt N)) (le_max_right _ _),
          hemiCountNat_succ_eq_sum_of_ge (by omega : 1 ≤ 2) (M := max l (Nat.sqrt N))
            (le_trans (Nat.sqrt_le_sqrt hl_eig) (le_max_right _ _))]
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs with h1 h2
        · simp [hemiCountNat]
        · exfalso
          have hj_lt : j < N + 2 := by
            have hsq := le_trans (hemiEig_ge_sq (by omega : 1 ≤ 2)) h1
            nlinarith
          have hjl := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, h1⟩)
          exact h2 ((hemiEig_strictMono (by omega : 1 ≤ 2)).monotone hjl)
        · exact Nat.zero_le _
        · exact le_rfl
      · exact hemiCountNat_mono (by omega : 1 ≤ 2) 1 hl_eig
    rw [hcount_eq, hemiCountNat_one_at_eig (by omega : 1 ≤ 2)]
    have hch := choose_mul_factorial_eq_prod 2 l
    have hsub : l + 2 - 1 = l + 1 := by omega
    have hfac : Nat.factorial 2 = 2 := by decide
    have hprod : ∏ i ∈ Finset.range 2, (l + i) = l * (l + 1) := by simp [Finset.prod_range_succ]
    rw [hsub, hfac, hprod] at hch
    have h2c : Nat.choose (l + 1) 2 * 2 = hemiEig 2 l := by
      unfold hemiEig; rwa [hsub]
    have hnat : Nat.choose (l + 1) 2 * 2 ≤ N := h2c ▸ hl_eig
    have hreal : (Nat.choose (l + 1) 2 : ℝ) * 2 ≤ (N : ℝ) := by exact_mod_cast hnat
    rw [hsub]; linarith
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact hbase
    | succ m =>
      have hk1 : 1 ≤ m + 1 := by omega
      have hprev := ih hk1
      have hprev0 : ∀ u : ℝ, 0 ≤ u → hemiCount 2 (m + 1) u ≤ hemiWeyl 2 (m + 1) (u + 0) := by
        simpa only [add_zero] using hprev
      have hR : ∀ τ : ℝ, 0 ≤ τ → hemiRiesz 2 (((m + 1 : ℕ) : ℝ) * (2 : ℝ) / 2) τ ≤
          rieszCl (2 : ℝ) (hemisphereVol 2) 1 (((m + 1 : ℕ) : ℝ) * (2 : ℝ) / 2) τ :=
        hemiRiesz_lift_zero (by omega) (by positivity) hbase
      have hstep := hemi_propagate_shifted (d := 2) (n := m + 1) (s := 0) (by omega) hk1 le_rfl hprev0 hR
      simpa only [add_zero] using hstep

/-- **`d = 3`, ALL `n ≥ 2`**: `hemiCount 3 n Λ ≤ hemiWeyl 3 n Λ` for all `Λ ≥ 0`. -/
theorem hemi_d3_ge2 :
    ∀ n : ℕ, 2 ≤ n → ∀ Λ : ℝ, 0 ≤ Λ → hemiCount 3 n Λ ≤ hemiWeyl 3 n Λ := by
  have hbase : ∀ Λ : ℝ, 0 ≤ Λ → hemiCount 3 2 Λ ≤ hemiWeyl 3 2 Λ := by
    intro Λ hΛ
    by_cases hle : Λ ≤ 4488
    · exact hemiCount_d3_n2_finite Λ hΛ hle
    · push Not at hle
      have hprev : ∀ u : ℝ, 0 ≤ u → hemiCount 3 1 u ≤ hemiWeyl 3 1 (u + 1) := by
        intro u hu
        have h := hemiCount_one_le_weyl_shift (d := 3) (by omega) hu
        have h1 : (((3 : ℕ) : ℝ) - 1) ^ 2 / 4 = 1 := by norm_num
        rwa [h1] at h
      have hIu : betaI 2 (3 / 2 : ℝ) < 11 / 112 := by
        unfold betaI
        have h1 : (((2 : ℕ) : ℝ) + 1) / 2 = 3 / 2 := by norm_num
        have h2 : (3 : ℝ) / 2 + 1 = 5 / 2 := by norm_num
        have h3 : (3 : ℝ) / 2 + 5 / 2 = ((3 : ℕ) : ℝ) + 1 := by norm_num
        rw [h1, h2, h3, Gamma_nat_eq_factorial]
        have hG32 : Gamma (3 / 2 : ℝ) = √π / 2 := by
          rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
          ring
        have hG52 : Gamma (5 / 2 : ℝ) = 3 * √π / 4 := by
          rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), hG32]; ring
        have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
        rw [hG32, hG52, hf3]
        have hsq : √π * √π = π := mul_self_sqrt pi_pos.le
        have heq : (√π / 2) * (3 * √π / 4) / (2 * 6) = π / 32 := by
          calc (√π / 2) * (3 * √π / 4) / (2 * 6) = 3 * (√π * √π) / 96 := by ring
            _ = π / 32 := by rw [hsq]; ring
        rw [heq]; linarith [pi_lt_22_div_7]
      have hIv : betaI 1 (3 / 2 : ℝ) = 1 / 5 := by
        unfold betaI
        have h1 : (((1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
        have h3 : (3 / 2 : ℝ) + 1 = 5 / 2 := by norm_num
        have h2 : (1 : ℝ) + (5 / 2 : ℝ) = 5 / 2 + 1 := by ring
        rw [h1, h3, h2, Gamma_one, Gamma_add_one (by norm_num : (5 / 2 : ℝ) ≠ 0)]
        have hG52_ne : Gamma (5 / 2 : ℝ) ≠ 0 := (Gamma_pos_of_pos (by norm_num)).ne'
        field_simp
      have hMu : betaM 2 (3 / 2 : ℝ) ≤ 93 / 500 :=
        betaM_le_of_sq_le (p := 2) (gn := 3) (by omega) (by omega) (by norm_num) (by norm_num)
      have hMv : betaM 1 (3 / 2 : ℝ) ≤ 13 / 40 :=
        betaM_le_of_sq_le (p := 1) (gn := 3) (by omega) (by omega) (by norm_num) (by norm_num)
      have htail := hemi_tail_bound (d := 3) (g := 3 / 2) (a := 1) (s := 0) (R₀ := 67)
        (Mu := 93 / 500) (Mv := 13 / 40) (L := Λ)
        (by omega) (by norm_num) (by norm_num) le_rfl (by norm_num) hΛ
        (by norm_num) hMu hMv
        (by rw [show (3 - 2 : ℕ) = 1 by rfl, hIv]; norm_num)
        (by rw [show (3 - 2 : ℕ) = 1 by rfl, show (3 - 1 : ℕ) = 2 by rfl, hIv]
            norm_num; linarith)
        (by rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith)
      have hg_eq : ((1 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) / 2 = 3 / 2 := by norm_num
      rw [← hg_eq] at htail
      have hres := hemiCount_succ_le_of_tail (d := 3) (n := 1) (a := 1) (s := 0) (by omega) le_rfl
        (by norm_num) le_rfl hΛ hprev htail
      simpa only [add_zero] using hres
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 1
    · subst hk1; exact hbase
    · have hk2 : 2 ≤ k := by omega
      have hprev := ih hk2
      have hprev0 : ∀ u : ℝ, 0 ≤ u → hemiCount 3 k u ≤ hemiWeyl 3 k (u + 0) := by
        simpa only [add_zero] using hprev
      have hR : ∀ τ : ℝ, 0 ≤ τ → hemiRiesz 3 ((k : ℝ) * (3 : ℝ) / 2) τ ≤
          rieszCl (3 : ℝ) (hemisphereVol 3) 1 ((k : ℝ) * (3 : ℝ) / 2) τ :=
        hemiRiesz_lift_pos (d := 3) (γ₁ := 1) (by omega) one_pos
          (by have hk_r : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2; linarith) hemi_R1_d3
      have hstep := hemi_propagate_shifted (d := 3) (n := k) (s := 0) (by omega) (by omega) le_rfl hprev0 hR
      simpa only [add_zero] using hstep

/-- **`d = 4`, ALL `n ≥ 2`**: `hemiCount 4 n Λ ≤ hemiWeyl 4 n Λ` for all `Λ ≥ 0`. -/
theorem hemi_d4_ge2 :
    ∀ n : ℕ, 2 ≤ n → ∀ Λ : ℝ, 0 ≤ Λ → hemiCount 4 n Λ ≤ hemiWeyl 4 n Λ := by
  have hbase : ∀ Λ : ℝ, 0 ≤ Λ → hemiCount 4 2 Λ ≤ hemiWeyl 4 2 Λ := by
    intro Λ hΛ
    by_cases hle : Λ ≤ 1933
    · exact hemiCount_d4_n2_finite Λ hΛ hle
    · push Not at hle
      have hprev : ∀ u : ℝ, 0 ≤ u → hemiCount 4 1 u ≤ hemiWeyl 4 1 (u + 9 / 4) := by
        intro u hu
        have h := hemiCount_one_le_weyl_shift (d := 4) (by omega) hu
        have h94 : (((4 : ℕ) : ℝ) - 1) ^ 2 / 4 = 9 / 4 := by norm_num
        rwa [h94] at h
      have hIu : betaI 3 2 = 1 / 24 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, betaI_nat_double]
        have hp : ∏ j ∈ Finset.range 3, (3 + 1 + 2 * j) = 192 := by decide
        have hf : Nat.factorial 2 = 2 := by decide
        rw [hp, hf]; norm_num
      have hIv : betaI 2 2 = 8 / 105 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, betaI_nat_double]
        have hp : ∏ j ∈ Finset.range 3, (2 + 1 + 2 * j) = 105 := by decide
        have hf : Nat.factorial 2 = 2 := by decide
        rw [hp, hf]; norm_num
      have hMu : betaM 3 2 ≤ 917 / 10000 := by
        rw [show (2 : ℝ) = ((4 : ℕ) : ℝ) / 2 by norm_num]
        exact betaM_le_of_sq_le (p := 3) (gn := 4) (by omega) (by omega) (by norm_num) (by norm_num)
      have hMv : betaM 2 2 ≤ 741 / 5000 := by
        rw [show (2 : ℝ) = ((4 : ℕ) : ℝ) / 2 by norm_num]
        exact betaM_le_of_sq_le (p := 2) (gn := 4) (by omega) (by omega) (by norm_num) (by norm_num)
      have htail := hemi_tail_bound (d := 4) (g := 2) (a := 9 / 4) (s := 0) (R₀ := 44)
        (Mu := 917 / 10000) (Mv := 741 / 5000) (L := Λ)
        (by omega) (by norm_num) (by norm_num) le_rfl (by norm_num) hΛ
        (by norm_num) hMu hMv
        (by rw [show (4 - 2 : ℕ) = 2 by rfl, hIv]; norm_num)
        (by rw [show (4 - 2 : ℕ) = 2 by rfl, show (4 - 1 : ℕ) = 3 by rfl, hIu, hIv]; norm_num)
        (by rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith)
      have hg_eq : ((1 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) / 2 = 2 := by norm_num
      rw [← hg_eq] at htail
      have hres := hemiCount_succ_le_of_tail (d := 4) (n := 1) (a := 9 / 4) (s := 0) (by omega) le_rfl
        (by norm_num) le_rfl hΛ hprev htail
      simpa only [add_zero] using hres
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 1
    · subst hk1; exact hbase
    · have hk2 : 2 ≤ k := by omega
      have hprev := ih hk2
      have hprev0 : ∀ u : ℝ, 0 ≤ u → hemiCount 4 k u ≤ hemiWeyl 4 k (u + 0) := by
        simpa only [add_zero] using hprev
      have hR : ∀ τ : ℝ, 0 ≤ τ → hemiRiesz 4 ((k : ℝ) * (4 : ℝ) / 2) τ ≤
          rieszCl (4 : ℝ) (hemisphereVol 4) 1 ((k : ℝ) * (4 : ℝ) / 2) τ :=
        hemiRiesz_lift_pos (d := 4) (γ₁ := 1) (by omega) one_pos
          (by have hk_r : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2; linarith) hemi_R1_d4
      have hstep := hemi_propagate_shifted (d := 4) (n := k) (s := 0) (by omega) (by omega) le_rfl hprev0 hR
      simpa only [add_zero] using hstep

/-- **`d = 5`, ALL `n ≥ 3`**: `hemiCount 5 n Λ ≤ hemiWeyl 5 n Λ` for all `Λ ≥ 0`. -/
theorem hemi_d5_ge3 :
    ∀ n : ℕ, 3 ≤ n → ∀ Λ : ℝ, 0 ≤ Λ → hemiCount 5 n Λ ≤ hemiWeyl 5 n Λ := by
  have hbase : ∀ Λ : ℝ, 0 ≤ Λ → hemiCount 5 3 Λ ≤ hemiWeyl 5 3 Λ := by
    intro Λ hΛ
    by_cases hle : Λ ≤ 2202
    · exact hemiCount_d5_n3_finite Λ hΛ hle
    · push Not at hle
      have hIu : betaI 4 5 = 256 / 45045 := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, betaI_nat_double]
        have hp : ∏ j ∈ Finset.range 6, (4 + 1 + 2 * j) = 675675 := by decide
        have hf : Nat.factorial 5 = 120 := by decide
        rw [hp, hf]; norm_num
      have hIv : betaI 3 5 = 1 / 84 := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, betaI_nat_double]
        have hp : ∏ j ∈ Finset.range 6, (3 + 1 + 2 * j) = 322560 := by decide
        have hf : Nat.factorial 5 = 120 := by decide
        rw [hp, hf]; norm_num
      have hMu : betaM 4 5 ≤ 759 / 50000 := by
        rw [show (5 : ℝ) = ((10 : ℕ) : ℝ) / 2 by norm_num]
        exact betaM_le_of_sq_le (p := 4) (gn := 10) (by omega) (by omega) (by norm_num) (by norm_num)
      have hMv : betaM 3 5 ≤ 1493 / 50000 := by
        rw [show (5 : ℝ) = ((10 : ℕ) : ℝ) / 2 by norm_num]
        exact betaM_le_of_sq_le (p := 3) (gn := 10) (by omega) (by omega) (by norm_num) (by norm_num)
      have htail := hemi_tail_bound (d := 5) (g := 5) (a := 4) (s := 0) (R₀ := 47)
        (Mu := 759 / 50000) (Mv := 1493 / 50000) (L := Λ)
        (by omega) (by norm_num) (by norm_num) le_rfl (by norm_num) hΛ
        (by norm_num) hMu hMv
        (by rw [show (5 - 2 : ℕ) = 3 by rfl, hIv]; norm_num)
        (by rw [show (5 - 2 : ℕ) = 3 by rfl, show (5 - 1 : ℕ) = 4 by rfl, hIu, hIv]; norm_num)
        (by rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith)
      have hg_eq : ((2 : ℕ) : ℝ) * ((5 : ℕ) : ℝ) / 2 = 5 := by norm_num
      rw [← hg_eq] at htail
      have hres := hemiCount_succ_le_of_tail (d := 5) (n := 2) (a := 4) (s := 0) (by omega) (by omega)
        (by norm_num) le_rfl hΛ hemiCount_d5_n2_shift4 htail
      simpa only [add_zero] using hres
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k = 2
    · subst hk2; exact hbase
    · have hk3 : 3 ≤ k := by omega
      have hprev := ih hk3
      have hprev0 : ∀ u : ℝ, 0 ≤ u → hemiCount 5 k u ≤ hemiWeyl 5 k (u + 0) := by
        simpa only [add_zero] using hprev
      have hR : ∀ τ : ℝ, 0 ≤ τ → hemiRiesz 5 ((k : ℝ) * (5 : ℝ) / 2) τ ≤
          rieszCl (5 : ℝ) (hemisphereVol 5) 1 ((k : ℝ) * (5 : ℝ) / 2) τ :=
        hemiRiesz_lift_pos (d := 5) (γ₁ := 1) (by omega) one_pos
          (by have hk_r : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk3; linarith) hemi_R1_d5
      have hstep := hemi_propagate_shifted (d := 5) (n := k) (s := 0) (by omega) (by omega) le_rfl hprev0 hR
      simpa only [add_zero] using hstep

/-- **Global `R_6` Riesz bound on `S^6_+`**:
`R_6(S^6_+; Λ) ≤ R_6^{cl}(S^6_+; Λ)` for ALL `Λ ≥ 0`. -/
theorem hemi_d6_R6 :
    ∀ Λ : ℝ, 0 ≤ Λ → hemiRiesz 6 6 Λ ≤ rieszCl (6 : ℝ) (hemisphereVol 6) 1 6 Λ := by
  intro Λ hΛ
  by_cases hle : Λ ≤ 1150
  · exact hemiRiesz_d6_R6_finite Λ hΛ hle
  · push Not at hle
    have hIu : betaI 5 6 = 1 / 504 := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, betaI_nat_double]
      have hp : ∏ j ∈ Finset.range 7, (5 + 1 + 2 * j) = 23224320 := by decide
      have hf : Nat.factorial 6 = 720 := by decide
      rw [hp, hf]; norm_num
    have hIv : betaI 4 6 = 46080 / 11486475 := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, betaI_nat_double]
      have hp : ∏ j ∈ Finset.range 7, (4 + 1 + 2 * j) = 11486475 := by decide
      have hf : Nat.factorial 6 = 720 := by decide
      rw [hp, hf]; norm_num
    have hMu : betaM 5 6 ≤ 1451 / 250000 := by
      rw [show (6 : ℝ) = ((12 : ℕ) : ℝ) / 2 by norm_num]
      exact betaM_le_of_sq_le (p := 5) (gn := 12) (by omega) (by omega) (by norm_num) (by norm_num)
    have hMv : betaM 4 6 ≤ 1113 / 100000 := by
      rw [show (6 : ℝ) = ((12 : ℕ) : ℝ) / 2 by norm_num]
      exact betaM_le_of_sq_le (p := 4) (gn := 12) (by omega) (by omega) (by norm_num) (by norm_num)
    have htail := hemi_tail_bound (d := 6) (g := 6) (a := 0) (s := 0) (R₀ := 34)
      (Mu := 1451 / 250000) (Mv := 1113 / 100000) (L := Λ)
      (by omega) (by norm_num) le_rfl le_rfl (by norm_num) hΛ
      (by norm_num) hMu hMv
      (by rw [show (6 - 2 : ℕ) = 4 by rfl, hIv]; norm_num)
      (by rw [show (6 - 2 : ℕ) = 4 by rfl, show (6 - 1 : ℕ) = 5 by rfl, hIu, hIv]; norm_num)
      (by rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith)
    rw [hemiRiesz_eq_sum_of_ge (by omega : 1 ≤ 6) (by norm_num : (0 : ℝ) < 6) hΛ le_rfl]
    simp only [add_zero] at htail
    have hsum_eq : ∑ l ∈ Finset.Icc 1 (Nat.sqrt ⌊Λ⌋₊),
          (hemiMult 6 l : ℝ) * posPart (Λ - (hemiEig 6 l : ℝ)) ^ (6 : ℝ) =
        ∑ l ∈ Finset.Icc 1 (Nat.sqrt ⌊Λ⌋₊),
          (if (hemiEig 6 l : ℝ) ≤ Λ then (hemiMult 6 l : ℝ) * (Λ - (hemiEig 6 l : ℝ)) ^ (6 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with hle'
      · rw [posPart_eq_self (by linarith)]
      · rw [posPart_eq_zero (by linarith), zero_rpow (by norm_num), mul_zero]
    rwa [hsum_eq]

/-- **Shifted Polya for `(S^6_+)^n` (`n ≥ 2`, shift `s = 3`)**:
`hemiCount 6 n Λ ≤ hemiWeyl 6 n (Λ + 3)` for ALL `n ≥ 2` and ALL `Λ ≥ 0`.
(Eliminates all finite convolutions for `n = 3..10`!) -/
theorem hemi_d6_ge2_shift3 :
    ∀ n : ℕ, 2 ≤ n → ∀ Λ : ℝ, 0 ≤ Λ → hemiCount 6 n Λ ≤ hemiWeyl 6 n (Λ + 3) := by
  have hbase : ∀ Λ : ℝ, 0 ≤ Λ → hemiCount 6 2 Λ ≤ hemiWeyl 6 2 (Λ + 3) := by
    intro Λ hΛ
    by_cases hle : Λ ≤ 2198
    · exact hemiCount_d6_n2_shift3_finite Λ hΛ hle
    · push Not at hle
      have hprev : ∀ u : ℝ, 0 ≤ u → hemiCount 6 1 u ≤ hemiWeyl 6 1 (u + 25 / 4) := by
        intro u hu
        have h := hemiCount_one_le_weyl_shift (d := 6) (by omega) hu
        have h25 : (((6 : ℕ) : ℝ) - 1) ^ 2 / 4 = 25 / 4 := by norm_num
        rwa [h25] at h
      have hIu : betaI 5 3 = 1 / 120 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, betaI_nat_double]
        have hp : ∏ j ∈ Finset.range 4, (5 + 1 + 2 * j) = 5760 := by decide
        have hf : Nat.factorial 3 = 6 := by decide
        rw [hp, hf]; norm_num
      have hIv : betaI 4 3 = 16 / 1155 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, betaI_nat_double]
        have hp : ∏ j ∈ Finset.range 4, (4 + 1 + 2 * j) = 3465 := by decide
        have hf : Nat.factorial 3 = 6 := by decide
        rw [hp, hf]; norm_num
      have hMu : betaM 5 3 ≤ 2261 / 100000 := by
        rw [show (3 : ℝ) = ((6 : ℕ) : ℝ) / 2 by norm_num]
        exact betaM_le_of_sq_le (p := 5) (gn := 6) (by omega) (by omega) (by norm_num) (by norm_num)
      have hMv : betaM 4 3 ≤ 108 / 3125 := by
        rw [show (3 : ℝ) = ((6 : ℕ) : ℝ) / 2 by norm_num]
        exact betaM_le_of_sq_le (p := 4) (gn := 6) (by omega) (by omega) (by norm_num) (by norm_num)
      have htail := hemi_tail_bound (d := 6) (g := 3) (a := 25 / 4) (s := 3) (R₀ := 47)
        (Mu := 2261 / 100000) (Mv := 108 / 3125) (L := Λ)
        (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hΛ
        (by norm_num) hMu hMv
        (by rw [show (6 - 2 : ℕ) = 4 by rfl, hIv]; norm_num)
        (by rw [show (6 - 2 : ℕ) = 4 by rfl, show (6 - 1 : ℕ) = 5 by rfl, hIu, hIv]; norm_num)
        (by rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith)
      have htail' : ∑ l ∈ Finset.Icc 1 (Nat.sqrt ⌊Λ⌋₊),
            (if (hemiEig 6 l : ℝ) ≤ Λ then
              (hemiMult 6 l : ℝ) * (Λ + 25 / 4 - (hemiEig 6 l : ℝ)) ^ (((1 : ℕ) : ℝ) * ((6 : ℕ) : ℝ) / 2)
            else 0) ≤
          rieszCl (((6 : ℕ) : ℝ)) (hemisphereVol 6) 1 (((1 : ℕ) : ℝ) * ((6 : ℕ) : ℝ) / 2) (Λ + 3) := by
        simpa only [Nat.cast_one, one_mul, show ((6 : ℕ) : ℝ) / 2 = 3 by norm_num] using htail
      exact hemiCount_succ_le_of_tail (d := 6) (n := 1) (a := 25 / 4) (s := 3) (by omega) le_rfl
        (by norm_num) (by norm_num) hΛ hprev htail'
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 1
    · subst hk1; exact hbase
    · have hk2 : 2 ≤ k := by omega
      have hprev := ih hk2
      have hR : ∀ τ : ℝ, 0 ≤ τ → hemiRiesz 6 ((k : ℝ) * (6 : ℝ) / 2) τ ≤
          rieszCl (6 : ℝ) (hemisphereVol 6) 1 ((k : ℝ) * (6 : ℝ) / 2) τ :=
        hemiRiesz_lift_pos (d := 6) (γ₁ := 6) (by omega) (by norm_num)
          (by have hk_r : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2; linarith) hemi_d6_R6
      exact hemi_propagate_shifted (d := 6) (n := k) (s := 3) (by omega) (by omega) (by norm_num) hprev hR

/-- **`d = 6`, ALL `n ≥ 11`**: `hemiCount 6 n Λ ≤ hemiWeyl 6 n Λ` for all `Λ ≥ 0`. -/
theorem hemi_d6_ge11 :
    ∀ n : ℕ, 11 ≤ n → ∀ Λ : ℝ, 0 ≤ Λ → hemiCount 6 n Λ ≤ hemiWeyl 6 n Λ := by
  have hbase : ∀ Λ : ℝ, 0 ≤ Λ → hemiCount 6 11 Λ ≤ hemiWeyl 6 11 Λ := by
    intro Λ hΛ
    by_cases hle : Λ ≤ 5617
    · exact hemiCount_d6_n11_finite (hemi_d6_ge2_shift3 10 (by omega)) Λ hΛ hle
    · push Not at hle
      have hIu : betaI 5 30 = 1 / 32736 := by
        rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, betaI_nat_double]
        have hnat : 32736 * (2 ^ 30 * Nat.factorial 30) = ∏ j ∈ Finset.range 31, (5 + 1 + 2 * j) := by
          decide
        have hreal : (32736 : ℝ) * ((2 : ℝ) ^ 30 * (Nat.factorial 30 : ℝ)) =
            ((∏ j ∈ Finset.range 31, (5 + 1 + 2 * j) : ℕ) : ℝ) := by exact_mod_cast hnat
        have hpos : (0 : ℝ) < ((∏ j ∈ Finset.range 31, (5 + 1 + 2 * j) : ℕ) : ℝ) := by
          rw [← hreal]
          have : (0 : ℝ) < (Nat.factorial 30 : ℝ) := by exact_mod_cast Nat.factorial_pos 30
          positivity
        rw [div_eq_div_iff hpos.ne' (by norm_num)]
        linarith
      have hIv : 11707 / 100000000 ≤ betaI 4 30 := by
        rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, betaI_nat_double]
        have hnat : 11707 * (∏ j ∈ Finset.range 31, (4 + 1 + 2 * j)) ≤
            100000000 * (2 ^ 30 * Nat.factorial 30) := by decide
        have hreal : (11707 : ℝ) * ((∏ j ∈ Finset.range 31, (4 + 1 + 2 * j) : ℕ) : ℝ) ≤
            100000000 * ((2 : ℝ) ^ 30 * (Nat.factorial 30 : ℝ)) := by exact_mod_cast hnat
        have hpos : (0 : ℝ) < ((∏ j ∈ Finset.range 31, (4 + 1 + 2 * j) : ℕ) : ℝ) := by
          have : 0 < ∏ j ∈ Finset.range 31, (4 + 1 + 2 * j) := by decide
          exact_mod_cast this
        rw [div_le_div_iff₀ (by norm_num) hpos]
        linarith
      have hMu : betaM 5 30 ≤ 1487 / 10000000 := by
        rw [show (30 : ℝ) = ((60 : ℕ) : ℝ) / 2 by norm_num]
        exact betaM_le_of_sq_le (p := 5) (gn := 60) (by omega) (by omega) (by norm_num) (by norm_num)
      have hMv : betaM 4 30 ≤ 141 / 250000 := by
        rw [show (30 : ℝ) = ((60 : ℕ) : ℝ) / 2 by norm_num]
        exact betaM_le_of_sq_le (p := 4) (gn := 60) (by omega) (by omega) (by norm_num) (by norm_num)
      have htail := hemi_tail_bound (d := 6) (g := 30) (a := 3) (s := 0) (R₀ := 75)
        (Mu := 1487 / 10000000) (Mv := 141 / 250000) (L := Λ)
        (by omega) (by norm_num) (by norm_num) le_rfl (by norm_num) hΛ
        (by norm_num) hMu hMv
        (by rw [show (6 - 2 : ℕ) = 4 by rfl]; linarith)
        (by rw [show (6 - 2 : ℕ) = 4 by rfl, show (6 - 1 : ℕ) = 5 by rfl, hIu]; norm_num; linarith)
        (by rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith)
      have hg_eq : ((10 : ℕ) : ℝ) * ((6 : ℕ) : ℝ) / 2 = 30 := by norm_num
      rw [← hg_eq] at htail
      have hres := hemiCount_succ_le_of_tail (d := 6) (n := 10) (a := 3) (s := 0) (by omega) (by omega)
        (by norm_num) le_rfl hΛ (hemi_d6_ge2_shift3 10 (by omega)) htail
      simpa only [add_zero] using hres
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk10 : k = 10
    · subst hk10; exact hbase
    · have hk11 : 11 ≤ k := by omega
      have hprev := ih hk11
      have hprev0 : ∀ u : ℝ, 0 ≤ u → hemiCount 6 k u ≤ hemiWeyl 6 k (u + 0) := by
        simpa only [add_zero] using hprev
      have hR : ∀ τ : ℝ, 0 ≤ τ → hemiRiesz 6 ((k : ℝ) * (6 : ℝ) / 2) τ ≤
          rieszCl (6 : ℝ) (hemisphereVol 6) 1 ((k : ℝ) * (6 : ℝ) / 2) τ :=
        hemiRiesz_lift_pos (d := 6) (γ₁ := 6) (by omega) (by norm_num)
          (by have hk_r : (11 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk11; linarith) hemi_d6_R6
      have hstep := hemi_propagate_shifted (d := 6) (n := k) (s := 0) (by omega) (by omega) le_rfl hprev0 hR
      simpa only [add_zero] using hstep

/-! ### Part 4: Master Sharp Threshold Classification Theorem (`1, 2, 2, 3, 11, none`) -/

/-- **Theorem B (Sharp Dirichlet Polya Classification for Unit Round Hemispheres `(S^d_+)^n`)**:
Complete sharp threshold table `n_0(S^d_+)` for ALL dimensions `d ≥ 2`:
- `d = 2`: `n_0 = 1` (holds for all `n ≥ 1`)
- `d = 3`: `n_0 = 2` (fails at `n = 1`, holds for all `n ≥ 2`)
- `d = 4`: `n_0 = 2` (fails at `n = 1`, holds for all `n ≥ 2`)
- `d = 5`: `n_0 = 3` (fails at `n = 1, 2`, holds for all `n ≥ 3`)
- `d = 6`: `n_0 = 11` (fails for all `1 ≤ n ≤ 10`, holds for all `n ≥ 11`)
- `d ≥ 7`: `n_0 = none` (fails for EVERY `n ≥ 1`, with strict heat-trace violation at `t = 1/2`). -/
theorem hemisphere_sharp_threshold_table :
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
  ⟨hemi_d2_all_n,
   ⟨hemi_d3_n1_fails, hemi_d3_ge2⟩,
   ⟨hemi_d4_n1_fails, hemi_d4_ge2⟩,
   ⟨hemi_d5_n1_fails, hemi_d5_n2_fails, hemi_d5_ge3⟩,
   ⟨fun _ h1 h10 => hemi_d6_le10_fails h1 h10, hemi_d6_ge11⟩,
   fun _ hd => ⟨hemi_heat_trace_violation_ge7 hd, fun _ hn => hemisphere_dirichlet_fails_ge7_all_n hd hn⟩⟩

end CurvedTensorPowerPolya
