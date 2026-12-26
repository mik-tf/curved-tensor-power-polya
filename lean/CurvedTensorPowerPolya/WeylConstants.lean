module

public import Mathlib

@[expose] public section

/-!
# Semiclassical Weyl Constants, Laplace Identities, and Gamma Ratio Bounds

This module provides the shared analytic foundation for Curved-Manifold Tensor-Power Polya
(`Curved-Manifold Tensor-Power Polya and the Sharp Hemisphere Classification`):
1. Semiclassical Riesz-mean constants `L γ m`, Weyl counting function `weyl`,
   classical Riesz means `rieszCl`, classical heat trace `clHeat`, and unit hemisphere
   volume `hemisphereVol`.
2. Exact Gamma ratio bounds from log-convexity of `Gamma`, plus general real Beta lifting
   from any order `γ₁ ≥ 0` to any `γ₂ > γ₁`.
3. Exact Laplace transform of the Weyl counting function `laplace_weyl`, Laplace
   domination `weyl_le_exp_mul_clHeat`, and elementary Chernoff-Weyl comparison
   `chernoff_clHeat_le_weyl`.
4. Exact rational bounds on `π` and `e` from Mathlib.
-/

namespace CurvedTensorPowerPolya

open Real MeasureTheory

/-- Positive part `x_+ = max x 0`. -/
def posPart (x : ℝ) : ℝ := max x 0

theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_right x 0

theorem posPart_eq_self {x : ℝ} (hx : 0 ≤ x) : posPart x = x := max_eq_left hx

theorem posPart_eq_zero {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := max_eq_right hx

theorem posPart_mono {x y : ℝ} (h : x ≤ y) : posPart x ≤ posPart y :=
  max_le_max_right 0 h

/-- Shift composition: `((Λ - U)_+ - s)_+ = (Λ - (U + s))_+` for `s ≥ 0`. -/
theorem posPart_sub_posPart {Λ U s : ℝ} (hs : 0 ≤ s) :
    posPart (posPart (Λ - U) - s) = posPart (Λ - (U + s)) := by
  unfold posPart
  by_cases h : 0 ≤ Λ - U
  · rw [max_eq_left h]
    congr 1; ring
  · push Not at h
    rw [max_eq_right h.le]
    have h1 : (0 : ℝ) - s ≤ 0 := by linarith
    have h2 : Λ - (U + s) ≤ 0 := by linarith
    rw [max_eq_right h1, max_eq_right h2]

/-- The semiclassical Riesz-mean constant `L_{γ, m}`. -/
noncomputable def L (γ m : ℝ) : ℝ :=
  Gamma (γ + 1) / ((4 * π) ^ (m / 2) * Gamma (γ + 1 + m / 2))

/-- The semiclassical Weyl counting function `W(M^n; Λ) = L_{0, n d} V^n Λ^(n d / 2)`. -/
noncomputable def weyl (d V : ℝ) (n : ℕ) (Λ : ℝ) : ℝ :=
  L 0 ((n : ℝ) * d) * V ^ n * Λ ^ ((n : ℝ) * d / 2)

/-- The semiclassical Riesz mean `R_γ^{cl}(M^n; Λ) = L_{γ, n d} V^n Λ^(γ + n d / 2)`. -/
noncomputable def rieszCl (d V : ℝ) (n : ℕ) (γ Λ : ℝ) : ℝ :=
  L γ ((n : ℝ) * d) * V ^ n * Λ ^ (γ + (n : ℝ) * d / 2)

/-- The classical heat trace `cl(t) = V * (4 π t)^(-d / 2)`. -/
noncomputable def clHeat (d V : ℝ) (t : ℝ) : ℝ :=
  V * (4 * π * t) ^ (-d / 2)

/-- Volume of the unit round hemisphere `S^d_+` written in Gamma-factorial form:
`|S^d_+| = (4 π)^(d / 2) * Γ(1 + d / 2) / d!`. -/
noncomputable def hemisphereVol (d : ℕ) : ℝ :=
  (4 * π) ^ ((d : ℝ) / 2) * Gamma (1 + (d : ℝ) / 2) / (Nat.factorial d : ℝ)

theorem hemisphereVol_pos (d : ℕ) : 0 < hemisphereVol d := by
  unfold hemisphereVol
  have hG : 0 < Gamma (1 + (d : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  have hf : (0 : ℝ) < (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
  positivity

theorem clHeat_pos {d V t : ℝ} (hV : 0 < V) (ht : 0 < t) : 0 < clHeat d V t := by
  unfold clHeat
  positivity

theorem L_pos {γ m : ℝ} (hγ : 0 ≤ γ) (hm : 0 ≤ m) : 0 < L γ m := by
  unfold L
  have h1 : 0 < Gamma (γ + 1) := Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Gamma (γ + 1 + m / 2) := Gamma_pos_of_pos (by linarith)
  positivity

theorem L_zero_right {γ : ℝ} (hγ : 0 ≤ γ) : L γ 0 = 1 := by
  unfold L
  have h1 : Gamma (γ + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  simp [h1]

/-- Exact Beta-lifting product rule: `L_{γ, a} * L_{γ + a/2, b} = L_{γ, a + b}`. -/
theorem L_mul {γ a b : ℝ} (hγ : 0 ≤ γ) (ha : 0 ≤ a) :
    L γ a * L (γ + a / 2) b = L γ (a + b) := by
  unfold L
  have h4 : (0 : ℝ) < 4 * π := by positivity
  have h1 : Gamma (γ + 1 + a / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have e1 : γ + a / 2 + 1 = γ + 1 + a / 2 := by ring
  have e2 : γ + 1 + a / 2 + b / 2 = γ + 1 + (a + b) / 2 := by ring
  have e3 : (4 * π) ^ ((a + b) / 2) = (4 * π) ^ (a / 2) * (4 * π) ^ (b / 2) := by
    rw [← rpow_add h4]; congr 1; ring
  have hp : (4 * π) ^ (a / 2) ≠ 0 := (rpow_pos_of_pos h4 _).ne'
  rw [e1, e2, e3]
  field_simp

theorem L_one_eq_L_zero_div {D : ℝ} (hD : 0 ≤ D) : L 1 D = L 0 D / (1 + D / 2) := by
  unfold L
  have h2 : Gamma ((1 : ℝ) + 1) = 1 := by
    rw [Gamma_add_one one_ne_zero, Gamma_one, one_mul]
  have h3 : Gamma ((1 : ℝ) + 1 + D / 2) = (1 + D / 2) * Gamma (1 + D / 2) := by
    rw [show (1 : ℝ) + 1 + D / 2 = (1 + D / 2) + 1 by ring, Gamma_add_one (by positivity)]
  rw [h2, h3, zero_add, Gamma_one]
  have hG : Gamma (1 + D / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have h4 : ((4 : ℝ) * π) ^ (D / 2) ≠ 0 := (rpow_pos_of_pos (by positivity) _).ne'
  field_simp

/-- Telescoping identity: `L_{0, d} * L_{d/2, (n-1)d} = L_{0, n d}`. -/
theorem L_regimeB_main {d : ℝ} (hd : 0 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    L 0 d * L (d / 2) (((n - 1 : ℕ) : ℝ) * d) = L 0 ((n : ℝ) * d) := by
  have h := L_mul (γ := 0) (a := d) (b := ((n - 1 : ℕ) : ℝ) * d) le_rfl hd
  rw [zero_add] at h
  rw [h, Nat.cast_sub hn, Nat.cast_one]
  congr 1; ring

theorem L_mixed_product {d m : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    L 0 ((n : ℝ) * d) * L ((n : ℝ) * d / 2) m = L 0 ((n : ℝ) * d + m) := by
  have h := L_mul (γ := 0) (a := (n : ℝ) * d) (b := m) le_rfl (by positivity)
  simpa only [zero_add] using h

theorem weyl_nonneg {d V : ℝ} (hd : 0 ≤ d) (hV : 0 ≤ V) (n : ℕ) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    0 ≤ weyl d V n Λ := by
  unfold weyl
  have hL : 0 < L 0 ((n : ℝ) * d) := L_pos le_rfl (by positivity)
  positivity

theorem weyl_pos {d V : ℝ} (hd : 0 ≤ d) (hV : 0 < V) (n : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) :
    0 < weyl d V n Λ := by
  unfold weyl
  have hL : 0 < L 0 ((n : ℝ) * d) := L_pos le_rfl (by positivity)
  positivity

theorem weyl_zero {d V : ℝ} (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) :
    weyl d V n 0 = 0 := by
  unfold weyl
  have hexp : (n : ℝ) * d / 2 ≠ 0 := by
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  rw [zero_rpow hexp, mul_zero]

theorem weyl_mono {d V : ℝ} (hd : 0 ≤ d) (hV : 0 ≤ V) (n : ℕ)
    {Λ₁ Λ₂ : ℝ} (h1 : 0 ≤ Λ₁) (h12 : Λ₁ ≤ Λ₂) :
    weyl d V n Λ₁ ≤ weyl d V n Λ₂ := by
  unfold weyl
  have hL : 0 ≤ L 0 ((n : ℝ) * d) := (L_pos le_rfl (by positivity)).le
  have hpow : Λ₁ ^ ((n : ℝ) * d / 2) ≤ Λ₂ ^ ((n : ℝ) * d / 2) :=
    rpow_le_rpow h1 h12 (by positivity)
  have hcoeff : 0 ≤ L 0 ((n : ℝ) * d) * V ^ n := by positivity
  exact mul_le_mul_of_nonneg_left hpow hcoeff

/-- Exact simplified formula for the Weyl counting function of `(S^d_+)^n`:
`(4 π)^(n d / 2)` cancels completely. -/
theorem weyl_hemisphere_eq (d n : ℕ) (Λ : ℝ) :
    weyl (d : ℝ) (hemisphereVol d) n Λ =
      (Gamma (1 + (d : ℝ) / 2) / (Nat.factorial d : ℝ)) ^ n *
        Λ ^ ((n : ℝ) * (d : ℝ) / 2) / Gamma (1 + (n : ℝ) * (d : ℝ) / 2) := by
  unfold weyl L hemisphereVol
  rw [zero_add, Gamma_one]
  have h4 : (0 : ℝ) < 4 * π := by positivity
  have h4pow : ((4 * π) ^ ((d : ℝ) / 2)) ^ n = (4 * π) ^ ((n : ℝ) * (d : ℝ) / 2) := by
    rw [← rpow_natCast, ← rpow_mul h4.le]
    congr 1; ring
  have h4ne : (4 * π) ^ ((n : ℝ) * (d : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos h4 _).ne'
  have hGne : Gamma (1 + (n : ℝ) * (d : ℝ) / 2) ≠ 0 :=
    (Gamma_pos_of_pos (by positivity)).ne'
  have hdiv : ((4 * π) ^ ((d : ℝ) / 2) * Gamma (1 + (d : ℝ) / 2) / (Nat.factorial d : ℝ)) ^ n =
      (4 * π) ^ ((n : ℝ) * (d : ℝ) / 2) *
        (Gamma (1 + (d : ℝ) / 2) / (Nat.factorial d : ℝ)) ^ n := by
    rw [mul_div_assoc, mul_pow, h4pow]
  rw [hdiv]
  field_simp

/-- Exact simplified formula for the classical Riesz mean of `S^d_+`:
`(4 π)^(d / 2)` cancels completely. -/
theorem rieszCl_hemisphere_eq (d : ℕ) (γ Λ : ℝ) :
    rieszCl (d : ℝ) (hemisphereVol d) 1 γ Λ =
      (Gamma (1 + (d : ℝ) / 2) / (Nat.factorial d : ℝ)) *
        (Gamma (γ + 1) / Gamma (γ + 1 + (d : ℝ) / 2)) *
        Λ ^ (γ + (d : ℝ) / 2) := by
  unfold rieszCl L hemisphereVol
  simp only [Nat.cast_one, one_mul, pow_one]
  have h4 : (0 : ℝ) < 4 * π := by positivity
  have h4ne : (4 * π) ^ ((d : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos h4 _).ne'
  have hfne : (Nat.factorial d : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
  field_simp

/-! ### Log-convexity of Gamma and exact Gamma ratio bounds -/

/-- Upper Gamma ratio bound from log-convexity of `Γ`:
`Γ(x) / Γ(x - t) ≤ x^t` for `x - t > 0` and `t ≥ 0`. -/
theorem Gamma_div_Gamma_le {x t : ℝ} (hxt : 0 < x - t) (ht : 0 ≤ t) :
    Gamma x / Gamma (x - t) ≤ x ^ t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [sub_zero, rpow_zero, div_self (Gamma_pos_of_pos (by linarith)).ne']
  · have hx : 0 < x := by linarith
    have hGx : 0 < Gamma x := Gamma_pos_of_pos hx
    have hGxt : 0 < Gamma (x - t) := Gamma_pos_of_pos hxt
    have hconv := Real.convexOn_log_Gamma
    have hslope := hconv.secant_mono (a := x) (x := x - t) (y := x + 1)
      (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hxt) (Set.mem_Ioi.mpr (by linarith))
      (by linarith) (by linarith) (by linarith)
    simp only [Function.comp_apply] at hslope
    have hsub1 : x - t - x = -t := by ring
    have hsub2 : x + 1 - x = 1 := by ring
    rw [hsub1, hsub2, div_one] at hslope
    have hstep : log (Gamma (x + 1)) - log (Gamma x) = log x := by
      rw [Gamma_add_one hx.ne', log_mul hx.ne' hGx.ne']
      ring
    rw [hstep] at hslope
    have hlog : log (Gamma x) - log (Gamma (x - t)) ≤ t * log x := by
      have hmul : (log (Gamma (x - t)) - log (Gamma x)) / (-t)
          = (log (Gamma x) - log (Gamma (x - t))) / t := by
        field_simp
        ring
      rw [hmul, div_le_iff₀ ht_pos] at hslope
      linarith
    rw [← log_div hGx.ne' hGxt.ne', ← log_rpow hx] at hlog
    exact (log_le_log_iff (div_pos hGx hGxt) (rpow_pos_of_pos hx t)).mp hlog

/-- Lower Gamma ratio bound from log-convexity of `Γ`:
`(x - t - 1)^t ≤ Γ(x) / Γ(x - t)` for `x - t > 1` and `t ≥ 0`. -/
theorem le_Gamma_div_Gamma {x t : ℝ} (hxt : 1 < x - t) (ht : 0 ≤ t) :
    (x - t - 1) ^ t ≤ Gamma x / Gamma (x - t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [sub_zero, rpow_zero, div_self (Gamma_pos_of_pos (by linarith)).ne']
  · have hx : 0 < x := by linarith
    have hxt0 : 0 < x - t := by linarith
    have hxt1 : 0 < x - t - 1 := by linarith
    have hGx : 0 < Gamma x := Gamma_pos_of_pos hx
    have hGxt : 0 < Gamma (x - t) := Gamma_pos_of_pos hxt0
    have hconv := Real.convexOn_log_Gamma
    have hslope := hconv.secant_mono (a := x - t) (x := x - t - 1) (y := x)
      (Set.mem_Ioi.mpr hxt0) (Set.mem_Ioi.mpr hxt1) (Set.mem_Ioi.mpr hx)
      (by linarith) (by linarith) (by linarith)
    simp only [Function.comp_apply] at hslope
    have hsub1 : x - t - 1 - (x - t) = -1 := by ring
    have hsub2 : x - (x - t) = t := by ring
    rw [hsub1, hsub2] at hslope
    have hstep : (log (Gamma (x - t - 1)) - log (Gamma (x - t))) / (-1) = log (x - t - 1) := by
      have hG : Gamma (x - t) = (x - t - 1) * Gamma (x - t - 1) := by
        have h := Gamma_add_one hxt1.ne'
        rwa [sub_add_cancel] at h
      rw [hG, log_mul hxt1.ne' (Gamma_pos_of_pos hxt1).ne']
      ring
    rw [hstep, le_div_iff₀ ht_pos] at hslope
    have hlog : log ((x - t - 1) ^ t) ≤ log (Gamma x / Gamma (x - t)) := by
      rw [log_rpow hxt1, log_div hGx.ne' hGxt.ne']
      linarith
    exact (log_le_log_iff (rpow_pos_of_pos hxt1 t) (div_pos hGx hGxt)).mp hlog

/-- Exact formula for the ratio `L_{γ, D - k} / L_{γ, D}`. -/
theorem L_div_L_eq {γ D k : ℝ} (hγ : 0 ≤ γ) (hD : 0 ≤ D) (hkD : k ≤ D) :
    L γ (D - k) / L γ D =
      (4 * π) ^ (k / 2) * (Gamma (γ + 1 + D / 2) / Gamma (γ + 1 + (D - k) / 2)) := by
  unfold L
  have h4 : (0 : ℝ) < 4 * π := by positivity
  have hG1 : Gamma (γ + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Gamma (γ + 1 + D / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hG3 : Gamma (γ + 1 + (D - k) / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hpow : (4 * π) ^ (D / 2) = (4 * π) ^ ((D - k) / 2) * (4 * π) ^ (k / 2) := by
    rw [← rpow_add h4]; congr 1; ring
  have hp1 : (4 * π) ^ ((D - k) / 2) ≠ 0 := (rpow_pos_of_pos h4 _).ne'
  have hp2 : (4 * π) ^ (k / 2) ≠ 0 := (rpow_pos_of_pos h4 _).ne'
  rw [hpow]
  field_simp

/-- Upper bound on the semiclassical ratio `L_{γ, D - k} / L_{γ, D}`. -/
theorem L_div_L_le {γ D k : ℝ} (hγ : 0 ≤ γ) (hD : 0 ≤ D) (hk : 0 ≤ k) (hkD : k ≤ D) :
    L γ (D - k) / L γ D ≤ (2 * π * (D + 2 * γ + 2)) ^ (k / 2) := by
  rw [L_div_L_eq hγ hD hkD]
  have hxt : (γ + 1 + D / 2) - k / 2 = γ + 1 + (D - k) / 2 := by ring
  have hgam : Gamma (γ + 1 + D / 2) / Gamma (γ + 1 + (D - k) / 2) ≤ (γ + 1 + D / 2) ^ (k / 2) := by
    have h1 := Gamma_div_Gamma_le (x := γ + 1 + D / 2) (t := k / 2) (by linarith) (by linarith)
    rwa [hxt] at h1
  calc (4 * π) ^ (k / 2) * (Gamma (γ + 1 + D / 2) / Gamma (γ + 1 + (D - k) / 2))
      ≤ (4 * π) ^ (k / 2) * (γ + 1 + D / 2) ^ (k / 2) := by gcongr
    _ = ((4 * π) * (γ + 1 + D / 2)) ^ (k / 2) := by
        rw [← mul_rpow (by positivity) (by linarith)]
    _ = (2 * π * (D + 2 * γ + 2)) ^ (k / 2) := by congr 1; ring

/-! ### Exact real Beta integral and general Aizenman-Lieb lifting identity -/

/-- Real scaled Beta integral derived from Mathlib's `Complex.Gamma_mul_Gamma_eq_betaIntegral`. -/
theorem real_beta_integral_scaled {s t a : ℝ} (hs : 0 < s) (ht : 0 < t) (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, x ^ (s - 1) * (a - x) ^ (t - 1) =
      a ^ (s + t - 1) * (Gamma s * Gamma t / Gamma (s + t)) := by
  have hC := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (s : ℂ)) (t := (t : ℂ))
    (by simp [hs]) (by simp [ht])
  have hsc := Complex.betaIntegral_scaled (s := (s : ℂ)) (t := (t : ℂ)) ha
  have hGst : Complex.Gamma ((s : ℂ) + (t : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Gamma_pos_of_pos (by linarith)).ne'
  have hbeta : Complex.betaIntegral (s : ℂ) (t : ℂ) =
      Complex.Gamma (s : ℂ) * Complex.Gamma (t : ℂ) / Complex.Gamma ((s : ℂ) + (t : ℂ)) := by
    rw [eq_div_iff hGst, mul_comm, hC]
  rw [hbeta] at hsc
  have hcast : ∀ x ∈ Set.Ioc (0 : ℝ) a,
      ((x ^ (s - 1) * (a - x) ^ (t - 1) : ℝ) : ℂ) =
        (x : ℂ) ^ ((s : ℂ) - 1) * ((a : ℂ) - (x : ℂ)) ^ ((t : ℂ) - 1) := by
    intro x hx
    push_cast
    congr 1
    · rw [Complex.ofReal_cpow hx.1.le]; push_cast; rfl
    · rw [← Complex.ofReal_sub, Complex.ofReal_cpow (sub_nonneg.mpr hx.2)]; push_cast; rfl
  have hint_eq : ((∫ x in (0 : ℝ)..a, x ^ (s - 1) * (a - x) ^ (t - 1) : ℝ) : ℂ) =
      ∫ x in (0 : ℝ)..a, (x : ℂ) ^ ((s : ℂ) - 1) * ((a : ℂ) - (x : ℂ)) ^ ((t : ℂ) - 1) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [intervalIntegral.integral_of_le ha.le]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcast
  rw [hsc] at hint_eq
  have hrhs : ((a : ℂ) ^ ((s : ℂ) + (t : ℂ) - 1) *
      (Complex.Gamma (s : ℂ) * Complex.Gamma (t : ℂ) / Complex.Gamma ((s : ℂ) + (t : ℂ)))) =
      ((a ^ (s + t - 1) * (Gamma s * Gamma t / Gamma (s + t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul,
      ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
      Complex.ofReal_add, Complex.ofReal_cpow ha.le]
    push_cast; rfl
  rw [hrhs] at hint_eq
  exact Complex.ofReal_injective hint_eq

/-- Integrability of the general Beta lifting kernel on `[a, τ]` for `a < τ`. -/
theorem beta_kernel_integrable_general_right {γ₁ γ₂ m a τ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ < γ₂) (hm : 0 ≤ m) (_hτa : a < τ) :
    IntervalIntegrable (fun u : ℝ => (τ - u) ^ (γ₂ - γ₁ - 1) * posPart (u - a) ^ (γ₁ + m / 2))
      volume a τ := by
  have h1 : IntervalIntegrable (fun u : ℝ => (τ - u) ^ (γ₂ - γ₁ - 1)) volume a τ := by
    have hpow := intervalIntegral.intervalIntegrable_rpow' (r := γ₂ - γ₁ - 1) (by linarith)
      (a := (0 : ℝ)) (b := τ - a)
    have hsub := hpow.comp_sub_left τ
    simpa only [sub_zero, sub_sub_cancel] using hsub.symm
  have hcont : ContinuousOn (fun u : ℝ => posPart (u - a) ^ (γ₁ + m / 2)) (Set.uIcc a τ) := by
    rcases eq_or_lt_of_le (by linarith : 0 ≤ γ₁ + m / 2) with h0 | hpos
    · rw [← h0]; simp_rw [rpow_zero]; exact continuousOn_const
    · have hbase : Continuous (fun u : ℝ => posPart (u - a)) := by
        unfold posPart; fun_prop
      exact (hbase.rpow_const fun _ => Or.inr hpos.le).continuousOn
  exact h1.mul_continuousOn hcont

/-- Integrability of the general Beta lifting kernel on `[0, τ]` when `γ₁ + m / 2 > 0`. -/
theorem beta_kernel_integrable_general {γ₁ γ₂ m a τ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ < γ₂) (hm : 0 ≤ m) (hexp : 0 < γ₁ + m / 2)
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) :
    IntervalIntegrable (fun u : ℝ => (τ - u) ^ (γ₂ - γ₁ - 1) * posPart (u - a) ^ (γ₁ + m / 2))
      volume 0 τ := by
  by_cases hτa : τ ≤ a
  · have hcongr : Set.EqOn
        (fun u : ℝ => (τ - u) ^ (γ₂ - γ₁ - 1) * posPart (u - a) ^ (γ₁ + m / 2))
        (fun _ : ℝ => (0 : ℝ)) (Set.uIoc 0 τ) := by
      intro u hu
      rw [Set.uIoc_of_le hτ] at hu
      have h1 : posPart (u - a) = 0 := posPart_eq_zero (by linarith [hu.2])
      simp [h1, zero_rpow hexp.ne']
    exact (intervalIntegrable_const (c := (0 : ℝ))).congr hcongr.symm
  · push Not at hτa
    have h1_int : IntervalIntegrable
        (fun u : ℝ => (τ - u) ^ (γ₂ - γ₁ - 1) * posPart (u - a) ^ (γ₁ + m / 2))
        volume 0 a := by
      have hcongr : Set.EqOn
          (fun u : ℝ => (τ - u) ^ (γ₂ - γ₁ - 1) * posPart (u - a) ^ (γ₁ + m / 2))
          (fun _ : ℝ => (0 : ℝ)) (Set.uIoc 0 a) := by
        intro u hu
        rw [Set.uIoc_of_le ha] at hu
        have h1 : posPart (u - a) = 0 := posPart_eq_zero (by linarith [hu.2])
        simp [h1, zero_rpow hexp.ne']
      exact (intervalIntegrable_const (c := (0 : ℝ))).congr hcongr.symm
    exact h1_int.trans (beta_kernel_integrable_general_right hγ₁ hγ hm hτa)

/-- Exact Aizenman-Lieb Beta lifting identity on `[0, τ]` for any orders `0 ≤ γ₁ < γ₂`
and `γ₁ + m / 2 > 0`:
`(Γ(γ₂ + 1) / (Γ(γ₁ + 1) * Γ(γ₂ - γ₁))) ∫_0^τ (τ - u)^(γ₂ - γ₁ - 1) (u - a)_+^(γ₁ + m / 2) du
  = (L_{γ₂, m} / L_{γ₁, m}) (τ - a)_+^(γ₂ + m / 2)`. -/
theorem beta_integral_lifting_general {γ₁ γ₂ m a τ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ < γ₂) (hm : 0 ≤ m) (hexp : 0 < γ₁ + m / 2)
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) :
    (Gamma (γ₂ + 1) / (Gamma (γ₁ + 1) * Gamma (γ₂ - γ₁))) *
      ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ₂ - γ₁ - 1) * posPart (u - a) ^ (γ₁ + m / 2) =
      (L γ₂ m / L γ₁ m) * posPart (τ - a) ^ (γ₂ + m / 2) := by
  by_cases hτa : τ ≤ a
  · have hzero : posPart (τ - a) = 0 := posPart_eq_zero (by linarith)
    rw [hzero, zero_rpow (by linarith), mul_zero]
    have hint : ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ₂ - γ₁ - 1) * posPart (u - a) ^ (γ₁ + m / 2) = 0 := by
      rw [intervalIntegral.integral_of_le hτ]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      have h1 : posPart (u - a) = 0 := posPart_eq_zero (by linarith [hu.2])
      rw [h1, zero_rpow hexp.ne', mul_zero]
    rw [hint, mul_zero]
  · push Not at hτa
    have hpos : 0 < τ - a := by linarith
    have hint_zero :
        ∫ u in (0 : ℝ)..a, (τ - u) ^ (γ₂ - γ₁ - 1) * posPart (u - a) ^ (γ₁ + m / 2) = 0 := by
      rw [intervalIntegral.integral_of_le ha]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      have h1 : posPart (u - a) = 0 := posPart_eq_zero (by linarith [hu.2])
      rw [h1, zero_rpow hexp.ne', mul_zero]
    have h1_int : IntervalIntegrable
        (fun u : ℝ => (τ - u) ^ (γ₂ - γ₁ - 1) * posPart (u - a) ^ (γ₁ + m / 2))
        volume 0 a := by
      have hcongr : Set.EqOn
          (fun u : ℝ => (τ - u) ^ (γ₂ - γ₁ - 1) * posPart (u - a) ^ (γ₁ + m / 2))
          (fun _ : ℝ => (0 : ℝ)) (Set.uIoc 0 a) := by
        intro u hu
        rw [Set.uIoc_of_le ha] at hu
        have h1 : posPart (u - a) = 0 := posPart_eq_zero (by linarith [hu.2])
        simp [h1, zero_rpow hexp.ne']
      exact (intervalIntegrable_const (c := (0 : ℝ))).congr hcongr.symm
    have h2_int := beta_kernel_integrable_general_right hγ₁ hγ hm hτa
    rw [← intervalIntegral.integral_add_adjacent_intervals h1_int h2_int, hint_zero, zero_add]
    have hchange : ∫ u in a..τ, (τ - u) ^ (γ₂ - γ₁ - 1) * posPart (u - a) ^ (γ₁ + m / 2) =
        ∫ x in (0 : ℝ)..(τ - a),
          x ^ ((γ₁ + 1 + m / 2) - 1) * ((τ - a) - x) ^ ((γ₂ - γ₁) - 1) := by
      have h1 := intervalIntegral.integral_comp_sub_right
        (f := fun x : ℝ => x ^ ((γ₁ + 1 + m / 2) - 1) * ((τ - a) - x) ^ ((γ₂ - γ₁) - 1))
        (a := a) (b := τ) a
      rw [sub_self] at h1
      rw [← h1, intervalIntegral.integral_of_le hτa.le, intervalIntegral.integral_of_le hτa.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      rw [posPart_eq_self (by linarith [hu.1])]
      have e1 : γ₁ + 1 + m / 2 - 1 = γ₁ + m / 2 := by ring
      have e3 : τ - a - (u - a) = τ - u := by ring
      rw [e1, e3, mul_comm]
    rw [hchange, real_beta_integral_scaled (by linarith) (by linarith) hpos,
      posPart_eq_self hpos.le]
    have hexp2 : (γ₁ + 1 + m / 2) + (γ₂ - γ₁) - 1 = γ₂ + m / 2 := by ring
    rw [hexp2]
    have hcoeff :
        (Gamma (γ₂ + 1) / (Gamma (γ₁ + 1) * Gamma (γ₂ - γ₁))) *
          (Gamma (γ₁ + 1 + m / 2) * Gamma (γ₂ - γ₁) / Gamma ((γ₁ + 1 + m / 2) + (γ₂ - γ₁))) =
        L γ₂ m / L γ₁ m := by
      unfold L
      have hsum : (γ₁ + 1 + m / 2) + (γ₂ - γ₁) = γ₂ + 1 + m / 2 := by ring
      rw [hsum]
      have h4 : ((4 : ℝ) * π) ^ (m / 2) ≠ 0 := (rpow_pos_of_pos (by positivity) _).ne'
      have hG1 : Gamma (γ₁ + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
      have hGd1 : Gamma (γ₁ + 1 + m / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
      have hGd2 : Gamma (γ₂ + 1 + m / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
      have hGdiff : Gamma (γ₂ - γ₁) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
      field_simp
    calc (Gamma (γ₂ + 1) / (Gamma (γ₁ + 1) * Gamma (γ₂ - γ₁))) *
            ((τ - a) ^ (γ₂ + m / 2) *
              (Gamma (γ₁ + 1 + m / 2) * Gamma (γ₂ - γ₁) / Gamma ((γ₁ + 1 + m / 2) + (γ₂ - γ₁))))
        = ((Gamma (γ₂ + 1) / (Gamma (γ₁ + 1) * Gamma (γ₂ - γ₁))) *
            (Gamma (γ₁ + 1 + m / 2) * Gamma (γ₂ - γ₁) / Gamma ((γ₁ + 1 + m / 2) + (γ₂ - γ₁)))) *
            (τ - a) ^ (γ₂ + m / 2) := by ring
      _ = (L γ₂ m / L γ₁ m) * (τ - a) ^ (γ₂ + m / 2) := by rw [hcoeff]

/-- Exact Beta lifting for a single shifted eigenvalue `(τ - λ)_+^γ₂` from `(u - λ)_+^γ₁`:
`(Γ(γ₂ + 1) / (Γ(γ₁ + 1) * Γ(γ₂ - γ₁))) ∫_0^τ (τ - u)^(γ₂ - γ₁ - 1) (u - λ)_+^γ₁ du
  = (τ - λ)_+^γ₂` for `0 < γ₁ < γ₂` and `λ ≥ 0, τ ≥ 0`. -/
theorem beta_integral_lifting_point {γ₁ γ₂ a τ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂) (ha : 0 ≤ a) (hτ : 0 ≤ τ) :
    (Gamma (γ₂ + 1) / (Gamma (γ₁ + 1) * Gamma (γ₂ - γ₁))) *
      ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ₂ - γ₁ - 1) * posPart (u - a) ^ γ₁ =
      posPart (τ - a) ^ γ₂ := by
  have h := beta_integral_lifting_general (γ₁ := γ₁) (γ₂ := γ₂) (m := 0) (a := a) (τ := τ)
    hγ₁.le hγ le_rfl (by linarith) ha hτ
  rw [L_zero_right hγ₁.le, L_zero_right (by linarith), div_one, one_mul] at h
  simpa only [zero_div, add_zero] using h

/-- Exact Beta lifting from indicator `1_{a ≤ u}` (order `γ₁ = 0`) to `(τ - a)_+^γ`:
`γ ∫_0^τ (τ - u)^(γ - 1) 1_{a ≤ u} du = (τ - a)_+^γ` for `γ > 0, a ≥ 0, τ ≥ 0`. -/
theorem beta_integral_lifting_zero {γ a τ : ℝ} (hγ : 0 < γ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) :
    γ * ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 1) * (if a ≤ u then (1 : ℝ) else 0) =
      posPart (τ - a) ^ γ := by
  by_cases hτa : τ ≤ a
  · rw [posPart_eq_zero (by linarith), zero_rpow hγ.ne']
    have hint : ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 1) * (if a ≤ u then (1 : ℝ) else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hτ, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      have hlt : ¬ a ≤ u := not_le.mpr (lt_of_lt_of_le hu.2 hτa)
      simp [hlt]
    rw [hint, mul_zero]
  · push Not at hτa
    have hpos : 0 < τ - a := by linarith
    have h1_int : IntervalIntegrable
        (fun u : ℝ => (τ - u) ^ (γ - 1) * (if a ≤ u then (1 : ℝ) else 0)) volume 0 a := by
      have hsub : Set.EqOn (fun u : ℝ => (τ - u) ^ (γ - 1) * (if a ≤ u then (1 : ℝ) else 0))
          (fun _ : ℝ => (0 : ℝ)) (Set.Ioo 0 a) := by
        intro u hu
        simp [not_le.mpr hu.2]
      have hae : (fun u : ℝ => (τ - u) ^ (γ - 1) * (if a ≤ u then (1 : ℝ) else 0)) =ᵐ[volume.restrict (Set.Ioc 0 a)]
          (fun _ : ℝ => (0 : ℝ)) := by
        rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
        have hsing : ({a} : Set ℝ)ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]; exact measure_singleton a
        filter_upwards [hsing] with u hu hmem
        exact hsub ⟨hmem.1, lt_of_le_of_ne hmem.2 hu⟩
      have hbase : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioc 0 a) volume := integrableOn_zero
      have hleft : IntegrableOn (fun u : ℝ => (τ - u) ^ (γ - 1) * (if a ≤ u then (1 : ℝ) else 0))
          (Set.Ioc 0 a) volume := MeasureTheory.Integrable.congr hbase hae.symm
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
      exact hleft
    have h2_int : IntervalIntegrable
        (fun u : ℝ => (τ - u) ^ (γ - 1) * (if a ≤ u then (1 : ℝ) else 0)) volume a τ := by
      have hpow := (intervalIntegral.intervalIntegrable_rpow' (r := γ - 1) (by linarith)
        (a := (0 : ℝ)) (b := τ - a)).comp_sub_left τ
      have hbase : IntervalIntegrable (fun u : ℝ => (τ - u) ^ (γ - 1)) volume a τ := by
        simpa only [sub_zero, sub_sub_cancel] using hpow.symm
      refine hbase.congr fun u hu => ?_
      rw [Set.uIoc_of_le hτa.le] at hu
      simp [hu.1.le]
    have hint1 : ∫ u in (0 : ℝ)..a, (τ - u) ^ (γ - 1) * (if a ≤ u then (1 : ℝ) else 0) = 0 := by
      rw [intervalIntegral.integral_of_le ha, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      have hlt : ¬ a ≤ u := not_le.mpr hu.2
      simp [hlt]
    rw [← intervalIntegral.integral_add_adjacent_intervals h1_int h2_int, hint1, zero_add]
    have hint2 : ∫ u in a..τ, (τ - u) ^ (γ - 1) * (if a ≤ u then (1 : ℝ) else 0) =
        ∫ x in (0 : ℝ)..(τ - a), x ^ (γ - 1) := by
      have hsub := intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ (γ - 1)) τ
        (a := a) (b := τ)
      rw [sub_self] at hsub
      rw [intervalIntegral.integral_of_le hτa.le]
      have hcongr : ∫ u in Set.Ioc a τ, (τ - u) ^ (γ - 1) * (if a ≤ u then (1 : ℝ) else 0) =
          ∫ u in Set.Ioc a τ, (τ - u) ^ (γ - 1) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
        simp [hu.1.le]
      rw [hcongr, ← intervalIntegral.integral_of_le hτa.le, hsub]
    rw [hint2, integral_rpow (Or.inl (by linarith)), zero_rpow (by linarith),
      sub_zero, sub_add_cancel, posPart_eq_self hpos.le]
    field_simp

/-! ### Exact Laplace transform of the Weyl counting function -/

/-- Exact Laplace integral of a power `Λ^p` on `(0, ∞)` for `t > 0`, `p ≥ 0`. -/
theorem laplace_rpow_eq {t p : ℝ} (ht : 0 < t) (hp : 0 ≤ p) :
    ∫ Λ in Set.Ioi (0 : ℝ), exp (-t * Λ) * Λ ^ p =
      t ^ (-(p + 1)) * Gamma (p + 1) := by
  rw [Gamma_eq_integral (by linarith : (0 : ℝ) < p + 1)]
  have h1 := MeasureTheory.integral_comp_mul_left_Ioi
    (fun x : ℝ => exp (-x) * x ^ p) (0 : ℝ) ht
  simp only [mul_zero] at h1
  have hcongr : Set.EqOn (fun Λ : ℝ => exp (-t * Λ) * Λ ^ p)
      (fun Λ : ℝ => t ^ (-p) * (exp (-(t * Λ)) * (t * Λ) ^ p)) (Set.Ioi (0 : ℝ)) := by
    intro Λ hΛ
    dsimp only
    have hΛ0 : 0 < Λ := hΛ
    rw [mul_rpow ht.le hΛ0.le]
    have hcancel : t ^ (-p) * t ^ p = 1 := by
      rw [← rpow_add ht, neg_add_cancel, rpow_zero]
    have heq : -t * Λ = -(t * Λ) := by ring
    rw [heq]
    calc exp (-(t * Λ)) * Λ ^ p
        = (t ^ (-p) * t ^ p) * (exp (-(t * Λ)) * Λ ^ p) := by rw [hcancel, one_mul]
      _ = t ^ (-p) * (exp (-(t * Λ)) * (t ^ p * Λ ^ p)) := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, h1]
  have hsub : ∀ x : ℝ, exp (-x) * x ^ p = exp (-x) * x ^ (p + 1 - 1) := by
    intro x; congr 2; ring
  simp_rw [hsub]
  have hsmul : t ^ (-p) * (t⁻¹ • ∫ x in Set.Ioi (0 : ℝ), exp (-x) * x ^ (p + 1 - 1)) =
      (t ^ (-p) * t⁻¹) * ∫ x in Set.Ioi (0 : ℝ), exp (-x) * x ^ (p + 1 - 1) := by
    rw [smul_eq_mul]; ring
  rw [hsmul]
  congr 1
  rw [← rpow_neg_one t, ← rpow_add ht]
  congr 1; ring

/-- Integrability of `exp(-t * Λ) * Λ^p` on `(0, ∞)` for `t > 0`, `p ≥ 0`. -/
theorem integrableOn_exp_mul_rpow {t p : ℝ} (ht : 0 < t) (hp : 0 ≤ p) :
    IntegrableOn (fun Λ : ℝ => exp (-t * Λ) * Λ ^ p) (Set.Ioi (0 : ℝ)) := by
  have hint := Real.GammaIntegral_convergent (s := p + 1) (by linarith)
  have hcomp : IntegrableOn (fun Λ : ℝ => exp (-(t * Λ)) * (t * Λ) ^ (p + 1 - 1)) (Set.Ioi (0 : ℝ)) := by
    have h1 := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ => exp (-x) * x ^ (p + 1 - 1)) (0 : ℝ) ht).mpr
      (by simpa only [mul_zero] using hint)
    exact h1
  have hscaled : IntegrableOn (fun Λ : ℝ => t ^ (-p) * (exp (-(t * Λ)) * (t * Λ) ^ (p + 1 - 1)))
      (Set.Ioi (0 : ℝ)) := hcomp.const_mul (t ^ (-p))
  refine MeasureTheory.IntegrableOn.congr_fun hscaled (fun Λ hΛ => ?_) measurableSet_Ioi
  have hΛ0 : 0 < Λ := hΛ
  have hcancel : t ^ (-p) * t ^ p = 1 := by
    rw [← rpow_add ht, neg_add_cancel, rpow_zero]
  have hp1 : p + 1 - 1 = p := by ring
  rw [hp1, mul_rpow ht.le hΛ0.le]
  have heq : -t * Λ = -(t * Λ) := by ring
  rw [heq]
  calc t ^ (-p) * (exp (-(t * Λ)) * (t ^ p * Λ ^ p))
      = (t ^ (-p) * t ^ p) * (exp (-(t * Λ)) * Λ ^ p) := by ring
    _ = exp (-(t * Λ)) * Λ ^ p := by rw [hcancel, one_mul]

/-- Integrability of `exp(-t * Λ)` on `(a, ∞)` for `t > 0` and `a ≥ 0`. -/
theorem integrableOn_exp_neg_mul_Ioi {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    IntegrableOn (fun Λ : ℝ => exp (-t * Λ)) (Set.Ioi a) := by
  have h0 : IntegrableOn (fun Λ : ℝ => exp (-t * Λ) * Λ ^ (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_rpow ht le_rfl
  have h0' : IntegrableOn (fun Λ : ℝ => exp (-t * Λ)) (Set.Ioi (0 : ℝ)) := by
    refine MeasureTheory.IntegrableOn.congr_fun h0 (fun Λ _ => ?_) measurableSet_Ioi
    simp
  exact h0'.mono_set (fun u hu => lt_of_le_of_lt ha hu)

/-- Exact integral `∫ u in Ioi a, exp (-t * u) = exp (-t * a) / t` for `t > 0`, `a ≥ 0`. -/
theorem integral_exp_neg_mul_Ioi_eq {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    ∫ u in Set.Ioi a, exp (-t * u) = exp (-t * a) / t := by
  have hderiv : ∀ x ∈ Set.Ioi a,
      HasDerivAt (fun u : ℝ => -exp (-t * u) / t) (exp (-t * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => -t * u) (-t) x := by
      simpa using (hasDerivAt_id x).const_mul (-t)
    have h2 : HasDerivAt (fun u : ℝ => exp (-t * u)) (exp (-t * x) * (-t)) x := h1.exp
    have h3 : HasDerivAt (fun u : ℝ => -exp (-t * u) / t) (-(exp (-t * x) * (-t)) / t) x :=
      (h2.neg).div_const t
    have hsimp : -(exp (-t * x) * (-t)) / t = exp (-t * x) := by field_simp
    rwa [hsimp] at h3
  have hcont : ContinuousWithinAt (fun u : ℝ => -exp (-t * u) / t) (Set.Ici a) a := by
    fun_prop
  have htend : Filter.Tendsto (fun u : ℝ => -exp (-t * u) / t) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun u : ℝ => -t * u) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
    have h2 : Filter.Tendsto (fun u : ℝ => exp (-t * u)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using (h2.neg).div_const t
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (integrableOn_exp_neg_mul_Ioi ht ha) htend
  rw [h]; ring

/-- Integrability of `exp(-t * Λ) * weyl d V n Λ` on `(0, ∞)` for `t > 0`. -/
theorem integrableOn_exp_mul_weyl {d V t : ℝ} (hd : 0 ≤ d) (n : ℕ) (ht : 0 < t) :
    IntegrableOn (fun Λ : ℝ => exp (-t * Λ) * weyl d V n Λ) (Set.Ioi (0 : ℝ)) := by
  have h1 : IntegrableOn (fun Λ : ℝ => (L 0 ((n : ℝ) * d) * V ^ n) *
      (exp (-t * Λ) * Λ ^ ((n : ℝ) * d / 2))) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_rpow ht (p := (n : ℝ) * d / 2) (by positivity)).const_mul _
  refine MeasureTheory.IntegrableOn.congr_fun h1 (fun Λ _ => ?_) measurableSet_Ioi
  unfold weyl; ring

/-- Exact Laplace transform of the semiclassical Weyl counting function:
`t * ∫_0^∞ exp(-t Λ) W(M^n; Λ) dΛ = (clHeat d V t)^n`. -/
theorem laplace_weyl {d V t : ℝ} (hd : 0 ≤ d) (n : ℕ) (ht : 0 < t) :
    t * ∫ Λ in Set.Ioi (0 : ℝ), exp (-t * Λ) * weyl d V n Λ = (clHeat d V t) ^ n := by
  have hpull : ∫ Λ in Set.Ioi (0 : ℝ), exp (-t * Λ) * weyl d V n Λ =
      (L 0 ((n : ℝ) * d) * V ^ n) *
        ∫ Λ in Set.Ioi (0 : ℝ), exp (-t * Λ) * Λ ^ ((n : ℝ) * d / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun Λ _ => ?_
    unfold weyl; ring
  rw [hpull, laplace_rpow_eq ht (by positivity)]
  unfold L clHeat
  rw [zero_add, Gamma_one, mul_pow]
  have h4 : (0 : ℝ) < 4 * π := by positivity
  have h4t : (0 : ℝ) < 4 * π * t := by positivity
  have hGne : Gamma (1 + (n : ℝ) * d / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hGcomm : Gamma ((n : ℝ) * d / 2 + 1) = Gamma (1 + (n : ℝ) * d / 2) := by congr 1; ring
  rw [hGcomm]
  have htpow : t * t ^ (-((n : ℝ) * d / 2 + 1)) = t ^ (-((n : ℝ) * d / 2)) := by
    conv_lhs => lhs; rw [← rpow_one t]
    rw [← rpow_add ht]
    congr 1; ring
  have hclpow : ((4 * π * t) ^ (-d / 2)) ^ n =
      (4 * π) ^ (-((n : ℝ) * d / 2)) * t ^ (-((n : ℝ) * d / 2)) := by
    rw [← rpow_natCast, ← rpow_mul h4t.le, mul_rpow h4.le ht.le]
    congr 1 <;> congr 1 <;> ring
  rw [hclpow]
  have h4neg : (4 * π) ^ (-((n : ℝ) * d / 2)) = ((4 * π) ^ ((n : ℝ) * d / 2))⁻¹ :=
    rpow_neg h4.le _
  rw [h4neg]
  calc t * (1 / ((4 * π) ^ ((n : ℝ) * d / 2) * Gamma (1 + (n : ℝ) * d / 2)) * V ^ n *
          (t ^ (-((n : ℝ) * d / 2 + 1)) * Gamma (1 + (n : ℝ) * d / 2)))
      = (t * t ^ (-((n : ℝ) * d / 2 + 1))) *
          (Gamma (1 + (n : ℝ) * d / 2) / Gamma (1 + (n : ℝ) * d / 2)) *
          V ^ n * ((4 * π) ^ ((n : ℝ) * d / 2))⁻¹ := by ring
    _ = V ^ n * (((4 * π) ^ ((n : ℝ) * d / 2))⁻¹ * t ^ (-((n : ℝ) * d / 2))) := by
        rw [htpow, div_self hGne]; ring

/-- Elementary Laplace domination of the Weyl counting function:
`W(M^n; Λ) ≤ exp(t * Λ) * (clHeat d V t)^n` for ALL `t > 0`, `Λ ≥ 0`. -/
theorem weyl_le_exp_mul_clHeat {d V t Λ : ℝ} (hd : 0 ≤ d) (hV : 0 < V)
    (n : ℕ) (ht : 0 < t) (hΛ : 0 ≤ Λ) :
    weyl d V n Λ ≤ exp (t * Λ) * (clHeat d V t) ^ n := by
  have hint : IntegrableOn (fun u : ℝ => exp (-t * u) * weyl d V n u) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_weyl hd n ht
  have hsub : Set.Ioi Λ ⊆ Set.Ioi (0 : ℝ) := fun u hu => lt_of_le_of_lt hΛ hu
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun u => exp (-t * u) * weyl d V n u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (exp_pos _).le (weyl_nonneg hd hV.le n (le_of_lt hu))
  have htail : t * ∫ u in Set.Ioi Λ, exp (-t * u) * weyl d V n u ≤ (clHeat d V t) ^ n := by
    rw [← laplace_weyl hd n ht]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hint hnn (Filter.Eventually.of_forall hsub)) ht.le
  have hconst_int : ∫ u in Set.Ioi Λ, exp (-t * u) = exp (-t * Λ) / t :=
    integral_exp_neg_mul_Ioi_eq ht hΛ
  have hlow : exp (-t * Λ) * weyl d V n Λ ≤ t * ∫ u in Set.Ioi Λ, exp (-t * u) * weyl d V n u := by
    have h2 : IntegrableOn (fun u : ℝ => exp (-t * u) * weyl d V n Λ) (Set.Ioi Λ) :=
      (integrableOn_exp_neg_mul_Ioi ht hΛ).mul_const _
    have hle : ∫ u in Set.Ioi Λ, exp (-t * u) * weyl d V n Λ ≤
        ∫ u in Set.Ioi Λ, exp (-t * u) * weyl d V n u := by
      refine setIntegral_mono_on h2 (hint.mono_set hsub) measurableSet_Ioi fun u hu => ?_
      exact mul_le_mul_of_nonneg_left (weyl_mono hd hV.le n hΛ (le_of_lt hu)) (exp_pos _).le
    calc exp (-t * Λ) * weyl d V n Λ
        = t * ((exp (-t * Λ) / t) * weyl d V n Λ) := by field_simp
      _ = t * ∫ u in Set.Ioi Λ, exp (-t * u) * weyl d V n Λ := by
          rw [integral_mul_const, hconst_int]
      _ ≤ t * ∫ u in Set.Ioi Λ, exp (-t * u) * weyl d V n u := by gcongr
  have hcomb : exp (-t * Λ) * weyl d V n Λ ≤ (clHeat d V t) ^ n := hlow.trans htail
  calc weyl d V n Λ = exp (t * Λ) * (exp (-t * Λ) * weyl d V n Λ) := by
        rw [← mul_assoc, ← exp_add, show t * Λ + -t * Λ = 0 by ring, exp_zero, one_mul]
    _ ≤ exp (t * Λ) * (clHeat d V t) ^ n := by gcongr

/-! ### Elementary Stirling / Chernoff upper bound -/

/-- Elementary bound `m! * (e / m)^m ≤ e * m` for all `m ≥ 1`. -/
theorem factorial_mul_e_div_le {m : ℕ} (hm : 1 ≤ m) :
    (Nat.factorial m : ℝ) * (exp 1 / (m : ℝ)) ^ m ≤ exp 1 * (m : ℝ) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ j =>
      set n : ℕ := j + 1
      have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le j)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hstep : exp 1 ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) * (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n := by
        have hpow : ((n + 1 : ℕ) : ℝ) / (n : ℝ) * (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n =
            (1 + 1 / (n : ℝ)) ^ (n + 1) := by
          rw [show ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) by push_cast; field_simp,
            ← pow_succ']
        rw [hpow]
        have hlog : (1 : ℝ) / ((n : ℝ) + 1) ≤ log (1 + 1 / (n : ℝ)) := by
          have hinv := Real.one_sub_inv_le_log_of_pos (x := 1 + 1 / (n : ℝ)) (by positivity)
          have hsimp : 1 - (1 + 1 / (n : ℝ))⁻¹ = 1 / ((n : ℝ) + 1) := by
            field_simp; ring
          linarith
        have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * log (1 + 1 / (n : ℝ)) := by
          have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
          have hcancel : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 := by field_simp
          linarith
        calc exp 1 ≤ exp (((n + 1 : ℕ) : ℝ) * log (1 + 1 / (n : ℝ))) := exp_le_exp.mpr h1
          _ = (1 + 1 / (n : ℝ)) ^ (n + 1) := by
              rw [← rpow_natCast, rpow_def_of_pos (by positivity)]; ring_nf
      have hih := ih hn
      have hfac : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have heq : (Nat.factorial (n + 1) : ℝ) * (exp 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) =
          ((Nat.factorial n : ℝ) * (exp 1 / (n : ℝ)) ^ n) *
            (exp 1 / (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n) := by
        rw [hfac, pow_succ, div_pow, div_pow, div_pow]
        field_simp
      rw [heq]
      have hratio : exp 1 / (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      calc ((Nat.factorial n : ℝ) * (exp 1 / (n : ℝ)) ^ n) *
              (exp 1 / (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n)
          ≤ (exp 1 * (n : ℝ)) * (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
              exact mul_le_mul hih hratio (by positivity) (by positivity)
        _ = exp 1 * ((n + 1 : ℕ) : ℝ) := by field_simp

/-- Elementary Stirling-type upper bound for real `p ≥ 1`:
`Γ(1 + p) * (e / p)^p ≤ 2 * e^2 * p`. -/
theorem Gamma_one_add_mul_e_div_le {p : ℝ} (hp : 1 ≤ p) :
    Gamma (1 + p) * (exp 1 / p) ^ p ≤ 2 * exp 2 * p := by
  set m : ℕ := Nat.floor p
  have hm_le : (m : ℝ) ≤ p := Nat.floor_le (by linarith)
  have hp_lt : p < (m : ℝ) + 1 := Nat.lt_floor_add_one p
  have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hp)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hp_pos : 0 < p := by linarith
  set f : ℝ := p - (m : ℝ)
  have hf0 : 0 ≤ f := by linarith
  have hf1 : f ≤ 1 := by linarith
  -- `Γ(1 + p) ≤ (1 + p)^f * m!`
  have hGamma_step : Gamma (1 + p) ≤ (1 + p) ^ f * (Nat.factorial m : ℝ) := by
    have h1 := Gamma_div_Gamma_le (x := 1 + p) (t := f) (by linarith) hf0
    have hsub : 1 + p - f = (m : ℝ) + 1 := by simp [f]; ring
    rw [hsub, Gamma_nat_eq_factorial] at h1
    have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
    exact (div_le_iff₀ hfac_pos).mp h1
  -- `m! ≤ e * m * (m / e)^m`
  have hfac_le : (Nat.factorial m : ℝ) ≤ exp 1 * (m : ℝ) * ((m : ℝ) / exp 1) ^ m := by
    have h1 := factorial_mul_e_div_le hm1
    have hinv : ((m : ℝ) / exp 1) ^ m * (exp 1 / (m : ℝ)) ^ m = 1 := by
      rw [← mul_pow]
      have h1' : (m : ℝ) / exp 1 * (exp 1 / (m : ℝ)) = 1 := by field_simp
      rw [h1', one_pow]
    calc (Nat.factorial m : ℝ)
        = ((Nat.factorial m : ℝ) * (exp 1 / (m : ℝ)) ^ m) * ((m : ℝ) / exp 1) ^ m := by
            rw [mul_assoc, mul_comm ((exp 1 / (m : ℝ)) ^ m), hinv, mul_one]
      _ ≤ (exp 1 * (m : ℝ)) * ((m : ℝ) / exp 1) ^ m := by gcongr
  -- Split `(e / p)^p = (e / p)^m * (e / p)^f`
  have hsplit : (exp 1 / p) ^ p = (exp 1 / p) ^ m * (exp 1 / p) ^ f := by
    rw [← rpow_natCast, ← rpow_add (by positivity)]
    congr 1; simp [f]
  have hmp_le : ((m : ℝ) / exp 1) ^ m * (exp 1 / p) ^ m ≤ 1 := by
    rw [← mul_pow]
    have hsimp : (m : ℝ) / exp 1 * (exp 1 / p) = (m : ℝ) / p := by field_simp
    rw [hsimp]
    exact pow_le_one₀ (by positivity) ((div_le_one hp_pos).mpr hm_le)
  have hrem_le : (1 + p) ^ f * (exp 1 / p) ^ f ≤ 2 * exp 1 := by
    rw [← mul_rpow (by positivity) (by positivity)]
    have hbase : (1 + p) * (exp 1 / p) ≤ 2 * exp 1 := by
      rw [mul_div_assoc', div_le_iff₀ hp_pos]
      have : 0 < exp 1 := exp_pos 1
      nlinarith
    have h1 : ((1 + p) * (exp 1 / p)) ^ f ≤ (2 * exp 1) ^ f :=
      rpow_le_rpow (by positivity) hbase hf0
    have h2 : (2 * exp 1) ^ f ≤ (2 * exp 1) ^ (1 : ℝ) :=
      rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (1 : ℝ)]) hf1
    rw [rpow_one] at h2
    exact h1.trans h2
  have hexp2 : exp 1 * (2 * exp 1) = 2 * exp 2 := by
    have : exp 1 * exp 1 = exp 2 := by rw [← exp_add]; norm_num
    linarith
  calc Gamma (1 + p) * (exp 1 / p) ^ p
      ≤ ((1 + p) ^ f * (Nat.factorial m : ℝ)) * (exp 1 / p) ^ p := by gcongr
    _ ≤ ((1 + p) ^ f * (exp 1 * (m : ℝ) * ((m : ℝ) / exp 1) ^ m)) *
          ((exp 1 / p) ^ m * (exp 1 / p) ^ f) := by
          rw [hsplit]; gcongr
    _ = (exp 1 * (m : ℝ)) * (((m : ℝ) / exp 1) ^ m * (exp 1 / p) ^ m) *
          ((1 + p) ^ f * (exp 1 / p) ^ f) := by ring
    _ ≤ (exp 1 * p) * 1 * (2 * exp 1) := by
          have h1 : exp 1 * (m : ℝ) ≤ exp 1 * p := by gcongr
          have h2 : 0 ≤ ((m : ℝ) / exp 1) ^ m * (exp 1 / p) ^ m := by positivity
          have h3 : 0 ≤ (1 + p) ^ f * (exp 1 / p) ^ f := by positivity
          have h4 := mul_le_mul h1 hmp_le h2 (by positivity)
          exact mul_le_mul h4 hrem_le h3 (by positivity)
    _ = (exp 1 * (2 * exp 1)) * p := by ring
    _ = 2 * exp 2 * p := by rw [hexp2]

/-- Chernoff-Weyl comparison at the optimal temperature `t = n d / (2 Λ)`:
`exp(t Λ) * (clHeat d V t)^n ≤ (2 e^2 * (n d / 2)) * weyl d V n Λ` when `n d / 2 ≥ 1`. -/
theorem chernoff_clHeat_le_weyl {d V Λ : ℝ} {n : ℕ}
    (hd : 0 < d) (hV : 0 < V) (hnd : 1 ≤ (n : ℝ) * d / 2) (hΛ : 0 < Λ) :
    let t := (n : ℝ) * d / (2 * Λ)
    exp (t * Λ) * (clHeat d V t) ^ n ≤ (2 * exp 2 * ((n : ℝ) * d / 2)) * weyl d V n Λ := by
  intro t
  set p : ℝ := (n : ℝ) * d / 2
  have hp : 1 ≤ p := hnd
  have hp_pos : 0 < p := by linarith
  have ht_pos : 0 < t := by
    simp only [t]
    have hnum : 0 < (n : ℝ) * d := by simp only [p] at hp_pos; linarith
    positivity
  have htΛ : t * Λ = p := by
    simp only [t, p]
    field_simp
  have hcl : exp (t * Λ) * (clHeat d V t) ^ n =
      (Gamma (1 + p) * (exp 1 / p) ^ p) * weyl d V n Λ := by
    rw [htΛ]
    unfold clHeat weyl L
    rw [zero_add, Gamma_one, mul_pow]
    have h4 : (0 : ℝ) < 4 * π := by positivity
    have h4t : (0 : ℝ) < 4 * π * t := by positivity
    have hGne : Gamma (1 + p) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    have h4pow : ((4 * π * t) ^ (-d / 2)) ^ n = (4 * π) ^ (-p) * t ^ (-p) := by
      rw [← rpow_natCast, ← rpow_mul h4t.le, mul_rpow h4.le ht_pos.le]
      congr 1 <;> congr 1 <;> simp only [p] <;> ring
    have ht_eq : t = p / Λ := by simp only [t, p]; ring
    have htp : t ^ (-p) = p ^ (-p) * Λ ^ p := by
      rw [ht_eq, div_rpow hp_pos.le hΛ.le, rpow_neg hΛ.le, div_inv_eq_mul]
    have hexp_p : exp p = (exp 1) ^ p := by
      rw [rpow_def_of_pos (exp_pos 1), log_exp, one_mul]
    have hep : (exp 1 / p) ^ p = exp p * p ^ (-p) := by
      rw [div_rpow (exp_pos 1).le hp_pos.le, ← hexp_p, rpow_neg hp_pos.le, div_eq_mul_inv]
    have h4neg : (4 * π) ^ (-p) = ((4 * π) ^ p)⁻¹ := rpow_neg h4.le p
    rw [h4pow, htp, hep, h4neg]
    have hnd_eq : (n : ℝ) * d / 2 = p := rfl
    rw [hnd_eq]
    field_simp
  rw [hcl]
  have hw_nn : 0 ≤ weyl d V n Λ := weyl_nonneg hd.le hV.le n hΛ.le
  exact mul_le_mul_of_nonneg_right (Gamma_one_add_mul_e_div_le hp) hw_nn

/-! ### Exact rational bounds on `π` and `e` -/

theorem pi_gt_333_div_106 : (333 : ℝ) / 106 < π := by
  linarith [Real.pi_gt_d6]

theorem pi_lt_22_div_7 : π < (22 : ℝ) / 7 := by
  linarith [Real.pi_lt_d6]

theorem exp_one_lt_272_div_100 : exp 1 < (272 : ℝ) / 100 := by
  linarith [Real.exp_one_lt_d9]

end CurvedTensorPowerPolya
