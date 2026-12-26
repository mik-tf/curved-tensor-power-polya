module

public import CurvedTensorPowerPolya.HeatTraceEquivalence

@[expose] public section

/-!
# Hemisphere Spectrum, Unimodal Tail Engine, and Analytic Riesz Bounds

This module establishes the analytic engine for the unit round hemisphere `S^d_+`:
1. Exact Dirichlet eigenvalues `hemiEig d l = l * (l + d - 1)` and multiplicities
   `hemiMult d l = Nat.choose (l + d - 2) (d - 1)` (`l ≥ 1`), tensor-power counting
   function `hemiCountNat` / `hemiCount`, single-factor Riesz means `hemiRiesz`, and
   exact Weyl function `hemiWeyl`.
2. Exact factor-pairing shifted bound `hemiCount d 1 Λ ≤ hemiWeyl d 1 (Λ + (d-1)^2 / 4)`
   and upward propagation `hemi_propagate_shifted` via Aizenman-Lieb Beta lifting
   (`hemiRiesz_lift_zero`, `hemiRiesz_lift_pos`).
3. Elementary unimodal lattice sum-vs-integral bounds
   (`unimodal_sum_le_integral_add_max`, `integral_le_unimodal_sum_add_max`), exact Beta
   integrals and maxima of `x^j (R^2 - x^2)^g`, and the unified analytic tail theorem
   `hemi_tail_bound` covering every `(d, n)` and `R_6` tail.
4. Direct self-contained analytic proofs of `R_1(S^d_+) ≤ R_1^{cl}(S^d_+)` for `d = 3, 4, 5`
   (zero external citations, zero finite computation).
-/

namespace CurvedTensorPowerPolya

open Real MeasureTheory Finset

/-! ### Part 1: Exact Dirichlet Spectrum of `S^d_+` and Tensor Powers -/

/-- Exact `l`-th distinct Dirichlet eigenvalue of `S^d_+`: `λ_l = l (l + d - 1)` (`l ≥ 1`). -/
def hemiEig (d l : ℕ) : ℕ := l * (l + d - 1)

/-- Exact multiplicity of `λ_l` on `S^d_+`: `m_l = choose (l + d - 2) (d - 1)` (`l ≥ 1`). -/
def hemiMult (d l : ℕ) : ℕ := Nat.choose (l + d - 2) (d - 1)

/-- Exact `n`-fold tensor-power Dirichlet counting function on `(S^d_+)^n` at integer energy `L`. -/
def hemiCountNat (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, L =>
      ∑ l ∈ Finset.Icc 1 (Nat.sqrt L + 1),
        if hemiEig d l ≤ L then hemiMult d l * hemiCountNat d n (L - hemiEig d l) else 0

/-- Real-energy Dirichlet counting function on `(S^d_+)^n`:
since all eigenvalues are nonnegative integers, `N_n(Λ) = N_n(⌊Λ⌋₊)` for `Λ ≥ 0`. -/
noncomputable def hemiCount (d n : ℕ) (Λ : ℝ) : ℝ :=
  if Λ < 0 then 0 else (hemiCountNat d n ⌊Λ⌋₊ : ℝ)

/-- Single-factor Dirichlet Riesz mean of order `γ` on `S^d_+`:
`R_γ(S^d_+; Λ) = ∑_{l ≥ 1} m_l (Λ - λ_l)_+^γ`. -/
noncomputable def hemiRiesz (d : ℕ) (γ Λ : ℝ) : ℝ :=
  if Λ < 0 then 0
  else ∑ l ∈ Finset.Icc 1 (Nat.sqrt ⌊Λ⌋₊ + 1),
    (hemiMult d l : ℝ) * posPart (Λ - (hemiEig d l : ℝ)) ^ γ

/-- Semiclassical Weyl counting function for `(S^d_+)^n`. -/
noncomputable def hemiWeyl (d n : ℕ) (Λ : ℝ) : ℝ :=
  weyl (d : ℝ) (hemisphereVol d) n Λ

/-- Exact single-factor Dirichlet heat trace on `S^d_+`:
`Θ_{S^d_+}(t) = ∑_{l=1}^∞ m_l exp(-t λ_l)`. -/
noncomputable def hemiHeatTrace (d : ℕ) (t : ℝ) : ℝ :=
  ∑' l : ℕ, if l = 0 then 0 else (hemiMult d l : ℝ) * exp (-t * (hemiEig d l : ℝ))

theorem hemiEig_ge_sq {d l : ℕ} (hd : 1 ≤ d) : l * l ≤ hemiEig d l := by
  unfold hemiEig
  have : l ≤ l + d - 1 := by omega
  exact Nat.mul_le_mul_left l this

theorem hemiEig_le_imp_le_sqrt {d l L : ℕ} (hd : 1 ≤ d) (h : hemiEig d l ≤ L) :
    l ≤ Nat.sqrt L := by
  exact Nat.le_sqrt.mpr (le_trans (hemiEig_ge_sq hd) h)

theorem hemiEig_strictMono {d : ℕ} (hd : 1 ≤ d) : StrictMono (hemiEig d) := by
  intro a b hab
  unfold hemiEig
  have h1 : a + d - 1 < b + d - 1 := by omega
  have h2 : a * (a + d - 1) ≤ a * (b + d - 1) := Nat.mul_le_mul_left a h1.le
  have h3 : a * (b + d - 1) < b * (b + d - 1) :=
    Nat.mul_lt_mul_of_pos_right hab (by omega)
  exact lt_of_le_of_lt h2 h3

theorem hemiCountNat_succ_eq_sum_sqrt {d n L : ℕ} (hd : 1 ≤ d) :
    hemiCountNat d (n + 1) L =
      ∑ l ∈ Finset.Icc 1 (Nat.sqrt L),
        if hemiEig d l ≤ L then hemiMult d l * hemiCountNat d n (L - hemiEig d l) else 0 := by
  rw [hemiCountNat]
  symm
  refine Finset.sum_subset (f := fun l =>
      if hemiEig d l ≤ L then hemiMult d l * hemiCountNat d n (L - hemiEig d l) else 0)
    (Finset.Icc_subset_Icc_right (Nat.le_succ _)) ?_
  intro l hl hnot
  rw [Finset.mem_Icc] at hl hnot
  have hgt : Nat.sqrt L < l := by omega
  have hfalse : ¬ hemiEig d l ≤ L := fun hle => by
    have := hemiEig_le_imp_le_sqrt hd hle; omega
  simp [hfalse]

theorem hemiCountNat_succ_eq_sum_of_ge {d n L M : ℕ} (hd : 1 ≤ d) (hM : Nat.sqrt L ≤ M) :
    hemiCountNat d (n + 1) L =
      ∑ l ∈ Finset.Icc 1 M,
        if hemiEig d l ≤ L then hemiMult d l * hemiCountNat d n (L - hemiEig d l) else 0 := by
  rw [hemiCountNat_succ_eq_sum_sqrt hd]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hM) ?_
  intro l hl hnot
  rw [Finset.mem_Icc] at hl hnot
  have hgt : Nat.sqrt L < l := by omega
  have hfalse : ¬ hemiEig d l ≤ L := fun hle => by
    have := hemiEig_le_imp_le_sqrt hd hle; omega
  simp [hfalse]

theorem hemiCountNat_mono {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    Monotone (hemiCountNat d n) := by
  induction n with
  | zero => intro a b _; simp [hemiCountNat]
  | succ k ih =>
    intro a b hab
    rw [hemiCountNat_succ_eq_sum_of_ge hd (Nat.sqrt_le_sqrt hab),
      hemiCountNat_succ_eq_sum_sqrt hd]
    refine Finset.sum_le_sum fun l _ => ?_
    split_ifs with h1 h2
    · exact Nat.mul_le_mul_left _ (ih (Nat.sub_le_sub_right hab _))
    · exact absurd (le_trans h1 hab) h2
    · exact Nat.zero_le _
    · exact le_rfl

/-- Hockey-stick identity for the single-factor hemisphere counting function:
`∑_{j=1}^l choose(j + d - 2, d - 1) = choose(l + d - 1, d)`. -/
theorem sum_hemiMult_eq_choose {d : ℕ} (hd : 1 ≤ d) (l : ℕ) :
    ∑ j ∈ Finset.Icc 1 l, hemiMult d j = Nat.choose (l + d - 1) d := by
  induction l with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty, zero_add]
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    unfold hemiMult
    have h1 : k + 1 + d - 1 = (k + d - 1) + 1 := by omega
    have h2 : k + 1 + d - 2 = k + d - 1 := by omega
    have h3 : d = (d - 1) + 1 := by omega
    rw [h1, h2]
    conv_rhs => rw [h3]
    rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← h3]

/-- At every eigenvalue `L = l (l + d - 1)`, `hemiCountNat d 1 L = choose(l + d - 1, d)`. -/
theorem hemiCountNat_one_at_eig {d l : ℕ} (hd : 1 ≤ d) :
    hemiCountNat d 1 (hemiEig d l) = Nat.choose (l + d - 1) d := by
  rw [hemiCountNat_succ_eq_sum_of_ge hd (M := max l (Nat.sqrt (hemiEig d l))) (le_max_right _ _)]
  have hsub : ∑ j ∈ Finset.Icc 1 (max l (Nat.sqrt (hemiEig d l))),
      (if hemiEig d j ≤ hemiEig d l then hemiMult d j * hemiCountNat d 0 (hemiEig d l - hemiEig d j)
       else 0) =
      ∑ j ∈ Finset.Icc 1 l, hemiMult d j := by
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.Icc_subset_Icc_right (le_max_left _ _)) ?_ ?_
    · intro j hj
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hj
      have hgt : l < j := by omega
      have hnot : ¬ hemiEig d j ≤ hemiEig d l := not_le.mpr (hemiEig_strictMono hd hgt)
      simp [hnot]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hle : hemiEig d j ≤ hemiEig d l := (hemiEig_strictMono hd).monotone hj.2
      simp [hle, hemiCountNat]
  rw [hsub, sum_hemiMult_eq_choose hd l]

/-- Ground-state lower bound: `n * d ≤ L → 1 ≤ hemiCountNat d n L`. -/
theorem hemiCountNat_ground_ge_one {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∀ L : ℕ, n * d ≤ L → 1 ≤ hemiCountNat d n L := by
  induction n with
  | zero => intro L _; simp [hemiCountNat]
  | succ k ih =>
    intro L hL
    have heig1 : hemiEig d 1 = d := by unfold hemiEig; omega
    have hmult1 : hemiMult d 1 = 1 := by
      unfold hemiMult
      have : 1 + d - 2 = d - 1 := by omega
      rw [this, Nat.choose_self]
    have hle : d ≤ L := by nlinarith
    have hsqrt1 : 1 ≤ Nat.sqrt L := Nat.le_sqrt.mpr (by omega)
    rw [hemiCountNat_succ_eq_sum_sqrt hd]
    have hmem : 1 ∈ Finset.Icc 1 (Nat.sqrt L) := Finset.mem_Icc.mpr ⟨le_rfl, hsqrt1⟩
    have hsingle := Finset.single_le_sum
      (f := fun l => if hemiEig d l ≤ L then hemiMult d l * hemiCountNat d k (L - hemiEig d l) else 0)
      (fun _ _ => Nat.zero_le _) hmem
    rw [heig1, hmult1] at hsingle
    simp only [hle, ↓reduceIte, one_mul] at hsingle
    have hih : 1 ≤ hemiCountNat d k (L - d) := ih (L - d) (by
      have : (k + 1) * d = k * d + d := by ring
      omega)
    exact le_trans hih hsingle

/-- Exact lower bound on `(S^6_+)^n` at the first excited energy `L = 6 n + 8`:
`1 + 6 * n ≤ hemiCountNat 6 n (6 * n + 8)` for all `n ≥ 1`. -/
theorem hemiCountNat_d6_excited_ge :
    ∀ n : ℕ, 1 ≤ n → 1 + 6 * n ≤ hemiCountNat 6 n (6 * n + 8) := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      -- `n = 1`, `L = 14 = hemiEig 6 2`: `choose (2 + 5, 6) = 7`
      have h14 : 6 * 1 + 8 = hemiEig 6 2 := by unfold hemiEig; norm_num
      rw [h14, hemiCountNat_one_at_eig (by norm_num)]
      decide
    | succ j =>
      set m : ℕ := j + 1
      have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le j)
      have hL_eq : 6 * (m + 1) + 8 = 6 * m + 14 := by ring
      rw [hemiCountNat_succ_eq_sum_sqrt (by norm_num : 1 ≤ 6)]
      have hsqrt2 : 2 ≤ Nat.sqrt (6 * (m + 1) + 8) := Nat.le_sqrt.mpr (by omega)
      have h1_mem : 1 ∈ Finset.Icc 1 (Nat.sqrt (6 * (m + 1) + 8)) :=
        Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have h2_mem : 2 ∈ Finset.Icc 1 (Nat.sqrt (6 * (m + 1) + 8)) :=
        Finset.mem_Icc.mpr ⟨by omega, hsqrt2⟩
      have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (Nat.sqrt (6 * (m + 1) + 8)) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle_sum := Finset.sum_le_sum_of_subset (f := fun l =>
        if hemiEig 6 l ≤ 6 * (m + 1) + 8 then
          hemiMult 6 l * hemiCountNat 6 m (6 * (m + 1) + 8 - hemiEig 6 l)
        else 0) hsub
      rw [Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)] at hle_sum
      have he1 : hemiEig 6 1 = 6 := rfl
      have he2 : hemiEig 6 2 = 14 := rfl
      have hm1_val : hemiMult 6 1 = 1 := by decide
      have hm2_val : hemiMult 6 2 = 6 := by decide
      rw [he1, he2, hm1_val, hm2_val] at hle_sum
      have hc1 : 6 ≤ 6 * (m + 1) + 8 := by omega
      have hc2 : 14 ≤ 6 * (m + 1) + 8 := by omega
      simp only [hc1, hc2, ↓reduceIte, one_mul] at hle_sum
      have hsub1 : 6 * (m + 1) + 8 - 6 = 6 * m + 8 := by omega
      have hsub2 : 6 * (m + 1) + 8 - 14 = 6 * m := by omega
      rw [hsub1, hsub2] at hle_sum
      have hterm1 : 1 + 6 * m ≤ hemiCountNat 6 m (6 * m + 8) := ih hm1
      have hterm2 : 1 ≤ hemiCountNat 6 m (6 * m) :=
        hemiCountNat_ground_ge_one (by norm_num) m (6 * m) (by rw [mul_comm])
      linarith

/-- Exact value of `hemiWeyl d 1 Λ`: `Λ^(d / 2) / d!`. -/
theorem hemiWeyl_one_eq (d : ℕ) (Λ : ℝ) :
    hemiWeyl d 1 Λ = Λ ^ ((d : ℝ) / 2) / (Nat.factorial d : ℝ) := by
  unfold hemiWeyl
  rw [weyl_hemisphere_eq]
  simp only [Nat.cast_one, one_mul, pow_one]
  have hG : Gamma (1 + (d : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  field_simp

/-- Exact falling-factorial product identity: `choose(l + d - 1, d) * d! = ∏_{i=0}^{d-1} (l + i)`. -/
theorem choose_mul_factorial_eq_prod (d l : ℕ) :
    Nat.choose (l + d - 1) d * Nat.factorial d = ∏ i ∈ Finset.range d, (l + i) := by
  induction d with
  | zero => simp
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le l) with rfl | hl
    · simp only [zero_add, Nat.add_sub_cancel]
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), zero_mul]
      symm
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) (by simp)
    · rw [Finset.prod_range_succ, ← ih]
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (l + k) (k + 1)
      have hdesc2 := Nat.descFactorial_eq_factorial_mul_choose (l + k - 1) k
      have hsub1 : l + (k + 1) - 1 = l + k := by omega
      have hsub2 : l + k - 1 + 1 = l + k := by omega
      rw [hsub1]
      have hstep : Nat.descFactorial (l + k) (k + 1) = (l + k) * Nat.descFactorial (l + k - 1) k := by
        conv_lhs => rw [← hsub2]
        rw [Nat.succ_descFactorial_succ, hsub2]
      have hrew1 : Nat.choose (l + k) (k + 1) * Nat.factorial (k + 1) =
          Nat.descFactorial (l + k) (k + 1) := by linarith
      have hrew2 : Nat.choose (l + k - 1) k * Nat.factorial k =
          Nat.descFactorial (l + k - 1) k := by linarith
      rw [hrew1, hrew2, hstep]; ring

/-- Symmetric factor-pairing identity for `choose(l + d - 1, d)`:
`(choose(l + d - 1, d) * d!)^2 = ∏_{i=0}^{d-1} (l (l + d - 1) + i (d - 1 - i))`. -/
private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hfs (le_trans hfa hga)

theorem choose_mul_factorial_sq_eq_prod {d : ℕ} (hd : 1 ≤ d) (l : ℕ) :
    ((Nat.choose (l + d - 1) d * Nat.factorial d : ℕ) : ℝ) ^ 2 =
      ∏ i ∈ Finset.range d,
        (((l * (l + d - 1) : ℕ) : ℝ) + (i : ℝ) * ((d - 1 - i : ℕ) : ℝ)) := by
  rw [choose_mul_factorial_eq_prod]
  push_cast
  have hrev : ∏ i ∈ Finset.range d, ((l : ℝ) + (i : ℝ)) =
      ∏ i ∈ Finset.range d, ((l : ℝ) + ((d - 1 - i : ℕ) : ℝ)) :=
    (Finset.prod_range_reflect (fun i => (l : ℝ) + (i : ℝ)) d).symm
  rw [sq]
  conv_lhs => rhs; rw [hrev]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' : i < d := Finset.mem_range.mp hi
  have hsub1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
  have hsub2 : ((d - 1 - i : ℕ) : ℝ) = (d : ℝ) - 1 - (i : ℝ) := by
    rw [Nat.cast_sub (by omega), hsub1]
  have hcast : ((l + d - 1 : ℕ) : ℝ) = (l : ℝ) + (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  rw [hsub2, hcast]
  ring

/-- Shifted one-factor upper bound on `S^d_+` (`d ≥ 2`):
`hemiCount d 1 Λ ≤ hemiWeyl d 1 (Λ + (d - 1)^2 / 4)` for ALL `Λ ≥ 0`. -/
theorem hemiCount_one_le_weyl_shift {d : ℕ} (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    hemiCount d 1 Λ ≤ hemiWeyl d 1 (Λ + ((d : ℝ) - 1) ^ 2 / 4) := by
  have hd1 : 1 ≤ d := by omega
  unfold hemiCount
  simp only [not_lt.mpr hΛ, ↓reduceIte]
  rw [hemiWeyl_one_eq]
  set N : ℕ := ⌊Λ⌋₊
  have hN_le : (N : ℝ) ≤ Λ := Nat.floor_le hΛ
  -- Let `l` be the largest natural number with `hemiEig d l ≤ N`
  have hzero : hemiEig d 0 ≤ N := by simp [hemiEig]
  let S := (Finset.range (N + 2)).filter fun j => hemiEig d j ≤ N
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hzero⟩⟩
  set l : ℕ := S.max' hS_ne
  have hl_mem : l ∈ S := Finset.max'_mem S hS_ne
  have hl_eig : hemiEig d l ≤ N := (Finset.mem_filter.mp hl_mem).2
  have hl_max : ∀ j : ℕ, hemiEig d j ≤ N → j ≤ l := by
    intro j hj
    have hj_lt : j < N + 2 := by
      have hsq := le_trans (hemiEig_ge_sq hd1) hj
      have : j ≤ N := by
        rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj1
        · exact Nat.zero_le N
        · nlinarith
      omega
    exact Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hj⟩)
  have hcount_eq : hemiCountNat d 1 N = hemiCountNat d 1 (hemiEig d l) := by
    apply le_antisymm
    · rw [hemiCountNat_succ_eq_sum_of_ge hd1 (M := max l (Nat.sqrt N)) (le_max_right _ _),
        hemiCountNat_succ_eq_sum_of_ge hd1 (M := max l (Nat.sqrt N))
          (le_trans (Nat.sqrt_le_sqrt hl_eig) (le_max_right _ _))]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with h1 h2
      · simp [hemiCountNat]
      · exfalso
        have hjl := hl_max j h1
        exact h2 ((hemiEig_strictMono hd1).monotone hjl)
      · exact Nat.zero_le _
      · exact le_rfl
    · exact hemiCountNat_mono hd1 1 hl_eig
  rw [hcount_eq, hemiCountNat_one_at_eig hd1]
  have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
  rw [le_div_iff₀ hfac_pos]
  set U : ℝ := Λ + ((d : ℝ) - 1) ^ 2 / 4
  have hU_nn : 0 ≤ U := by positivity
  -- Show `(choose(l + d - 1, d) * d!)^2 ≤ U^d = (U^(d/2))^2`
  have hsq_le : ((Nat.choose (l + d - 1) d : ℝ) * (Nat.factorial d : ℝ)) ^ 2 ≤ U ^ d := by
    have hcast : ((Nat.choose (l + d - 1) d : ℝ) * (Nat.factorial d : ℝ)) ^ 2 =
        ((Nat.choose (l + d - 1) d * Nat.factorial d : ℕ) : ℝ) ^ 2 := by push_cast; rfl
    rw [hcast, choose_mul_factorial_sq_eq_prod hd1 l]
    have hprod_le : ∏ i ∈ Finset.range d,
        (((l * (l + d - 1) : ℕ) : ℝ) + (i : ℝ) * ((d - 1 - i : ℕ) : ℝ)) ≤
        ∏ _i ∈ Finset.range d, U := by
      apply prod_le_prod_nonneg
      · intro i _; positivity
      · intro i hi
        have hi' : i < d := Finset.mem_range.mp hi
        have hsub1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
        have hsub2 : ((d - 1 - i : ℕ) : ℝ) = (d : ℝ) - 1 - (i : ℝ) := by
          rw [Nat.cast_sub (by omega), hsub1]
        have hl_real : ((l * (l + d - 1) : ℕ) : ℝ) ≤ Λ :=
          le_trans (by exact_mod_cast hl_eig) hN_le
        have hamgm : (i : ℝ) * ((d : ℝ) - 1 - (i : ℝ)) ≤ ((d : ℝ) - 1) ^ 2 / 4 := by
          nlinarith [sq_nonneg ((i : ℝ) - ((d : ℝ) - 1) / 2)]
        rw [hsub2]
        simp only [U]
        linarith
    simpa [Finset.prod_const] using hprod_le
  have hU_pow : U ^ d = (U ^ ((d : ℝ) / 2)) ^ 2 := by
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul hU_nn]
    congr 1; ring
  rw [hU_pow] at hsq_le
  have hlhs_nn : 0 ≤ (Nat.choose (l + d - 1) d : ℝ) * (Nat.factorial d : ℝ) := by positivity
  have hrhs_nn : 0 ≤ U ^ ((d : ℝ) / 2) := rpow_nonneg hU_nn _
  nlinarith [sq_nonneg ((Nat.choose (l + d - 1) d : ℝ) * (Nat.factorial d : ℝ) - U ^ ((d : ℝ) / 2))]

/-! ### Part 2: Exact Aizenman-Lieb Lifting & Upward Propagation for `S^d_+` -/

private lemma intervalIntegral_finset_sum_aux {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert c t hc ih =>
    have hfc : IntervalIntegrable (f c) volume a b := hf c (Finset.mem_insert_self c t)
    have hft : ∀ i ∈ t, IntervalIntegrable (f i) volume a b :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
      have h := IntervalIntegrable.sum t hft
      refine h.congr fun x _ => by simp only [Finset.sum_apply]
    have hrew : (fun x => ∑ i ∈ insert c t, f i x) = fun x => f c x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hc
    rw [hrew, intervalIntegral.integral_add hfc hsum_int, ih hft, Finset.sum_insert hc]

theorem hemiRiesz_eq_sum_of_ge {d M : ℕ} {γ Λ : ℝ}
    (hd : 1 ≤ d) (hγ : 0 < γ) (hΛ : 0 ≤ Λ) (hM : Nat.sqrt ⌊Λ⌋₊ ≤ M) :
    hemiRiesz d γ Λ =
      ∑ l ∈ Finset.Icc 1 M, (hemiMult d l : ℝ) * posPart (Λ - (hemiEig d l : ℝ)) ^ γ := by
  unfold hemiRiesz
  simp only [not_lt.mpr hΛ, ↓reduceIte]
  have hsqrt_le : ∀ l : ℕ, Nat.sqrt ⌊Λ⌋₊ < l → posPart (Λ - (hemiEig d l : ℝ)) ^ γ = 0 := by
    intro l hl
    have hgt : ⌊Λ⌋₊ < hemiEig d l := by
      by_contra hle; push Not at hle
      have := hemiEig_le_imp_le_sqrt hd hle; omega
    have hΛ_lt : Λ < (hemiEig d l : ℝ) := by
      have h1 : (⌊Λ⌋₊ : ℝ) + 1 ≤ (hemiEig d l : ℝ) := by exact_mod_cast hgt
      linarith [Nat.lt_floor_add_one Λ]
    rw [posPart_eq_zero (by linarith), zero_rpow hγ.ne']
  have h1 : ∑ l ∈ Finset.Icc 1 (Nat.sqrt ⌊Λ⌋₊ + 1),
        (hemiMult d l : ℝ) * posPart (Λ - (hemiEig d l : ℝ)) ^ γ =
      ∑ l ∈ Finset.Icc 1 (Nat.sqrt ⌊Λ⌋₊),
        (hemiMult d l : ℝ) * posPart (Λ - (hemiEig d l : ℝ)) ^ γ := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_succ _)) fun l hl hnot => ?_
    rw [Finset.mem_Icc] at hl hnot
    rw [hsqrt_le l (by omega), mul_zero]
  rw [h1]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hM) fun l hl hnot => ?_
  rw [Finset.mem_Icc] at hl hnot
  rw [hsqrt_le l (by omega), mul_zero]

/-- Aizenman-Lieb lifting for `S^d_+` from `γ = 0` (`hemiCount d 1 ≤ hemiWeyl d 1`) to any `γ > 0`. -/
theorem hemiRiesz_lift_zero {d : ℕ} {γ : ℝ} (hd : 1 ≤ d) (hγ : 0 < γ)
    (hN : ∀ u, 0 ≤ u → hemiCount d 1 u ≤ hemiWeyl d 1 u) :
    ∀ τ, 0 ≤ τ → hemiRiesz d γ τ ≤ rieszCl (d : ℝ) (hemisphereVol d) 1 γ τ := by
  intro τ hτ
  set M : ℕ := Nat.sqrt ⌊τ⌋₊
  rw [hemiRiesz_eq_sum_of_ge hd hγ hτ le_rfl]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hV_pos : 0 < hemisphereVol d := hemisphereVol_pos d
  -- Express `hemiRiesz d γ τ` as `γ * ∫_0^τ (τ - u)^(γ - 1) * hemiCount d 1 u du`
  have hterm_eq : ∀ l ∈ Finset.Icc 1 M,
      (hemiMult d l : ℝ) * posPart (τ - (hemiEig d l : ℝ)) ^ γ =
      γ * ∫ u in (0 : ℝ)..τ,
        (τ - u) ^ (γ - 1) * ((hemiMult d l : ℝ) * (if (hemiEig d l : ℝ) ≤ u then (1 : ℝ) else 0)) := by
    intro l _
    have hb := beta_integral_lifting_zero hγ (Nat.cast_nonneg (hemiEig d l)) hτ
    have hpull : ∫ u in (0 : ℝ)..τ,
        (τ - u) ^ (γ - 1) * ((hemiMult d l : ℝ) * (if (hemiEig d l : ℝ) ≤ u then (1 : ℝ) else 0)) =
      (hemiMult d l : ℝ) * ∫ u in (0 : ℝ)..τ,
        (τ - u) ^ (γ - 1) * (if (hemiEig d l : ℝ) ≤ u then (1 : ℝ) else 0) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => by ring
    rw [hpull, ← mul_assoc, mul_comm γ, mul_assoc, hb]
  have hterm_int : ∀ l ∈ Finset.Icc 1 M,
      IntervalIntegrable
        (fun u : ℝ => (τ - u) ^ (γ - 1) *
          ((hemiMult d l : ℝ) * (if (hemiEig d l : ℝ) ≤ u then (1 : ℝ) else 0)))
        volume 0 τ := by
    intro l _
    have hpow := (intervalIntegral.intervalIntegrable_rpow' (r := γ - 1) (by linarith)
      (a := (0 : ℝ)) (b := τ)).comp_sub_left τ
    have hbase : IntervalIntegrable (fun u : ℝ => (τ - u) ^ (γ - 1)) volume 0 τ := by
      simpa only [sub_zero, sub_self] using hpow.symm
    have hmeas : Measurable (fun u : ℝ => (hemiMult d l : ℝ) *
        (if (hemiEig d l : ℝ) ≤ u then (1 : ℝ) else 0)) := by
      refine measurable_const.mul (Measurable.ite measurableSet_Ici measurable_const measurable_const)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ] at hbase ⊢
    refine (hbase.const_mul (hemiMult d l : ℝ)).mono'
      ((hbase.aestronglyMeasurable).mul hmeas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs]
    have hnn : 0 ≤ (τ - u) ^ (γ - 1) := rpow_nonneg (by linarith [hu.2]) _
    split_ifs
    · simp only [mul_one]
      rw [abs_of_nonneg (mul_nonneg hnn (Nat.cast_nonneg _)), mul_comm]
    · simp only [mul_zero, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hnn
  have hsum_int : ∑ l ∈ Finset.Icc 1 M,
      (hemiMult d l : ℝ) * posPart (τ - (hemiEig d l : ℝ)) ^ γ =
      γ * ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 1) *
        (∑ l ∈ Finset.Icc 1 M,
          (hemiMult d l : ℝ) * (if (hemiEig d l : ℝ) ≤ u then (1 : ℝ) else 0)) := by
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum,
      ← intervalIntegral_finset_sum_aux (Finset.Icc 1 M) _ 0 τ hterm_int]
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [Finset.mul_sum]
  rw [hsum_int]
  -- On `u ∈ [0, τ]`, the inner sum equals `hemiCount d 1 u ≤ hemiWeyl d 1 u`
  have hinner_eq : ∀ u ∈ Set.Icc (0 : ℝ) τ,
      (∑ l ∈ Finset.Icc 1 M,
        (hemiMult d l : ℝ) * (if (hemiEig d l : ℝ) ≤ u then (1 : ℝ) else 0)) =
      hemiCount d 1 u := by
    intro u hu
    unfold hemiCount
    simp only [not_lt.mpr hu.1, ↓reduceIte]
    have hsqrt_le : Nat.sqrt ⌊u⌋₊ ≤ M := Nat.sqrt_le_sqrt (Nat.floor_mono hu.2)
    rw [hemiCountNat_succ_eq_sum_of_ge hd hsqrt_le, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hiff : (hemiEig d l : ℝ) ≤ u ↔ hemiEig d l ≤ ⌊u⌋₊ :=
      (Nat.le_floor_iff hu.1).symm
    by_cases h1 : (hemiEig d l : ℝ) ≤ u
    · have h2 : hemiEig d l ≤ ⌊u⌋₊ := hiff.mp h1
      simp [h1, h2, hemiCountNat]
    · have h2 : ¬ hemiEig d l ≤ ⌊u⌋₊ := fun h => h1 (hiff.mpr h)
      simp [h1, h2]
  have hW_int : IntervalIntegrable (fun u : ℝ => (τ - u) ^ (γ - 1) * hemiWeyl d 1 u) volume 0 τ := by
    have h1 := beta_kernel_integrable_general (γ₁ := 0) (γ₂ := γ) (m := (d : ℝ)) (a := 0) (τ := τ)
      le_rfl hγ hd_pos.le (by linarith) le_rfl hτ
    have h2 := h1.const_mul (L 0 (d : ℝ) * hemisphereVol d)
    refine h2.congr fun u hu => ?_
    rw [Set.uIoc_of_le hτ] at hu
    unfold hemiWeyl weyl
    simp only [Nat.cast_one, one_mul, pow_one, sub_zero, zero_add, posPart_eq_self hu.1.le]
    ring
  have hF_int : IntervalIntegrable
      (fun u : ℝ => (τ - u) ^ (γ - 1) *
        (∑ l ∈ Finset.Icc 1 M,
          (hemiMult d l : ℝ) * (if (hemiEig d l : ℝ) ≤ u then (1 : ℝ) else 0))) volume 0 τ := by
    have h := IntervalIntegrable.sum (Finset.Icc 1 M) hterm_int
    refine h.congr fun u _ => ?_
    simp only [Finset.sum_apply, Finset.mul_sum]
  have hmono : ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 1) *
        (∑ l ∈ Finset.Icc 1 M,
          (hemiMult d l : ℝ) * (if (hemiEig d l : ℝ) ≤ u then (1 : ℝ) else 0)) ≤
      ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 1) * hemiWeyl d 1 u := by
    refine intervalIntegral.integral_mono_on hτ hF_int hW_int fun u hu => ?_
    rw [hinner_eq u hu]
    exact mul_le_mul_of_nonneg_left (hN u hu.1) (rpow_nonneg (by linarith [hu.2]) _)
  have hW_eval : γ * ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 1) * hemiWeyl d 1 u =
      rieszCl (d : ℝ) (hemisphereVol d) 1 γ τ := by
    have hb := beta_integral_lifting_general (γ₁ := 0) (γ₂ := γ) (m := (d : ℝ)) (a := 0) (τ := τ)
      le_rfl hγ hd_pos.le (by linarith) le_rfl hτ
    have hG : Gamma (γ + 1) / (Gamma ((0 : ℝ) + 1) * Gamma (γ - 0)) = γ := by
      rw [zero_add, Gamma_one, one_mul, sub_zero, Gamma_add_one hγ.ne']
      have : Gamma γ ≠ 0 := (Gamma_pos_of_pos hγ).ne'
      field_simp
    rw [hG] at hb
    simp only [sub_zero, zero_add] at hb
    rw [posPart_eq_self hτ] at hb
    have hrew : ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 1) * hemiWeyl d 1 u =
        (L 0 (d : ℝ) * hemisphereVol d) *
          ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 1) * posPart u ^ ((d : ℝ) / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_of_le hτ, intervalIntegral.integral_of_le hτ]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      unfold hemiWeyl weyl
      simp only [Nat.cast_one, one_mul, pow_one, posPart_eq_self hu.1.le]
      ring
    rw [hrew, ← mul_assoc, mul_comm γ, mul_assoc, hb]
    unfold rieszCl
    simp only [Nat.cast_one, one_mul, pow_one]
    have hL0 : L 0 (d : ℝ) ≠ 0 := (L_pos le_rfl hd_pos.le).ne'
    field_simp
  calc γ * ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 1) *
          (∑ l ∈ Finset.Icc 1 M,
            (hemiMult d l : ℝ) * (if (hemiEig d l : ℝ) ≤ u then (1 : ℝ) else 0))
      ≤ γ * ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 1) * hemiWeyl d 1 u :=
        mul_le_mul_of_nonneg_left hmono hγ.le
    _ = rieszCl (d : ℝ) (hemisphereVol d) 1 γ τ := hW_eval

/-- Aizenman-Lieb lifting for `S^d_+` from any order `0 < γ₁ ≤ γ₂`. -/
theorem hemiRiesz_lift_pos {d : ℕ} {γ₁ γ₂ : ℝ} (hd : 1 ≤ d) (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂)
    (hR : ∀ u, 0 ≤ u → hemiRiesz d γ₁ u ≤ rieszCl (d : ℝ) (hemisphereVol d) 1 γ₁ u) :
    ∀ τ, 0 ≤ τ → hemiRiesz d γ₂ τ ≤ rieszCl (d : ℝ) (hemisphereVol d) 1 γ₂ τ := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_lt
  · exact hR
  intro τ hτ
  set M : ℕ := Nat.sqrt ⌊τ⌋₊
  have hγ₂ : 0 < γ₂ := lt_trans hγ₁ hγ_lt
  rw [hemiRiesz_eq_sum_of_ge hd hγ₂ hτ le_rfl]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  set C_AL : ℝ := Gamma (γ₂ + 1) / (Gamma (γ₁ + 1) * Gamma (γ₂ - γ₁))
  have hCAL_pos : 0 < C_AL := by
    simp only [C_AL]
    have h1 := Gamma_pos_of_pos (by linarith : 0 < γ₂ + 1)
    have h2 := Gamma_pos_of_pos (by linarith : 0 < γ₁ + 1)
    have h3 := Gamma_pos_of_pos (by linarith : 0 < γ₂ - γ₁)
    positivity
  have hterm_eq : ∀ l ∈ Finset.Icc 1 M,
      (hemiMult d l : ℝ) * posPart (τ - (hemiEig d l : ℝ)) ^ γ₂ =
      C_AL * ∫ u in (0 : ℝ)..τ,
        (τ - u) ^ (γ₂ - γ₁ - 1) * ((hemiMult d l : ℝ) * posPart (u - (hemiEig d l : ℝ)) ^ γ₁) := by
    intro l _
    have hb := beta_integral_lifting_point hγ₁ hγ_lt (Nat.cast_nonneg (hemiEig d l)) hτ
    have hpull : ∫ u in (0 : ℝ)..τ,
        (τ - u) ^ (γ₂ - γ₁ - 1) * ((hemiMult d l : ℝ) * posPart (u - (hemiEig d l : ℝ)) ^ γ₁) =
      (hemiMult d l : ℝ) * ∫ u in (0 : ℝ)..τ,
        (τ - u) ^ (γ₂ - γ₁ - 1) * posPart (u - (hemiEig d l : ℝ)) ^ γ₁ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => by ring
    rw [hpull, ← mul_assoc, mul_comm C_AL, mul_assoc]
    simp only [C_AL] at hb ⊢
    rw [hb]
  have hterm_int : ∀ l ∈ Finset.Icc 1 M,
      IntervalIntegrable
        (fun u : ℝ => (τ - u) ^ (γ₂ - γ₁ - 1) *
          ((hemiMult d l : ℝ) * posPart (u - (hemiEig d l : ℝ)) ^ γ₁))
        volume 0 τ := by
    intro l _
    have hb := beta_kernel_integrable_general (γ₁ := γ₁) (γ₂ := γ₂) (m := 0)
      (a := (hemiEig d l : ℝ)) (τ := τ) hγ₁.le hγ_lt le_rfl (by linarith) (Nat.cast_nonneg _) hτ
    have hsc := hb.const_mul (hemiMult d l : ℝ)
    refine hsc.congr fun u _ => by simp only [zero_div, add_zero]; ring
  have hsum_int : ∑ l ∈ Finset.Icc 1 M,
      (hemiMult d l : ℝ) * posPart (τ - (hemiEig d l : ℝ)) ^ γ₂ =
      C_AL * ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ₂ - γ₁ - 1) *
        (∑ l ∈ Finset.Icc 1 M, (hemiMult d l : ℝ) * posPart (u - (hemiEig d l : ℝ)) ^ γ₁) := by
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum,
      ← intervalIntegral_finset_sum_aux (Finset.Icc 1 M) _ 0 τ hterm_int]
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [Finset.mul_sum]
  rw [hsum_int]
  have hinner_eq : ∀ u ∈ Set.Icc (0 : ℝ) τ,
      (∑ l ∈ Finset.Icc 1 M, (hemiMult d l : ℝ) * posPart (u - (hemiEig d l : ℝ)) ^ γ₁) =
      hemiRiesz d γ₁ u := fun u hu =>
    (hemiRiesz_eq_sum_of_ge hd hγ₁ hu.1 (Nat.sqrt_le_sqrt (Nat.floor_mono hu.2))).symm
  have hF_int : IntervalIntegrable
      (fun u : ℝ => (τ - u) ^ (γ₂ - γ₁ - 1) *
        (∑ l ∈ Finset.Icc 1 M, (hemiMult d l : ℝ) * posPart (u - (hemiEig d l : ℝ)) ^ γ₁))
      volume 0 τ := by
    have h := IntervalIntegrable.sum (Finset.Icc 1 M) hterm_int
    refine h.congr fun u _ => by simp only [Finset.sum_apply, Finset.mul_sum]
  have hW_int : IntervalIntegrable
      (fun u : ℝ => (τ - u) ^ (γ₂ - γ₁ - 1) * rieszCl (d : ℝ) (hemisphereVol d) 1 γ₁ u)
      volume 0 τ := by
    have h1 := beta_kernel_integrable_general (γ₁ := γ₁) (γ₂ := γ₂) (m := (d : ℝ)) (a := 0) (τ := τ)
      hγ₁.le hγ_lt hd_pos.le (by linarith) le_rfl hτ
    have h2 := h1.const_mul (L γ₁ (d : ℝ) * hemisphereVol d)
    refine h2.congr fun u hu => ?_
    rw [Set.uIoc_of_le hτ] at hu
    unfold rieszCl
    simp only [Nat.cast_one, one_mul, pow_one, sub_zero, posPart_eq_self hu.1.le]
    ring
  have hmono : ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ₂ - γ₁ - 1) *
        (∑ l ∈ Finset.Icc 1 M, (hemiMult d l : ℝ) * posPart (u - (hemiEig d l : ℝ)) ^ γ₁) ≤
      ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ₂ - γ₁ - 1) * rieszCl (d : ℝ) (hemisphereVol d) 1 γ₁ u := by
    refine intervalIntegral.integral_mono_on hτ hF_int hW_int fun u hu => ?_
    rw [hinner_eq u hu]
    exact mul_le_mul_of_nonneg_left (hR u hu.1) (rpow_nonneg (by linarith [hu.2]) _)
  have hW_eval : C_AL * ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ₂ - γ₁ - 1) *
        rieszCl (d : ℝ) (hemisphereVol d) 1 γ₁ u =
      rieszCl (d : ℝ) (hemisphereVol d) 1 γ₂ τ := by
    have hb := beta_integral_lifting_general (γ₁ := γ₁) (γ₂ := γ₂) (m := (d : ℝ)) (a := 0) (τ := τ)
      hγ₁.le hγ_lt hd_pos.le (by linarith) le_rfl hτ
    rw [sub_zero, posPart_eq_self hτ] at hb
    have hrew : ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ₂ - γ₁ - 1) *
          rieszCl (d : ℝ) (hemisphereVol d) 1 γ₁ u =
        (L γ₁ (d : ℝ) * hemisphereVol d) *
          ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ₂ - γ₁ - 1) * posPart (u - 0) ^ (γ₁ + (d : ℝ) / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_of_le hτ, intervalIntegral.integral_of_le hτ]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      unfold rieszCl
      simp only [Nat.cast_one, one_mul, pow_one, sub_zero, posPart_eq_self hu.1.le]
      ring
    rw [hrew, ← mul_assoc, mul_comm C_AL, mul_assoc]
    simp only [C_AL] at hb ⊢
    rw [hb]
    unfold rieszCl
    simp only [Nat.cast_one, one_mul, pow_one]
    have hL1 : L γ₁ (d : ℝ) ≠ 0 := (L_pos hγ₁.le hd_pos.le).ne'
    field_simp
  calc C_AL * ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ₂ - γ₁ - 1) *
          (∑ l ∈ Finset.Icc 1 M, (hemiMult d l : ℝ) * posPart (u - (hemiEig d l : ℝ)) ^ γ₁)
      ≤ C_AL * ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ₂ - γ₁ - 1) *
          rieszCl (d : ℝ) (hemisphereVol d) 1 γ₁ u :=
        mul_le_mul_of_nonneg_left hmono hCAL_pos.le
    _ = rieszCl (d : ℝ) (hemisphereVol d) 1 γ₂ τ := hW_eval

/-- **Shifted Upward Propagation on `S^d_+`**:
If `hemiCount d n Λ ≤ hemiWeyl d n (Λ + s)` for all `Λ ≥ 0` (with `s ≥ 0`) AND
`hemiRiesz d (n d / 2) u ≤ rieszCl d |S^d_+| 1 (n d / 2) u` for all `u ≥ 0`, then
`hemiCount d (n + 1) Λ ≤ hemiWeyl d (n + 1) (Λ + s)` for all `Λ ≥ 0`! -/
theorem hemi_propagate_shifted {d n : ℕ} {s : ℝ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (hs : 0 ≤ s)
    (hPrev : ∀ Λ, 0 ≤ Λ → hemiCount d n Λ ≤ hemiWeyl d n (Λ + s))
    (hRiesz : ∀ u, 0 ≤ u →
      hemiRiesz d ((n : ℝ) * (d : ℝ) / 2) u ≤
        rieszCl (d : ℝ) (hemisphereVol d) 1 ((n : ℝ) * (d : ℝ) / 2) u) :
    ∀ Λ, 0 ≤ Λ → hemiCount d (n + 1) Λ ≤ hemiWeyl d (n + 1) (Λ + s) := by
  intro Λ hΛ
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hg_pos : (0 : ℝ) < (n : ℝ) * (d : ℝ) / 2 := by positivity
  have hV_pos : 0 < hemisphereVol d := hemisphereVol_pos d
  have hslice : hemiCount d (n + 1) Λ ≤
      L 0 ((n : ℝ) * (d : ℝ)) * (hemisphereVol d) ^ n *
        hemiRiesz d ((n : ℝ) * (d : ℝ) / 2) (Λ + s) := by
    unfold hemiCount
    simp only [not_lt.mpr hΛ, ↓reduceIte]
    set N : ℕ := ⌊Λ⌋₊
    have hN_le : (N : ℝ) ≤ Λ := Nat.floor_le hΛ
    rw [hemiCountNat_succ_eq_sum_sqrt hd, Nat.cast_sum]
    set M : ℕ := max (Nat.sqrt N) (Nat.sqrt ⌊Λ + s⌋₊)
    rw [hemiRiesz_eq_sum_of_ge hd hg_pos (by linarith) (le_max_right _ _), Finset.mul_sum]
    have h1 : ∑ l ∈ Finset.Icc 1 (Nat.sqrt N),
          ((if hemiEig d l ≤ N then hemiMult d l * hemiCountNat d n (N - hemiEig d l) else 0 : ℕ) : ℝ) ≤
        ∑ l ∈ Finset.Icc 1 (Nat.sqrt N),
          L 0 ((n : ℝ) * (d : ℝ)) * (hemisphereVol d) ^ n *
            ((hemiMult d l : ℝ) * posPart (Λ + s - (hemiEig d l : ℝ)) ^ ((n : ℝ) * (d : ℝ) / 2)) := by
      refine Finset.sum_le_sum fun l _ => ?_
      split_ifs with hle
      · rw [Nat.cast_mul]
        have hsub_nn : (0 : ℝ) ≤ ((N - hemiEig d l : ℕ) : ℝ) := Nat.cast_nonneg _
        have hcnt := hPrev ((N - hemiEig d l : ℕ) : ℝ) hsub_nn
        unfold hemiCount at hcnt
        simp only [not_lt.mpr hsub_nn, ↓reduceIte, Nat.floor_natCast] at hcnt
        have harg_le : ((N - hemiEig d l : ℕ) : ℝ) + s ≤ posPart (Λ + s - (hemiEig d l : ℝ)) := by
          have hcast : ((N - hemiEig d l : ℕ) : ℝ) = (N : ℝ) - (hemiEig d l : ℝ) :=
            Nat.cast_sub hle
          rw [hcast, posPart_eq_self (by linarith)]
          linarith
        have hW_mono : hemiWeyl d n (((N - hemiEig d l : ℕ) : ℝ) + s) ≤
            L 0 ((n : ℝ) * (d : ℝ)) * (hemisphereVol d) ^ n *
              posPart (Λ + s - (hemiEig d l : ℝ)) ^ ((n : ℝ) * (d : ℝ) / 2) := by
          unfold hemiWeyl weyl
          have hL0 : 0 ≤ L 0 ((n : ℝ) * (d : ℝ)) * (hemisphereVol d) ^ n :=
            mul_nonneg (L_pos le_rfl (by positivity)).le (pow_nonneg hV_pos.le n)
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by linarith) harg_le hg_pos.le) hL0
        have hstep := mul_le_mul_of_nonneg_left (hcnt.trans hW_mono) (Nat.cast_nonneg (hemiMult d l))
        linarith
      · simp only [Nat.cast_zero]
        have hL0 : 0 ≤ L 0 ((n : ℝ) * (d : ℝ)) := (L_pos le_rfl (by positivity)).le
        exact mul_nonneg (mul_nonneg hL0 (pow_nonneg hV_pos.le n))
          (mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg (posPart_nonneg _) _))
    refine h1.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun l _ _ => ?_)
    have hL0 : 0 ≤ L 0 ((n : ℝ) * (d : ℝ)) := (L_pos le_rfl (by positivity)).le
    exact mul_nonneg (mul_nonneg hL0 (pow_nonneg hV_pos.le n))
      (mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg (posPart_nonneg _) _))
  -- Combine `hslice` with `hRiesz (Λ + s)` directly via `L_mixed_product`
  have hR := hRiesz (Λ + s) (by linarith)
  have hcoeff_nn : 0 ≤ L 0 ((n : ℝ) * (d : ℝ)) * (hemisphereVol d) ^ n :=
    mul_nonneg (L_pos le_rfl (by positivity)).le (pow_nonneg hV_pos.le n)
  refine hslice.trans ((mul_le_mul_of_nonneg_left hR hcoeff_nn).trans ?_)
  unfold rieszCl hemiWeyl weyl
  have hL := L_mixed_product (d := (d : ℝ)) (m := (d : ℝ)) hd_pos.le n
  have hcast : ((n + 1 : ℕ) : ℝ) * (d : ℝ) = (n : ℝ) * (d : ℝ) + (d : ℝ) := by push_cast; ring
  have hexp : (n : ℝ) * (d : ℝ) / 2 + 1 * (d : ℝ) / 2 = ((n + 1 : ℕ) : ℝ) * (d : ℝ) / 2 := by
    rw [hcast]; ring
  rw [Nat.cast_one, pow_one, hexp, hcast]
  have hpow : (hemisphereVol d) ^ n * hemisphereVol d = (hemisphereVol d) ^ (n + 1) := by
    rw [pow_succ]
  calc L 0 ((n : ℝ) * (d : ℝ)) * (hemisphereVol d) ^ n *
          (L ((n : ℝ) * (d : ℝ) / 2) (1 * (d : ℝ)) * hemisphereVol d *
            (Λ + s) ^ (((n : ℝ) * (d : ℝ) + (d : ℝ)) / 2))
      = (L 0 ((n : ℝ) * (d : ℝ)) * L ((n : ℝ) * (d : ℝ) / 2) (d : ℝ)) *
          ((hemisphereVol d) ^ n * hemisphereVol d) *
          (Λ + s) ^ (((n : ℝ) * (d : ℝ) + (d : ℝ)) / 2) := by rw [one_mul]; ring
    _ = L 0 ((n : ℝ) * (d : ℝ) + (d : ℝ)) * (hemisphereVol d) ^ (n + 1) *
          (Λ + s) ^ (((n : ℝ) * (d : ℝ) + (d : ℝ)) / 2) := by rw [hL, hpow]
    _ ≤ L 0 ((n : ℝ) * (d : ℝ) + (d : ℝ)) * (hemisphereVol d) ^ (n + 1) *
          (Λ + s) ^ (((n : ℝ) * (d : ℝ) + (d : ℝ)) / 2) := le_rfl

/-! ### Part 3: Unimodal Lattice Sum-vs-Integral Bounds -/

/-- Upper unimodal lattice sum bound: if `f ≥ 0` is continuous on `[a, b]`, monotone on `[a, m]`,
antitone on `[m, b]`, and bounded by `M` on `[a, b]`, then for any translated integer lattice
`x_k = x₀ + k` (`k ∈ Finset.Icc k₀ k₁`) lying in `[a, b]`,
`∑_{k=k₀}^{k₁} f(x₀ + k) ≤ ∫_a^b f(x) dx + M`. -/
theorem unimodal_sum_le_integral_add_max {f : ℝ → ℝ} {a m b x₀ M : ℝ} {k₀ k₁ : ℤ}
    (ham : a ≤ m) (hmb : m ≤ b)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_nn : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hf_leM : ∀ x ∈ Set.Icc a b, f x ≤ M)
    (hf_inc : MonotoneOn f (Set.Icc a m))
    (hf_dec : AntitoneOn f (Set.Icc m b))
    (hlat : ∀ k ∈ Finset.Icc k₀ k₁, x₀ + (k : ℝ) ∈ Set.Icc a b) :
    ∑ k ∈ Finset.Icc k₀ k₁, f (x₀ + (k : ℝ)) ≤ (∫ x in a..b, f x) + M := by
  have hab : a ≤ b := ham.trans hmb
  have hf_int : ∀ u v, a ≤ u → u ≤ v → v ≤ b → IntervalIntegrable f volume u v := by
    intro u v hau huv hvb
    exact (hf_cont.mono (Set.Icc_subset_Icc hau hvb)).intervalIntegrable_of_Icc huv
  by_cases hne : k₁ < k₀
  · rw [Finset.Icc_eq_empty_of_lt hne, Finset.sum_empty]
    have hM_nn : 0 ≤ M := le_trans (hf_nn m ⟨ham, hmb⟩) (hf_leM m ⟨ham, hmb⟩)
    have hint_nn : 0 ≤ ∫ x in a..b, f x :=
      intervalIntegral.integral_nonneg hab fun x hx => hf_nn x hx
    linarith
  push Not at hne
  -- Let `k_* = ⌊m - x₀⌋`, so `x₀ + k_* ≤ m < x₀ + (k_* + 1)`.
  set ks : ℤ := Int.floor (m - x₀)
  have hks_le : x₀ + (ks : ℝ) ≤ m := by linarith [Int.floor_le (m - x₀)]
  have hks_gt : m < x₀ + ((ks + 1 : ℤ) : ℝ) := by
    push_cast; linarith [Int.lt_floor_add_one (m - x₀)]
  -- Split `Icc k₀ k₁` into left (`k ≤ ks - 1`), middle (`ks`, `ks + 1`), right (`k ≥ ks + 2`).
  -- Left sum: for `k₀ ≤ k ≤ min k₁ (ks - 1)`, `f(x₀ + k) ≤ ∫_{x₀+k}^{x₀+k+1} f`.
  -- Right sum: for `max k₀ (ks + 2) ≤ k ≤ k₁`, `f(x₀ + k) ≤ ∫_{x₀+k-1}^{x₀+k} f`.
  -- Let us prove two general monotone Riemann sum lemmas for any `p ≤ q`!
  have hleft_sum : ∀ p q : ℤ, p ≤ q + 1 →
      (∀ k, p ≤ k → k ≤ q → a ≤ x₀ + (k : ℝ) ∧ x₀ + (k : ℝ) + 1 ≤ m) →
      ∑ k ∈ Finset.Icc p q, f (x₀ + (k : ℝ)) ≤
        if p ≤ q then ∫ x in (x₀ + (p : ℝ))..(x₀ + ((q + 1 : ℤ) : ℝ)), f x else 0 := by
    intro p q hpq hdom
    by_cases hle : p ≤ q
    · simp only [hle, ↓reduceIte]
      obtain ⟨N, hq_eq⟩ : ∃ N : ℕ, q = p + (N : ℤ) := ⟨(q - p).toNat, by omega⟩
      subst hq_eq
      clear hpq hle
      induction N with
      | zero =>
        simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]
        have hd0 := hdom p le_rfl (by omega)
        have hstep : f (x₀ + (p : ℝ)) = ∫ _x in (x₀ + (p : ℝ))..(x₀ + ((p + 1 : ℤ) : ℝ)),
            f (x₀ + (p : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          push_cast; ring
        rw [hstep]
        refine intervalIntegral.integral_mono_on (by push_cast; linarith)
          intervalIntegrable_const (hf_int _ _ hd0.1 (by push_cast; linarith)
            (by push_cast; linarith [hd0.2, hmb])) fun x hx => ?_
        exact hf_inc ⟨hd0.1, by linarith [hd0.2]⟩ ⟨le_trans hd0.1 hx.1, by push_cast at hx; linarith [hx.2, hd0.2]⟩ hx.1
      | succ n ih =>
        have hsplit : Finset.Icc p (p + ((n + 1 : ℕ) : ℤ)) =
            insert (p + ((n + 1 : ℕ) : ℤ)) (Finset.Icc p (p + (n : ℤ))) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have hih := ih (fun k hk1 hk2 => hdom k hk1 (by omega))
        have hd_last := hdom (p + ((n + 1 : ℕ) : ℤ)) (by omega) le_rfl
        have hd_first := hdom p le_rfl (by omega)
        have hlast_b : x₀ + ((p + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) + 1 ≤ m := hd_last.2
        push_cast at hlast_b
        have hlast_le : f (x₀ + ((p + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) ≤
            ∫ x in (x₀ + ((p + (n : ℤ) + 1 : ℤ) : ℝ))..(x₀ + ((p + ((n + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ)),
              f x := by
          have heq1 : ((p + (n : ℤ) + 1 : ℤ) : ℝ) = ((p + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
            push_cast; ring
          rw [heq1]
          have hstep : f (x₀ + ((p + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) =
              ∫ _x in (x₀ + ((p + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ))..
                (x₀ + ((p + ((n + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ)),
                f (x₀ + ((p + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
          rw [hstep]
          refine intervalIntegral.integral_mono_on (by push_cast; linarith)
            intervalIntegrable_const (hf_int (x₀ + ((p + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ))
              (x₀ + ((p + ((n + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ))
              hd_last.1 (by push_cast; linarith) (by push_cast; linarith [hlast_b, hmb])) fun x hx => ?_
          exact hf_inc ⟨hd_last.1, by linarith [hd_last.2]⟩
            ⟨le_trans hd_last.1 hx.1, by push_cast at hx; linarith [hx.2, hlast_b]⟩ hx.1
        have hcomb := intervalIntegral.integral_add_adjacent_intervals
          (hf_int (x₀ + (p : ℝ)) (x₀ + ((p + (n : ℤ) + 1 : ℤ) : ℝ))
            hd_first.1 (by push_cast; linarith) (by push_cast; linarith [hlast_b, hmb]))
          (hf_int (x₀ + ((p + (n : ℤ) + 1 : ℤ) : ℝ))
            (x₀ + ((p + ((n + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ))
            (by push_cast; linarith [hd_first.1]) (by push_cast; linarith)
            (by push_cast; linarith [hlast_b, hmb]))
        linarith
    · simp only [hle, ↓reduceIte, Finset.Icc_eq_empty_of_lt (not_le.mp hle), Finset.sum_empty]
      exact le_rfl
  -- Similarly for the decreasing right half: `f(x₀ + k) ≤ ∫_{x₀+k-1}^{x₀+k} f`
  have hright_sum : ∀ p q : ℤ, p ≤ q + 1 →
      (∀ k, p ≤ k → k ≤ q → m ≤ x₀ + (k : ℝ) - 1 ∧ x₀ + (k : ℝ) ≤ b) →
      ∑ k ∈ Finset.Icc p q, f (x₀ + (k : ℝ)) ≤
        if p ≤ q then ∫ x in (x₀ + ((p - 1 : ℤ) : ℝ))..(x₀ + (q : ℝ)), f x else 0 := by
    intro p q hpq hdom
    by_cases hle : p ≤ q
    · simp only [hle, ↓reduceIte]
      obtain ⟨N, hq_eq⟩ : ∃ N : ℕ, q = p + (N : ℤ) := ⟨(q - p).toNat, by omega⟩
      subst hq_eq
      clear hpq hle
      induction N with
      | zero =>
        simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]
        have hd0 := hdom p le_rfl (by omega)
        have hstep : f (x₀ + (p : ℝ)) = ∫ _x in (x₀ + ((p - 1 : ℤ) : ℝ))..(x₀ + (p : ℝ)),
            f (x₀ + (p : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
        rw [hstep]
        refine intervalIntegral.integral_mono_on (by push_cast; linarith)
          intervalIntegrable_const (hf_int _ _ (by push_cast; linarith [ham, hd0.1])
            (by push_cast; linarith) hd0.2) fun x hx => ?_
        exact hf_dec ⟨by push_cast at hx; linarith [hx.1, hd0.1], le_trans hx.2 hd0.2⟩
          ⟨by linarith [hd0.1], hd0.2⟩ hx.2
      | succ n ih =>
        have hsplit : Finset.Icc p (p + ((n + 1 : ℕ) : ℤ)) =
            insert (p + ((n + 1 : ℕ) : ℤ)) (Finset.Icc p (p + (n : ℤ))) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have hih := ih (fun k hk1 hk2 => hdom k hk1 (by omega))
        have hd_last := hdom (p + ((n + 1 : ℕ) : ℤ)) (by omega) le_rfl
        have hd_first := hdom p le_rfl (by omega)
        have hlast_m : m ≤ x₀ + ((p + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) - 1 := hd_last.1
        push_cast at hlast_m
        have hlast_b : x₀ + ((p + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≤ b := hd_last.2
        push_cast at hlast_b
        have hlast_le : f (x₀ + ((p + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) ≤
            ∫ x in (x₀ + ((p + (n : ℤ) : ℤ) : ℝ))..(x₀ + ((p + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)),
              f x := by
          have hstep : f (x₀ + ((p + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) =
              ∫ _x in (x₀ + ((p + (n : ℤ) : ℤ) : ℝ))..(x₀ + ((p + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)),
                f (x₀ + ((p + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
          rw [hstep]
          refine intervalIntegral.integral_mono_on (by push_cast; linarith)
            intervalIntegrable_const (hf_int (x₀ + ((p + (n : ℤ) : ℤ) : ℝ))
              (x₀ + ((p + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ))
              (by push_cast; linarith [ham, hlast_m]) (by push_cast; linarith) hd_last.2) fun x hx => ?_
          exact hf_dec ⟨by push_cast at hx; linarith [hx.1, hlast_m], le_trans hx.2 hd_last.2⟩
            ⟨by linarith [hd_last.1], hd_last.2⟩ hx.2
        have hcomb := intervalIntegral.integral_add_adjacent_intervals
          (hf_int (x₀ + ((p - 1 : ℤ) : ℝ)) (x₀ + ((p + (n : ℤ) : ℤ) : ℝ))
            (by push_cast; linarith [ham, hd_first.1]) (by push_cast; linarith)
            (by push_cast; linarith [hlast_b]))
          (hf_int (x₀ + ((p + (n : ℤ) : ℤ) : ℝ)) (x₀ + ((p + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ))
            (by push_cast; linarith [ham, hlast_m]) (by push_cast; linarith) hd_last.2)
        linarith
    · simp only [hle, ↓reduceIte, Finset.Icc_eq_empty_of_lt (not_le.mp hle), Finset.sum_empty]
      exact le_rfl
  -- Now handle the three position regimes of `ks` relative to `[k₀, k₁]`:
  have hsub_int : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      ∫ x in u..v, f x ≤ ∫ x in a..b, f x := by
    intro u v hau huv hvb
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int a u le_rfl hau (huv.trans hvb)) (hf_int u v hau huv hvb)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int a v le_rfl (hau.trans huv) hvb) (hf_int v b (hau.trans huv) hvb le_rfl)
    have hnn1 : 0 ≤ ∫ x in a..u, f x :=
      intervalIntegral.integral_nonneg hau fun x hx => hf_nn x ⟨hx.1, hx.2.trans (huv.trans hvb)⟩
    have hnn2 : 0 ≤ ∫ x in v..b, f x :=
      intervalIntegral.integral_nonneg hvb fun x hx => hf_nn x ⟨(hau.trans huv).trans hx.1, hx.2⟩
    linarith
  by_cases hcase1 : k₁ ≤ ks
  · -- Entire lattice is on the increasing side `[a, m]`: peel off `k₁` (bounded by `M`)
    have hsplit : Finset.Icc k₀ k₁ = insert k₁ (Finset.Icc k₀ (k₁ - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hM1 : f (x₀ + (k₁ : ℝ)) ≤ M := hf_leM _ (hlat k₁ (Finset.mem_Icc.mpr ⟨hne, le_rfl⟩))
    have hL := hleft_sum k₀ (k₁ - 1) (by omega) (fun k hk1 hk2 => by
      have hm1 := hlat k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
      have hk_le : (k : ℝ) + 1 ≤ (ks : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ ks)
      exact ⟨hm1.1, by linarith⟩)
    split_ifs at hL with hle
    · have ha1 := (hlat k₀ (Finset.mem_Icc.mpr ⟨le_rfl, hne⟩)).1
      have hb1 := (hlat k₁ (Finset.mem_Icc.mpr ⟨hne, le_rfl⟩)).2
      have hk01 : (k₀ : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hne
      have hsub := hsub_int (x₀ + (k₀ : ℝ)) (x₀ + ((k₁ - 1 + 1 : ℤ) : ℝ)) ha1
        (by push_cast; linarith) (by push_cast; linarith)
      linarith
    · have hint_nn : 0 ≤ ∫ x in a..b, f x :=
        intervalIntegral.integral_nonneg hab fun x hx => hf_nn x hx
      linarith
  · push Not at hcase1
    by_cases hcase2 : ks + 1 ≤ k₀
    · -- Entire lattice is on the decreasing side `[m, b]`: peel off `k₀` (bounded by `M`)
      have hsplit : Finset.Icc k₀ k₁ = insert k₀ (Finset.Icc (k₀ + 1) k₁) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hM0 : f (x₀ + (k₀ : ℝ)) ≤ M := hf_leM _ (hlat k₀ (Finset.mem_Icc.mpr ⟨le_rfl, hne⟩))
      have hR := hright_sum (k₀ + 1) k₁ (by omega) (fun k hk1 hk2 => by
        have hm1 := hlat k (Finset.mem_Icc.mpr ⟨by omega, hk2⟩)
        have hk_ge : ((ks + 1 : ℤ) : ℝ) ≤ (k : ℝ) - 1 := by
          have : ks + 2 ≤ k := by omega
          have hcast : ((ks + 2 : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
          push_cast at hcast ⊢; linarith
        exact ⟨by linarith [hks_gt], hm1.2⟩)
      split_ifs at hR with hle
      · have ha1 := (hlat k₀ (Finset.mem_Icc.mpr ⟨le_rfl, hne⟩)).1
        have hb1 := (hlat k₁ (Finset.mem_Icc.mpr ⟨hne, le_rfl⟩)).2
        have hk01 : (k₀ : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hne
        have hsub := hsub_int (x₀ + ((k₀ + 1 - 1 : ℤ) : ℝ)) (x₀ + (k₁ : ℝ))
          (by push_cast; linarith) (by push_cast; linarith) hb1
        linarith
      · have hint_nn : 0 ≤ ∫ x in a..b, f x :=
          intervalIntegral.integral_nonneg hab fun x hx => hf_nn x hx
        linarith
    · -- Straddling case: `k₀ ≤ ks` and `ks + 1 ≤ k₁`, so BOTH `ks` and `ks + 1` lie in `[k₀, k₁]`!
      push Not at hcase2
      have hks_mem : ks ∈ Finset.Icc k₀ k₁ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hks1_mem : ks + 1 ∈ Finset.Icc k₀ k₁ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hks_in := hlat ks hks_mem
      have hks1_in := hlat (ks + 1) hks1_mem
      -- Split `Icc k₀ k₁` into `Icc k₀ (ks - 1)`, `{ks, ks + 1}`, `Icc (ks + 2) k₁`
      have hpart : ∑ k ∈ Finset.Icc k₀ k₁, f (x₀ + (k : ℝ)) =
          (∑ k ∈ Finset.Icc k₀ (ks - 1), f (x₀ + (k : ℝ))) +
          (f (x₀ + (ks : ℝ)) + f (x₀ + ((ks + 1 : ℤ) : ℝ))) +
          (∑ k ∈ Finset.Icc (ks + 2) k₁, f (x₀ + (k : ℝ))) := by
        have hd1 : Disjoint (Finset.Icc k₀ (ks - 1)) ({ks, ks + 1} : Finset ℤ) := by
          rw [Finset.disjoint_iff_ne]
          intro x hx y hy
          rw [Finset.mem_Icc] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          omega
        have hd2 : Disjoint (Finset.Icc k₀ (ks - 1) ∪ ({ks, ks + 1} : Finset ℤ))
            (Finset.Icc (ks + 2) k₁) := by
          rw [Finset.disjoint_iff_ne]
          intro x hx y hy
          simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx hy
          omega
        have hunion : Finset.Icc k₀ k₁ =
            (Finset.Icc k₀ (ks - 1) ∪ ({ks, ks + 1} : Finset ℤ)) ∪ Finset.Icc (ks + 2) k₁ := by
          ext k
          simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
          omega
        rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1,
          Finset.sum_pair (by omega : ks ≠ ks + 1)]
      rw [hpart]
      -- Middle pair bound: `f(x₀ + ks) + f(x₀ + ks + 1) ≤ (∫_{x₀+ks}^{x₀+ks+1} f) + M`
      have hmid_le : f (x₀ + (ks : ℝ)) + f (x₀ + ((ks + 1 : ℤ) : ℝ)) ≤
          (∫ x in (x₀ + (ks : ℝ))..(x₀ + ((ks + 1 : ℤ) : ℝ)), f x) + M := by
        set u := x₀ + (ks : ℝ)
        set v := x₀ + ((ks + 1 : ℤ) : ℝ)
        have huv_len : v - u = 1 := by simp only [u, v]; push_cast; ring
        have h1 : (m - u) * f u ≤ ∫ x in u..m, f x := by
          have hc : (m - u) * f u = ∫ _x in u..m, f u := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
          rw [hc]
          refine intervalIntegral.integral_mono_on hks_le intervalIntegrable_const
            (hf_int u m hks_in.1 hks_le hmb) fun x hx =>
              hf_inc ⟨hks_in.1, hks_le⟩ ⟨le_trans hks_in.1 hx.1, hx.2⟩ hx.1
        have h2 : (v - m) * f v ≤ ∫ x in m..v, f x := by
          have hc : (v - m) * f v = ∫ _x in m..v, f v := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
          rw [hc]
          refine intervalIntegral.integral_mono_on hks_gt.le intervalIntegrable_const
            (hf_int m v ham hks_gt.le hks1_in.2) fun x hx =>
              hf_dec ⟨hx.1, le_trans hx.2 hks1_in.2⟩ ⟨hks_gt.le, hks1_in.2⟩ hx.2
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hf_int u m hks_in.1 hks_le hmb) (hf_int m v ham hks_gt.le hks1_in.2)
        have hmin_le : min (f u) (f v) ≤ ∫ x in u..v, f x := by
          have h1' : (m - u) * min (f u) (f v) ≤ (m - u) * f u :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
          have h2' : (v - m) * min (f u) (f v) ≤ (v - m) * f v :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
          have hsum_w : (m - u) * min (f u) (f v) + (v - m) * min (f u) (f v) = min (f u) (f v) := by
            calc (m - u) * min (f u) (f v) + (v - m) * min (f u) (f v)
                = (v - u) * min (f u) (f v) := by ring
              _ = 1 * min (f u) (f v) := by rw [huv_len]
              _ = min (f u) (f v) := one_mul _
          linarith
        have hmax_le : max (f u) (f v) ≤ M := max_le (hf_leM u hks_in) (hf_leM v hks1_in)
        have hpm : f u + f v = min (f u) (f v) + max (f u) (f v) := (min_add_max _ _).symm
        linarith
      -- Left integral ≤ `∫_{a}^{x₀+ks} f`, Right integral ≤ `∫_{x₀+ks+1}^{b} f`
      have hL_le : ∑ k ∈ Finset.Icc k₀ (ks - 1), f (x₀ + (k : ℝ)) ≤
          ∫ x in a..(x₀ + (ks : ℝ)), f x := by
        have hL := hleft_sum k₀ (ks - 1) (by omega) (fun k hk1 hk2 => by
          have hm1 := hlat k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
          have hk_le : (k : ℝ) + 1 ≤ (ks : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ ks)
          exact ⟨hm1.1, by linarith⟩)
        split_ifs at hL with hle
        · have hk0_in := hlat k₀ (Finset.mem_Icc.mpr ⟨le_rfl, hne⟩)
          have hk0s : (k₀ : ℝ) ≤ (ks : ℝ) := by exact_mod_cast (by omega : k₀ ≤ ks)
          have h1 := intervalIntegral.integral_add_adjacent_intervals
            (hf_int a (x₀ + (k₀ : ℝ)) le_rfl hk0_in.1 hk0_in.2)
            (hf_int (x₀ + (k₀ : ℝ)) (x₀ + (ks : ℝ)) hk0_in.1 (by linarith) hks_in.2)
          have hnn : 0 ≤ ∫ x in a..(x₀ + (k₀ : ℝ)), f x :=
            intervalIntegral.integral_nonneg hk0_in.1 fun x hx => hf_nn x ⟨hx.1, hx.2.trans hk0_in.2⟩
          have heq : ((ks - 1 + 1 : ℤ) : ℝ) = (ks : ℝ) := by push_cast; ring
          rw [heq] at hL; linarith
        · rw [Finset.Icc_eq_empty_of_lt (not_le.mp hle), Finset.sum_empty]
          exact intervalIntegral.integral_nonneg hks_in.1 fun x hx =>
            hf_nn x ⟨hx.1, hx.2.trans hks_in.2⟩
      have hR_le : ∑ k ∈ Finset.Icc (ks + 2) k₁, f (x₀ + (k : ℝ)) ≤
          ∫ x in (x₀ + ((ks + 1 : ℤ) : ℝ))..b, f x := by
        have hR := hright_sum (ks + 2) k₁ (by omega) (fun k hk1 hk2 => by
          have hm1 := hlat k (Finset.mem_Icc.mpr ⟨by omega, hk2⟩)
          have hk_ge : ((ks + 1 : ℤ) : ℝ) ≤ (k : ℝ) - 1 := by
            have hcast : ((ks + 2 : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            push_cast at hcast ⊢; linarith
          exact ⟨by linarith [hks_gt], hm1.2⟩)
        split_ifs at hR with hle
        · have hk1_in := hlat k₁ (Finset.mem_Icc.mpr ⟨hne, le_rfl⟩)
          have hks1k1 : ((ks + 1 : ℤ) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast (by omega : ks + 1 ≤ k₁)
          have h1 := intervalIntegral.integral_add_adjacent_intervals
            (hf_int (x₀ + ((ks + 1 : ℤ) : ℝ)) (x₀ + (k₁ : ℝ)) hks1_in.1 (by linarith) hk1_in.2)
            (hf_int (x₀ + (k₁ : ℝ)) b hk1_in.1 hk1_in.2 le_rfl)
          have hnn : 0 ≤ ∫ x in (x₀ + (k₁ : ℝ))..b, f x :=
            intervalIntegral.integral_nonneg hk1_in.2 fun x hx =>
              hf_nn x ⟨hk1_in.1.trans hx.1, hx.2⟩
          have heq : ((ks + 2 - 1 : ℤ) : ℝ) = ((ks + 1 : ℤ) : ℝ) := by push_cast; ring
          rw [heq] at hR; linarith
        · rw [Finset.Icc_eq_empty_of_lt (not_le.mp hle), Finset.sum_empty]
          exact intervalIntegral.integral_nonneg hks1_in.2 fun x hx =>
            hf_nn x ⟨hks1_in.1.trans hx.1, hx.2⟩
      -- Combine the three disjoint subintervals `[a, x₀+ks]`, `[x₀+ks, x₀+ks+1]`, `[x₀+ks+1, b]`
      have hjoin1 := intervalIntegral.integral_add_adjacent_intervals
        (hf_int a (x₀ + (ks : ℝ)) le_rfl hks_in.1 hks_in.2)
        (hf_int (x₀ + (ks : ℝ)) (x₀ + ((ks + 1 : ℤ) : ℝ)) hks_in.1
          (by push_cast; linarith) hks1_in.2)
      have hjoin2 := intervalIntegral.integral_add_adjacent_intervals
        (hf_int a (x₀ + ((ks + 1 : ℤ) : ℝ)) le_rfl hks1_in.1 hks1_in.2)
        (hf_int (x₀ + ((ks + 1 : ℤ) : ℝ)) b hks1_in.1 hks1_in.2 le_rfl)
      linarith

/-- Lower unimodal lattice sum bound: under the same assumptions, if `x₀ + (k₀ - 1) ≤ a` and
`b ≤ x₀ + (k₁ + 1)` (i.e., `Icc k₀ k₁` contains ALL lattice points in `[a, b]`), then
`∫_a^b f(x) dx ≤ (∑_{k=k₀}^{k₁} f(x₀ + k)) + M`. -/
theorem integral_le_unimodal_sum_add_max {f : ℝ → ℝ} {a m b x₀ M : ℝ} {k₀ k₁ : ℤ}
    (ham : a ≤ m) (hmb : m ≤ b)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_nn : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hf_leM : ∀ x ∈ Set.Icc a b, f x ≤ M)
    (hf_inc : MonotoneOn f (Set.Icc a m))
    (hf_dec : AntitoneOn f (Set.Icc m b))
    (hlat : ∀ k ∈ Finset.Icc k₀ k₁, x₀ + (k : ℝ) ∈ Set.Icc a b)
    (hcov_lo : x₀ + ((k₀ - 1 : ℤ) : ℝ) ≤ a)
    (hcov_hi : b ≤ x₀ + ((k₁ + 1 : ℤ) : ℝ)) :
    ∫ x in a..b, f x ≤ (∑ k ∈ Finset.Icc k₀ k₁, f (x₀ + (k : ℝ))) + M := by
  have hab : a ≤ b := ham.trans hmb
  have hf_int : ∀ u v, a ≤ u → u ≤ v → v ≤ b → IntervalIntegrable f volume u v := by
    intro u v hau huv hvb
    exact (hf_cont.mono (Set.Icc_subset_Icc hau hvb)).intervalIntegrable_of_Icc huv
  by_cases hne : k₁ < k₀
  · -- Empty lattice in `[a, b]`: then `b - a ≤ 1`!
    rw [Finset.Icc_eq_empty_of_lt hne, Finset.sum_empty, zero_add]
    have hlen : b - a ≤ 1 := by
      have : (k₁ + 1 : ℤ) ≤ k₀ := by omega
      have hcast : ((k₁ + 1 : ℤ) : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast this
      push_cast at hcov_lo hcov_hi hcast
      linarith
    have hM_nn : 0 ≤ M := le_trans (hf_nn m ⟨ham, hmb⟩) (hf_leM m ⟨ham, hmb⟩)
    calc ∫ x in a..b, f x ≤ ∫ _x in a..b, M :=
            intervalIntegral.integral_mono_on hab (hf_int a b le_rfl hab le_rfl)
              intervalIntegrable_const hf_leM
      _ = (b - a) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right hlen hM_nn
      _ = M := one_mul M
  push Not at hne
  -- Helper: on increasing interval `[a, u]` covered by `k₀..q` (with `x₀ + q ≤ m`),
  -- `∫_a^{x₀+q} f ≤ ∑_{k=k₀}^q f(x₀ + k)`
  have hleft_int : ∀ q : ℤ, k₀ ≤ q → q ≤ k₁ → x₀ + (q : ℝ) ≤ m →
      ∫ x in a..(x₀ + (q : ℝ)), f x ≤ ∑ k ∈ Finset.Icc k₀ q, f (x₀ + (k : ℝ)) := by
    intro q hkq hqk1 hqm
    obtain ⟨N, hq_eq⟩ : ∃ N : ℕ, q = k₀ + (N : ℤ) := ⟨(q - k₀).toNat, by omega⟩
    subst hq_eq
    clear hkq
    induction N with
    | zero =>
      simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]
      simp only [Nat.cast_zero, add_zero] at hqm
      have h0 := hlat k₀ (Finset.mem_Icc.mpr ⟨le_rfl, hne⟩)
      have hlen : x₀ + (k₀ : ℝ) - a ≤ 1 := by push_cast at hcov_lo; linarith
      have hnn0 : 0 ≤ f (x₀ + (k₀ : ℝ)) := hf_nn _ h0
      calc ∫ x in a..(x₀ + (k₀ : ℝ)), f x
          ≤ ∫ _x in a..(x₀ + (k₀ : ℝ)), f (x₀ + (k₀ : ℝ)) :=
            intervalIntegral.integral_mono_on h0.1 (hf_int a _ le_rfl h0.1 h0.2)
              intervalIntegrable_const fun x hx =>
                hf_inc ⟨hx.1, hx.2.trans hqm⟩ ⟨h0.1, hqm⟩ hx.2
        _ = (x₀ + (k₀ : ℝ) - a) * f (x₀ + (k₀ : ℝ)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ 1 * f (x₀ + (k₀ : ℝ)) := mul_le_mul_of_nonneg_right hlen hnn0
        _ = f (x₀ + (k₀ : ℝ)) := one_mul _
    | succ n ih =>
      have hprev_in := hlat (k₀ + (n : ℤ)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hcur_in := hlat (k₀ + ((n + 1 : ℕ) : ℤ)) (Finset.mem_Icc.mpr ⟨by omega, hqk1⟩)
      have hih := ih (by omega) (by push_cast at hqm ⊢; linarith)
      have hsplit : Finset.Icc k₀ (k₀ + ((n + 1 : ℕ) : ℤ)) =
          insert (k₀ + ((n + 1 : ℕ) : ℤ)) (Finset.Icc k₀ (k₀ + (n : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hstep : ∫ x in (x₀ + ((k₀ + (n : ℤ) : ℤ) : ℝ))..
            (x₀ + ((k₀ + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)), f x ≤
          f (x₀ + ((k₀ + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) := by
        have hc : f (x₀ + ((k₀ + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) =
            ∫ _x in (x₀ + ((k₀ + (n : ℤ) : ℤ) : ℝ))..
              (x₀ + ((k₀ + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)),
              f (x₀ + ((k₀ + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
        rw [hc]
        refine intervalIntegral.integral_mono_on (by push_cast; linarith)
          (hf_int _ _ hprev_in.1 (by push_cast; linarith) hcur_in.2) intervalIntegrable_const
          fun x hx => hf_inc ⟨le_trans hprev_in.1 hx.1, hx.2.trans hqm⟩ ⟨hcur_in.1, hqm⟩ hx.2
      have hcomb := intervalIntegral.integral_add_adjacent_intervals
        (hf_int a _ le_rfl hprev_in.1 hprev_in.2)
        (hf_int _ _ hprev_in.1 (by push_cast; linarith) hcur_in.2)
      linarith
  -- Symmetric helper on decreasing interval `[x₀ + p, b]` covered by `p..k₁` (with `m ≤ x₀ + p`)
  have hright_int : ∀ p : ℤ, k₀ ≤ p → p ≤ k₁ → m ≤ x₀ + (p : ℝ) →
      ∫ x in (x₀ + (p : ℝ))..b, f x ≤ ∑ k ∈ Finset.Icc p k₁, f (x₀ + (k : ℝ)) := by
    intro p hk0p hpk1 hmp
    obtain ⟨N, hp_eq⟩ : ∃ N : ℕ, p = k₁ - (N : ℤ) := ⟨(k₁ - p).toNat, by omega⟩
    subst hp_eq
    clear hpk1
    induction N with
    | zero =>
      simp only [Nat.cast_zero, sub_zero, Finset.Icc_self, Finset.sum_singleton]
      simp only [Nat.cast_zero, sub_zero] at hmp
      have h1 := hlat k₁ (Finset.mem_Icc.mpr ⟨hne, le_rfl⟩)
      have hlen : b - (x₀ + (k₁ : ℝ)) ≤ 1 := by push_cast at hcov_hi; linarith
      have hnn1 : 0 ≤ f (x₀ + (k₁ : ℝ)) := hf_nn _ h1
      calc ∫ x in (x₀ + (k₁ : ℝ))..b, f x
          ≤ ∫ _x in (x₀ + (k₁ : ℝ))..b, f (x₀ + (k₁ : ℝ)) :=
            intervalIntegral.integral_mono_on h1.2 (hf_int _ b h1.1 h1.2 le_rfl)
              intervalIntegrable_const fun x hx =>
                hf_dec ⟨hmp, h1.2⟩ ⟨hmp.trans hx.1, hx.2⟩ hx.1
        _ = (b - (x₀ + (k₁ : ℝ))) * f (x₀ + (k₁ : ℝ)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ 1 * f (x₀ + (k₁ : ℝ)) := mul_le_mul_of_nonneg_right hlen hnn1
        _ = f (x₀ + (k₁ : ℝ)) := one_mul _
    | succ n ih =>
      have hcur_in := hlat (k₁ - ((n + 1 : ℕ) : ℤ)) (Finset.mem_Icc.mpr ⟨hk0p, by omega⟩)
      have hnext_in := hlat (k₁ - (n : ℤ)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hih := ih (by omega) (by push_cast at hmp ⊢; linarith)
      have hsplit : Finset.Icc (k₁ - ((n + 1 : ℕ) : ℤ)) k₁ =
          insert (k₁ - ((n + 1 : ℕ) : ℤ)) (Finset.Icc (k₁ - (n : ℤ)) k₁) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hstep : ∫ x in (x₀ + ((k₁ - ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ))..
            (x₀ + ((k₁ - (n : ℤ) : ℤ) : ℝ)), f x ≤
          f (x₀ + ((k₁ - ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) := by
        have hc : f (x₀ + ((k₁ - ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) =
            ∫ _x in (x₀ + ((k₁ - ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ))..
              (x₀ + ((k₁ - (n : ℤ) : ℤ) : ℝ)),
              f (x₀ + ((k₁ - ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
        rw [hc]
        refine intervalIntegral.integral_mono_on (by push_cast; linarith)
          (hf_int _ _ hcur_in.1 (by push_cast; linarith) hnext_in.2) intervalIntegrable_const
          fun x hx => hf_dec ⟨hmp, hcur_in.2⟩ ⟨hmp.trans hx.1, hx.2.trans hnext_in.2⟩ hx.1
      have hcomb := intervalIntegral.integral_add_adjacent_intervals
        (hf_int _ _ hcur_in.1 (by push_cast; linarith) hnext_in.2)
        (hf_int _ b hnext_in.1 hnext_in.2 le_rfl)
      linarith
  -- Bound any interval of length `≤ 1` by `M`
  have hunit_M : ∀ u v, a ≤ u → u ≤ v → v ≤ b → v - u ≤ 1 → ∫ x in u..v, f x ≤ M := by
    intro u v hau huv hvb hlen
    have hM_nn : 0 ≤ M := le_trans (hf_nn m ⟨ham, hmb⟩) (hf_leM m ⟨ham, hmb⟩)
    calc ∫ x in u..v, f x ≤ ∫ _x in u..v, M :=
            intervalIntegral.integral_mono_on huv (hf_int u v hau huv hvb)
              intervalIntegrable_const fun x hx => hf_leM x ⟨hau.trans hx.1, hx.2.trans hvb⟩
      _ = (v - u) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right hlen hM_nn
      _ = M := one_mul M
  set ks : ℤ := Int.floor (m - x₀)
  have hks_le : x₀ + (ks : ℝ) ≤ m := by linarith [Int.floor_le (m - x₀)]
  have hks_gt : m < x₀ + ((ks + 1 : ℤ) : ℝ) := by
    push_cast; linarith [Int.lt_floor_add_one (m - x₀)]
  by_cases hcase1 : k₁ ≤ ks
  · have h1 := hleft_int k₁ hne le_rfl (by
      have : (k₁ : ℝ) ≤ (ks : ℝ) := by exact_mod_cast hcase1
      linarith)
    have hk1_in := hlat k₁ (Finset.mem_Icc.mpr ⟨hne, le_rfl⟩)
    have h2 := hunit_M (x₀ + (k₁ : ℝ)) b hk1_in.1 hk1_in.2 le_rfl (by push_cast at hcov_hi; linarith)
    have hcomb := intervalIntegral.integral_add_adjacent_intervals
      (hf_int a _ le_rfl hk1_in.1 hk1_in.2) (hf_int _ b hk1_in.1 hk1_in.2 le_rfl)
    linarith
  · push Not at hcase1
    by_cases hcase2 : ks + 1 ≤ k₀
    · have h1 := hright_int k₀ le_rfl hne (by
        have : ((ks + 1 : ℤ) : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hcase2
        linarith)
      have hk0_in := hlat k₀ (Finset.mem_Icc.mpr ⟨le_rfl, hne⟩)
      have h2 := hunit_M a (x₀ + (k₀ : ℝ)) le_rfl hk0_in.1 hk0_in.2 (by push_cast at hcov_lo; linarith)
      have hcomb := intervalIntegral.integral_add_adjacent_intervals
        (hf_int a _ le_rfl hk0_in.1 hk0_in.2) (hf_int _ b hk0_in.1 hk0_in.2 le_rfl)
      linarith
    · push Not at hcase2
      have hks_in := hlat ks (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hks1_in := hlat (ks + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hL := hleft_int ks (by omega) (by omega) hks_le
      have hR := hright_int (ks + 1) (by omega) (by omega) hks_gt.le
      have hMid := hunit_M (x₀ + (ks : ℝ)) (x₀ + ((ks + 1 : ℤ) : ℝ))
        hks_in.1 (by push_cast; linarith) hks1_in.2 (by push_cast; linarith)
      have hjoin1 := intervalIntegral.integral_add_adjacent_intervals
        (hf_int a _ le_rfl hks_in.1 hks_in.2)
        (hf_int _ _ hks_in.1 (by push_cast; linarith) hks1_in.2)
      have hjoin2 := intervalIntegral.integral_add_adjacent_intervals
        (hf_int a _ le_rfl hks1_in.1 hks1_in.2)
        (hf_int _ b hks1_in.1 hks1_in.2 le_rfl)
      have hpart : ∑ k ∈ Finset.Icc k₀ k₁, f (x₀ + (k : ℝ)) =
          (∑ k ∈ Finset.Icc k₀ ks, f (x₀ + (k : ℝ))) +
          (∑ k ∈ Finset.Icc (ks + 1) k₁, f (x₀ + (k : ℝ))) := by
        have hdisj : Disjoint (Finset.Icc k₀ ks) (Finset.Icc (ks + 1) k₁) := by
          rw [Finset.disjoint_iff_ne]; intro x hx y hy
          rw [Finset.mem_Icc] at hx hy; omega
        have hu : Finset.Icc k₀ k₁ = Finset.Icc k₀ ks ∪ Finset.Icc (ks + 1) k₁ := by
          ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        rw [hu, Finset.sum_union hdisj]
      linarith

/-! ### Part 4: Exact Beta Integral, Maximum, and Unified Hemisphere Tail Theorem -/

/-- The Beta constant `I_{j, g} = B((j + 1)/2, g + 1) / 2`. -/
noncomputable def betaI (j : ℕ) (g : ℝ) : ℝ :=
  Gamma (((j : ℝ) + 1) / 2) * Gamma (g + 1) / (2 * Gamma (((j : ℝ) + 1) / 2 + (g + 1)))

/-- The normalized maximum constant `M_{j, g} = (j / (j + 2g))^(j/2) * (2g / (j + 2g))^g`. -/
noncomputable def betaM (j : ℕ) (g : ℝ) : ℝ :=
  ((j : ℝ) / ((j : ℝ) + 2 * g)) ^ ((j : ℝ) / 2) * (2 * g / ((j : ℝ) + 2 * g)) ^ g

/-- Exact integral `∫_0^R x^j (R^2 - x^2)^g dx = betaI j g * R^(j + 2g + 1)` for `j ≥ 1, g > 0, R > 0`. -/
theorem integral_pow_mul_sub_sq_rpow {j : ℕ} {g R : ℝ}
    (hj : 1 ≤ j) (hg : 0 < g) (hR : 0 < R) :
    ∫ x in (0 : ℝ)..R, x ^ j * (R ^ 2 - x ^ 2) ^ g =
      betaI j g * R ^ ((j : ℝ) + 2 * g + 1) := by
  have hj_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hs_pos : 0 < ((j : ℝ) + 1) / 2 := by linarith
  have hexp1_nn : 0 ≤ ((j : ℝ) + 1) / 2 - 1 := by linarith
  have hsubst : ∫ x in (0 : ℝ)..R,
        (2 * x) * (posPart (x ^ 2) ^ ((((j : ℝ) + 1) / 2) - 1) * posPart (R ^ 2 - x ^ 2) ^ ((g + 1) - 1)) =
      ∫ u in (0 : ℝ)..(R ^ 2),
        posPart u ^ ((((j : ℝ) + 1) / 2) - 1) * posPart (R ^ 2 - u) ^ ((g + 1) - 1) := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) R, HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      intro x _; simpa using hasDerivAt_pow 2 x
    have hcont_d : ContinuousOn (fun x : ℝ => 2 * x) (Set.uIcc 0 R) := by fun_prop
    have hcont_f : Continuous
        (fun u : ℝ => posPart u ^ ((((j : ℝ) + 1) / 2) - 1) * posPart (R ^ 2 - u) ^ ((g + 1) - 1)) := by
      unfold posPart
      refine Continuous.mul ?_ ?_
      · exact (continuous_id.max continuous_const).rpow_const fun _ => Or.inr hexp1_nn
      · exact ((continuous_const.sub continuous_id).max continuous_const).rpow_const
          fun _ => Or.inr (by linarith)
    have h := intervalIntegral.integral_comp_mul_deriv hderiv hcont_d hcont_f
    simpa [mul_comm] using h
  have hsubst2 : ∫ u in (0 : ℝ)..(R ^ 2),
        posPart u ^ ((((j : ℝ) + 1) / 2) - 1) * posPart (R ^ 2 - u) ^ ((g + 1) - 1) =
      ∫ u in (0 : ℝ)..(R ^ 2),
        u ^ ((((j : ℝ) + 1) / 2) - 1) * (R ^ 2 - u) ^ ((g + 1) - 1) := by
    rw [intervalIntegral.integral_of_le (sq_nonneg R), intervalIntegral.integral_of_le (sq_nonneg R)]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    rw [posPart_eq_self hu.1.le, posPart_eq_self (sub_nonneg.mpr hu.2)]
  have hcongr : ∫ x in (0 : ℝ)..R, x ^ j * (R ^ 2 - x ^ 2) ^ g =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..R,
        (2 * x) * (posPart (x ^ 2) ^ ((((j : ℝ) + 1) / 2) - 1) * posPart (R ^ 2 - x ^ 2) ^ ((g + 1) - 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hx_pos : 0 < x := hx.1
    rw [posPart_eq_self (sq_nonneg x), posPart_eq_self (by nlinarith [hx.1, hx.2])]
    have hx_pow : (x ^ 2) ^ ((((j : ℝ) + 1) / 2) - 1) = x ^ ((j : ℝ) - 1) := by
      rw [← rpow_natCast x 2, ← rpow_mul hx_pos.le]; congr 1; ring
    have hx_mul : x * x ^ ((j : ℝ) - 1) = x ^ j := by
      rw [← rpow_natCast x j]
      conv_lhs => lhs; rw [← rpow_one x]
      rw [← rpow_add hx_pos]; congr 1; ring
    rw [hx_pow, add_sub_cancel_right]
    calc x ^ j * (R ^ 2 - x ^ 2) ^ g
        = (x * x ^ ((j : ℝ) - 1)) * (R ^ 2 - x ^ 2) ^ g := by rw [hx_mul]
      _ = 1 / 2 * (2 * x * (x ^ ((j : ℝ) - 1) * (R ^ 2 - x ^ 2) ^ g)) := by ring
  rw [hcongr, hsubst, hsubst2, real_beta_integral_scaled hs_pos (by linarith) (sq_pos_of_pos hR)]
  have hRpow : (R ^ 2) ^ (((j : ℝ) + 1) / 2 + (g + 1) - 1) = R ^ ((j : ℝ) + 2 * g + 1) := by
    rw [← rpow_natCast R 2, ← rpow_mul hR.le]; congr 1; ring
  rw [hRpow]
  unfold betaI
  ring

/-- Global maximum and unimodality of `f(x) = x^j (R^2 - x^2)^g` on `[0, R]` for `j ≥ 1, g > 0, R > 0`:
increasing on `[0, x_*]`, decreasing on `[x_*, R]`, and bounded by `betaM j g * R^(j + 2g)`
where `x_* = R * √(j / (j + 2g))`. -/
theorem pow_mul_sub_sq_rpow_unimodal {j : ℕ} {g R : ℝ}
    (hj : 1 ≤ j) (hg : 0 < g) (hR : 0 < R) :
    let f : ℝ → ℝ := fun x => x ^ j * (R ^ 2 - x ^ 2) ^ g
    let m : ℝ := R * √((j : ℝ) / ((j : ℝ) + 2 * g))
    0 ≤ m ∧ m ≤ R ∧
    ContinuousOn f (Set.Icc 0 R) ∧
    (∀ x ∈ Set.Icc 0 R, 0 ≤ f x) ∧
    (∀ x ∈ Set.Icc 0 R, f x ≤ betaM j g * R ^ ((j : ℝ) + 2 * g)) ∧
    MonotoneOn f (Set.Icc 0 m) ∧
    AntitoneOn f (Set.Icc m R) := by
  intro f m
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hden_pos : 0 < (j : ℝ) + 2 * g := by linarith
  have hfrac_le1 : (j : ℝ) / ((j : ℝ) + 2 * g) ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  have hm0 : 0 ≤ m := by simp only [m]; positivity
  have hmR : m ≤ R := by
    simp only [m]
    have hsqrt : √((j : ℝ) / ((j : ℝ) + 2 * g)) ≤ 1 := by
      rw [← sqrt_one]; exact sqrt_le_sqrt hfrac_le1
    nlinarith
  have hf_cont : ContinuousOn f (Set.Icc 0 R) := by
    refine ContinuousOn.mul (continuous_pow j).continuousOn ?_
    exact ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ => Or.inr hg.le).continuousOn
  have hf_nn : ∀ x ∈ Set.Icc 0 R, 0 ≤ f x := fun x hx =>
    mul_nonneg (pow_nonneg hx.1 j) (rpow_nonneg (by nlinarith [hx.1, hx.2]) g)
  -- Derivative on `(0, R)` has sign of `j * R^2 - (j + 2g) * x^2`
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) R,
      HasDerivAt f
        (x ^ (j - 1) * (R ^ 2 - x ^ 2) ^ (g - 1) *
          ((j : ℝ) * R ^ 2 - ((j : ℝ) + 2 * g) * x ^ 2)) x := by
    intro x hx
    have hsub_pos : 0 < R ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h1 : HasDerivAt (fun t : ℝ => t ^ j) ((j : ℝ) * x ^ (j - 1)) x := hasDerivAt_pow j x
    have h2 : HasDerivAt (fun t : ℝ => R ^ 2 - t ^ 2) (-(2 * x)) x := by
      have := (hasDerivAt_pow 2 x).const_sub (R ^ 2)
      simpa using this
    have h3 : HasDerivAt (fun t : ℝ => (R ^ 2 - t ^ 2) ^ g)
        (g * (R ^ 2 - x ^ 2) ^ (g - 1) * (-(2 * x))) x := by
      convert h2.rpow_const (Or.inl hsub_pos.ne') using 1; ring
    have hmul := h1.mul h3
    convert hmul using 1
    have hxj : x ^ j = x ^ (j - 1) * x := by
      conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ]
    have hRg : (R ^ 2 - x ^ 2) ^ g = (R ^ 2 - x ^ 2) ^ (g - 1) * (R ^ 2 - x ^ 2) := by
      conv_lhs => rw [show g = (g - 1) + 1 by ring, rpow_add hsub_pos, rpow_one]
    rw [hxj, hRg]
    ring
  have hm_sq : m ^ 2 = R ^ 2 * ((j : ℝ) / ((j : ℝ) + 2 * g)) := by
    simp only [m, mul_pow, sq_sqrt (div_nonneg hj_pos.le hden_pos.le)]
  have hf_inc : MonotoneOn f (Set.Icc 0 m) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 m) (hf_cont.mono (Set.Icc_subset_Icc_right hmR))
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hderiv x ⟨hx.1, lt_of_lt_of_le hx.2 hmR⟩).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hderiv x ⟨hx.1, lt_of_lt_of_le hx.2 hmR⟩).deriv]
        have hsub_pos : 0 < R ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2, hmR]
        have hfactor : 0 ≤ (j : ℝ) * R ^ 2 - ((j : ℝ) + 2 * g) * x ^ 2 := by
          have hx_sq : x ^ 2 ≤ m ^ 2 := by nlinarith [hx.1, hx.2]
          have h1 : ((j : ℝ) + 2 * g) * m ^ 2 = (j : ℝ) * R ^ 2 := by
            rw [hm_sq]; field_simp
          nlinarith
        exact mul_nonneg (mul_nonneg (pow_nonneg hx.1.le _) (rpow_nonneg hsub_pos.le _)) hfactor)
  have hf_dec : AntitoneOn f (Set.Icc m R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc m R) (hf_cont.mono (Set.Icc_subset_Icc_left hm0))
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hderiv x ⟨lt_of_le_of_lt hm0 hx.1, hx.2⟩).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hderiv x ⟨lt_of_le_of_lt hm0 hx.1, hx.2⟩).deriv]
        have hsub_pos : 0 < R ^ 2 - x ^ 2 := by nlinarith [hm0, hx.1, hx.2]
        have hfactor : (j : ℝ) * R ^ 2 - ((j : ℝ) + 2 * g) * x ^ 2 ≤ 0 := by
          have hx_sq : m ^ 2 ≤ x ^ 2 := by nlinarith [hm0, hx.1]
          have h1 : ((j : ℝ) + 2 * g) * m ^ 2 = (j : ℝ) * R ^ 2 := by
            rw [hm_sq]; field_simp
          nlinarith
        have hpref : 0 ≤ x ^ (j - 1) * (R ^ 2 - x ^ 2) ^ (g - 1) :=
          mul_nonneg (pow_nonneg (le_trans hm0 hx.1.le) _) (rpow_nonneg hsub_pos.le _)
        nlinarith)
  have hfm_eq : f m = betaM j g * R ^ ((j : ℝ) + 2 * g) := by
    simp only [f, betaM]
    have hm_pow : m ^ j = R ^ (j : ℝ) * ((j : ℝ) / ((j : ℝ) + 2 * g)) ^ ((j : ℝ) / 2) := by
      simp only [m, mul_pow, ← rpow_natCast]
      congr 1
      rw [sqrt_eq_rpow, ← rpow_mul (by positivity)]
      congr 1; ring
    have hsub_eq : R ^ 2 - m ^ 2 = R ^ 2 * (2 * g / ((j : ℝ) + 2 * g)) := by
      rw [hm_sq]; field_simp; ring
    have hRg_pow : (R ^ 2 - m ^ 2) ^ g = R ^ (2 * g) * (2 * g / ((j : ℝ) + 2 * g)) ^ g := by
      rw [hsub_eq, mul_rpow (sq_nonneg R) (by positivity), ← rpow_natCast R 2, ← rpow_mul hR.le]
      simp only [Nat.cast_ofNat]
    rw [hm_pow, hRg_pow, rpow_add hR]
    ring
  have hf_leM : ∀ x ∈ Set.Icc 0 R, f x ≤ betaM j g * R ^ ((j : ℝ) + 2 * g) := by
    intro x hx
    rw [← hfm_eq]
    by_cases hxm : x ≤ m
    · exact hf_inc ⟨hx.1, hxm⟩ ⟨hm0, le_rfl⟩ hxm
    · push Not at hxm
      exact hf_dec ⟨le_rfl, hmR⟩ ⟨hxm.le, hx.2⟩ hxm.le
  exact ⟨hm0, hmR, hf_cont, hf_nn, hf_leM, hf_inc, hf_dec⟩

/-- Exact multiplicity upper bound on `S^d_+` (`d ≥ 3`):
with `b = (d - 1) / 2` and `k = l + b`, we have `(d - 1)! * hemiMult d l ≤ (k - b) * k^(d - 2)`. -/
theorem hemiMult_mul_fac_le {d l : ℕ} (hd : 3 ≤ d) (hl : 1 ≤ l) :
    let b : ℝ := ((d : ℝ) - 1) / 2
    let k : ℝ := (l : ℝ) + b
    ((Nat.factorial (d - 1) * hemiMult d l : ℕ) : ℝ) ≤ (k - b) * k ^ (d - 2) := by
  intro b k
  have h1 := choose_mul_factorial_eq_prod (d - 1) l
  have hsub1 : l + (d - 1) - 1 = l + d - 2 := by omega
  rw [hsub1] at h1
  unfold hemiMult
  rw [mul_comm (Nat.factorial (d - 1)), h1]
  have hd_sub : d - 1 = (d - 2) + 1 := by omega
  have hsplit : ∏ i ∈ Finset.range (d - 1), (l + i) =
      l * ∏ i ∈ Finset.range (d - 2), (l + 1 + i) := by
    rw [hd_sub, Finset.prod_range_succ', add_zero, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => by omega
  rw [hsplit]
  push_cast
  have hkb : k - b = (l : ℝ) := by simp only [k, b]; ring
  rw [hkb]
  have hk_nn : 0 ≤ k := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    simp only [k, b]; linarith
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg l)
  set P : ℝ := ∏ i ∈ Finset.range (d - 2), ((l : ℝ) + 1 + (i : ℝ))
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ => by positivity
  have hrev : P = ∏ i ∈ Finset.range (d - 2), ((l : ℝ) + 1 + ((d - 3 - i : ℕ) : ℝ)) := by
    simp only [P]
    rw [← Finset.prod_range_reflect (fun i => (l : ℝ) + 1 + (i : ℝ)) (d - 2)]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i < d - 2 := Finset.mem_range.mp hi
    congr 2
  have hsq : P ^ 2 ≤ (k ^ (d - 2)) ^ 2 := by
    rw [sq]
    conv_lhs => rhs; rw [hrev]
    rw [← Finset.prod_mul_distrib, ← pow_mul, mul_comm (d - 2) 2, pow_mul]
    have hprod_le : ∏ i ∈ Finset.range (d - 2),
        (((l : ℝ) + 1 + (i : ℝ)) * ((l : ℝ) + 1 + ((d - 3 - i : ℕ) : ℝ))) ≤
        ∏ _i ∈ Finset.range (d - 2), k ^ 2 := by
      apply prod_le_prod_nonneg
      · intro i _; positivity
      · intro i hi
        have hi' : i < d - 2 := Finset.mem_range.mp hi
        have hcast : ((d - 3 - i : ℕ) : ℝ) = (d : ℝ) - 3 - (i : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
        rw [hcast]
        have hsum : ((l : ℝ) + 1 + (i : ℝ)) + ((l : ℝ) + 1 + ((d : ℝ) - 3 - (i : ℝ))) = 2 * k := by
          simp only [k, b]; ring
        nlinarith [sq_nonneg (((l : ℝ) + 1 + (i : ℝ)) - ((l : ℝ) + 1 + ((d : ℝ) - 3 - (i : ℝ))))]
    simpa [Finset.prod_const] using hprod_le
  have hk_pow_nn : 0 ≤ k ^ (d - 2) := pow_nonneg hk_nn _
  nlinarith [sq_nonneg (P - k ^ (d - 2))]

/-- Exact identity relating `betaI (d - 1) g / (d - 1)!` to the hemisphere Riesz constant:
`betaI (d - 1) g / (d - 1)! = (Gamma (1 + d/2) / d!) * (Gamma (g + 1) / Gamma (g + 1 + d/2))`. -/
theorem betaI_div_fac_eq_hemiRiesz_coeff {d : ℕ} (hd : 1 ≤ d) {g : ℝ} (hg : 0 < g) :
    betaI (d - 1) g / (Nat.factorial (d - 1) : ℝ) =
      (Gamma (1 + (d : ℝ) / 2) / (Nat.factorial d : ℝ)) *
        (Gamma (g + 1) / Gamma (g + 1 + (d : ℝ) / 2)) := by
  unfold betaI
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsub : (((d - 1 : ℕ) : ℝ) + 1) / 2 = (d : ℝ) / 2 := by
    rw [Nat.cast_sub hd, Nat.cast_one]; ring
  rw [hsub]
  have hGd : Gamma (1 + (d : ℝ) / 2) = ((d : ℝ) / 2) * Gamma ((d : ℝ) / 2) := by
    rw [show 1 + (d : ℝ) / 2 = (d : ℝ) / 2 + 1 by ring, Gamma_add_one (by positivity)]
  have hfac : (Nat.factorial d : ℝ) = (d : ℝ) * (Nat.factorial (d - 1) : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, Nat.factorial_succ]
    rw [Nat.cast_mul, Nat.sub_add_cancel hd]
  have hcomm : (d : ℝ) / 2 + (g + 1) = g + 1 + (d : ℝ) / 2 := by ring
  rw [hGd, hfac, hcomm]
  have hf1 : (Nat.factorial (d - 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (d - 1)).ne'
  have hGg : Gamma (g + 1 + (d : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  field_simp

/-- Elementary omitted-lattice-points bound for `b ≥ 1`, `v ≥ 1`:
`∑_{k = -⌊b⌋}^0 (b + k)^v ≤ b^(v + 1)`. -/
private lemma hemi_tail_omit_sum_le {b : ℝ} {v : ℕ} (hb : 1 ≤ b) (hv : 1 ≤ v) :
    ∑ k ∈ Finset.Icc (-Int.floor b) (0 : ℤ), (b + (k : ℝ)) ^ v ≤ b ^ (v + 1) := by
  set k_min : ℤ := -Int.floor b
  have hk_min_le0 : k_min ≤ 0 := by
    have : 0 ≤ Int.floor b := Int.floor_nonneg.mpr (by linarith)
    simp only [k_min]; omega
  have hsplit : Finset.Icc k_min 0 = insert k_min (Finset.Icc (k_min + 1) 0) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hrest : ∑ k ∈ Finset.Icc (k_min + 1) 0, (b + (k : ℝ)) ^ v ≤
      (Int.floor b : ℝ) * b ^ v := by
    have hle_each : ∑ k ∈ Finset.Icc (k_min + 1) 0, (b + (k : ℝ)) ^ v ≤
        ∑ _k ∈ Finset.Icc (k_min + 1) 0, b ^ v := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast hk.2
      have hknn : 0 ≤ b + (k : ℝ) := by
        have hfl : (Int.floor b : ℝ) ≤ b := Int.floor_le b
        have hk_ge : -(Int.floor b : ℝ) ≤ (k : ℝ) := by
          have : k_min ≤ k := by omega
          have hcast : (k_min : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
          simp only [k_min, Int.cast_neg] at hcast
          linarith
        linarith
      exact pow_le_pow_left₀ hknn (by linarith) v
    rw [Finset.sum_const, nsmul_eq_mul] at hle_each
    have hc : ((Finset.Icc (k_min + 1) 0).card : ℝ) = (Int.floor b : ℝ) := by
      rw [Int.card_Icc]; simp only [k_min]
      have hfn : 0 ≤ Int.floor b := Int.floor_nonneg.mpr (by linarith)
      have hto : (0 + 1 - (-Int.floor b + 1)).toNat = (Int.floor b).toNat := by omega
      rw [hto]
      exact_mod_cast Int.toNat_of_nonneg hfn
    rwa [hc] at hle_each
  have hfirst : (b + (k_min : ℝ)) ^ v ≤ (b - (Int.floor b : ℝ)) * b ^ v := by
    have hrew : b + (k_min : ℝ) = b - (Int.floor b : ℝ) := by simp only [k_min]; push_cast; ring
    rw [hrew]
    have hf0 : 0 ≤ b - (Int.floor b : ℝ) := by linarith [Int.floor_le b]
    have hf1 : b - (Int.floor b : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one b]
    have hpow_le : (b - (Int.floor b : ℝ)) ^ v ≤ b - (Int.floor b : ℝ) := by
      calc (b - (Int.floor b : ℝ)) ^ v
          = (b - (Int.floor b : ℝ)) * (b - (Int.floor b : ℝ)) ^ (v - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hv, pow_succ']
        _ ≤ (b - (Int.floor b : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ hf0 hf1) hf0
        _ = b - (Int.floor b : ℝ) := mul_one _
    have hbv_ge1 : 1 ≤ b ^ v := one_le_pow₀ hb
    calc (b - (Int.floor b : ℝ)) ^ v ≤ b - (Int.floor b : ℝ) := hpow_le
      _ = (b - (Int.floor b : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (b - (Int.floor b : ℝ)) * b ^ v := mul_le_mul_of_nonneg_left hbv_ge1 hf0
  rw [pow_succ']
  linarith

private lemma one_sub_mul_le_rpow {P t : ℝ} (hP : 1 ≤ P) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - P * t ≤ (1 - t) ^ P := by
  by_cases ht_eq : t = 1
  · subst ht_eq; rw [sub_self, zero_rpow (by linarith)]; linarith
  have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht_eq
  let f : ℝ → ℝ := fun x => (1 - x) ^ P - (1 - P * x)
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt f (P * (1 - (1 - x) ^ (P - 1))) x := by
    intro x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      have h1' : HasDerivAt (fun y : ℝ => 1 - y) (0 - 1) x :=
        (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      simpa using h1'
    have h2 := h1.rpow_const (p := P) (Or.inl h1x.ne')
    have h3 : HasDerivAt (fun y : ℝ => 1 - P * y) (0 - P * 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul P)
    convert h2.sub h3 using 1; ring
  have hmono : MonotoneOn f (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxm := interior_subset hx
      rw [(hderiv x hxm).deriv]
      have h1x_nn : 0 ≤ 1 - x := by linarith [hxm.2]
      have h1x_le : 1 - x ≤ 1 := by linarith [hxm.1]
      have hpow_le : (1 - x) ^ (P - 1) ≤ 1 := by
        calc (1 - x) ^ (P - 1) ≤ 1 ^ (P - 1) := rpow_le_rpow h1x_nn h1x_le (by linarith)
          _ = 1 := one_rpow _
      exact mul_nonneg (by linarith) (by linarith)
  have h0t := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  simp only [f, sub_zero, mul_zero, one_rpow, sub_self] at h0t
  linarith

/-- **Unified Analytic Hemisphere Tail Theorem**:
For `d ≥ 3`, `g > 0`, `a ≥ 0`, `s ≥ 0`, `R₀ > 0`, put `b = (d - 1)/2`, `c = b^2 + a - s ≥ 0`,
`P = g + d/2`. Given upper bounds `Mu ≥ betaM (d - 1) g` and `Mv ≥ betaM (d - 2) g` satisfying
`R₀ * (b * betaI (d - 2) g - Mu) ≥ b * (Mv + b^(d - 1) / R₀^(d - 2)) + P * c * betaI (d - 1) g`,
for EVERY `L ≥ 0` with `R := √(L + b^2 + a) ≥ R₀` and `c ≤ R^2`:
`∑_{l ≥ 1, λ_l ≤ L} m_l (L + a - λ_l)^g ≤ rieszCl d |S^d_+| 1 g (L + s)`. -/
theorem hemi_tail_bound {d : ℕ} {g a s R₀ Mu Mv L : ℝ}
    (hd : 3 ≤ d) (hg : 0 < g) (ha : 0 ≤ a) (hs : 0 ≤ s) (hR₀ : 0 < R₀) (hL : 0 ≤ L)
    (hc_nn : 0 ≤ (((d : ℝ) - 1) / 2) ^ 2 + a - s)
    (hMu : betaM (d - 1) g ≤ Mu) (hMv : betaM (d - 2) g ≤ Mv)
    (hGap_nn : 0 ≤ (((d : ℝ) - 1) / 2) * betaI (d - 2) g - Mu)
    (hTail : R₀ * ((((d : ℝ) - 1) / 2) * betaI (d - 2) g - Mu) ≥
      (((d : ℝ) - 1) / 2) * (Mv + (((d : ℝ) - 1) / 2) ^ (d - 1) / R₀ ^ (d - 2)) +
        (g + (d : ℝ) / 2) * ((((d : ℝ) - 1) / 2) ^ 2 + a - s) * betaI (d - 1) g)
    (hR_ge : R₀ ≤ √(L + (((d : ℝ) - 1) / 2) ^ 2 + a)) :
    ∑ l ∈ Finset.Icc 1 (Nat.sqrt ⌊L⌋₊),
      (if (hemiEig d l : ℝ) ≤ L then (hemiMult d l : ℝ) * (L + a - (hemiEig d l : ℝ)) ^ g else 0) ≤
      rieszCl (d : ℝ) (hemisphereVol d) 1 g (L + s) := by
  have hd1 : 1 ≤ d := by omega
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set b : ℝ := ((d : ℝ) - 1) / 2
  have hb_pos : 0 < b := by simp only [b]; linarith
  set c : ℝ := b ^ 2 + a - s
  set P : ℝ := g + (d : ℝ) / 2
  have hP_ge1 : 1 ≤ P := by simp only [P]; linarith
  set R : ℝ := √(L + b ^ 2 + a)
  have hR_pos : 0 < R := lt_of_lt_of_le hR₀ hR_ge
  have hR_sq : R ^ 2 = L + b ^ 2 + a := sq_sqrt (by positivity)
  have hLs_eq : L + s = R ^ 2 - c := by simp only [c]; linarith
  have hLs_nn : 0 ≤ L + s := by linarith
  -- Clear `(d - 1)!` on both sides
  have hfac_pos : (0 : ℝ) < (Nat.factorial (d - 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (d - 1)
  rw [rieszCl_hemisphere_eq, ← betaI_div_fac_eq_hemiRiesz_coeff hd1 hg, div_mul_eq_mul_div,
    le_div_iff₀ hfac_pos, mul_comm _ (Nat.factorial (d - 1) : ℝ)]
  -- Step 1: Bound each term `l` using `hemiMult_mul_fac_le` and `k = l + b`
  set u : ℕ := d - 1
  set v : ℕ := d - 2
  have hu1 : 1 ≤ u := by omega
  have hv1 : 1 ≤ v := by omega
  have hfac_sum : (Nat.factorial (d - 1) : ℝ) *
      ∑ l ∈ Finset.Icc 1 (Nat.sqrt ⌊L⌋₊),
        (if (hemiEig d l : ℝ) ≤ L then (hemiMult d l : ℝ) * (L + a - (hemiEig d l : ℝ)) ^ g else 0) ≤
      ∑ l ∈ Finset.Icc 1 (Nat.sqrt ⌊L⌋₊),
        (if (hemiEig d l : ℝ) ≤ L then
          (((l : ℝ) + b) ^ u - b * ((l : ℝ) + b) ^ v) * (R ^ 2 - ((l : ℝ) + b) ^ 2) ^ g
         else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    split_ifs with hle
    · have hm_le := hemiMult_mul_fac_le hd hl1
      simp only [Nat.cast_mul] at hm_le
      have heig_eq : (hemiEig d l : ℝ) = ((l : ℝ) + b) ^ 2 - b ^ 2 := by
        unfold hemiEig; simp only [b]
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
      have harg_eq : L + a - (hemiEig d l : ℝ) = R ^ 2 - ((l : ℝ) + b) ^ 2 := by
        rw [heig_eq, hR_sq]; ring
      have harg_nn : 0 ≤ R ^ 2 - ((l : ℝ) + b) ^ 2 := by linarith
      have hpow_rew : (((l : ℝ) + b) - b) * ((l : ℝ) + b) ^ v =
          ((l : ℝ) + b) ^ u - b * ((l : ℝ) + b) ^ v := by
        have huv : u = v + 1 := by omega
        rw [huv, pow_succ']; ring
      rw [harg_eq, ← mul_assoc, ← hpow_rew]
      exact mul_le_mul_of_nonneg_right hm_le (rpow_nonneg harg_nn g)
    · rw [mul_zero]
  -- Translate to integer index `k : ℤ` on the lattice `x₀ + k` where `x₀ = b - ⌊b⌋`!
  -- Wait: even simpler! Use `x₀ = b` directly, so `x₀ + (l : ℤ) = (l : ℝ) + b`!
  -- What are ALL lattice points `b + k` in `[0, R]`?
  -- Since `b + k ≥ 0 ↔ k ≥ -⌊b⌋` (call `k_min = -⌊b⌋`), and `b + k ≤ R ↔ k ≤ ⌊R - b⌋` (call `k_max = ⌊R - b⌋`)!
  set k_min : ℤ := -Int.floor b
  set k_max : ℤ := Int.floor (R - b)
  have hk_min_le0 : k_min ≤ 0 := by
    have : 0 ≤ Int.floor b := Int.floor_nonneg.mpr hb_pos.le
    simp only [k_min]; omega
  have hk_min_lo : b + ((k_min - 1 : ℤ) : ℝ) ≤ 0 := by
    simp only [k_min]; push_cast
    linarith [Int.lt_floor_add_one b]
  have hk_min_nn : 0 ≤ b + (k_min : ℝ) := by
    simp only [k_min]; push_cast
    linarith [Int.floor_le b]
  have hk_max_leR : b + (k_max : ℝ) ≤ R := by
    simp only [k_max]; linarith [Int.floor_le (R - b)]
  have hk_max_hi : R ≤ b + ((k_max + 1 : ℤ) : ℝ) := by
    simp only [k_max]; push_cast
    linarith [Int.lt_floor_add_one (R - b)]
  -- Every `l ∈ Icc 1 (sqrt ⌊L⌋₊)` with `hemiEig d l ≤ L` satisfies `1 ≤ (l : ℤ) ≤ k_max`!
  have hl_in_lat : ∀ l : ℕ, 1 ≤ l → (hemiEig d l : ℝ) ≤ L → (l : ℤ) ≤ k_max := by
    intro l hl1 hle
    have heig_eq : (hemiEig d l : ℝ) = ((l : ℝ) + b) ^ 2 - b ^ 2 := by
      unfold hemiEig; simp only [b]
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
    have hsq_le : ((l : ℝ) + b) ^ 2 ≤ R ^ 2 := by linarith
    have hlb_le : (l : ℝ) + b ≤ R := by
      have : 0 ≤ (l : ℝ) + b := by positivity
      nlinarith
    exact Int.le_floor.mpr (by push_cast; linarith)
  -- Define the two unimodal functions on `[0, R]`
  let fu : ℝ → ℝ := fun x => x ^ u * (R ^ 2 - x ^ 2) ^ g
  let fv : ℝ → ℝ := fun x => x ^ v * (R ^ 2 - x ^ 2) ^ g
  have hfu := pow_mul_sub_sq_rpow_unimodal hu1 hg hR_pos
  have hfv := pow_mul_sub_sq_rpow_unimodal hv1 hg hR_pos
  -- Upper bound on positive sum: `∑_{l ≥ 1, λ_l ≤ L} fu(b + l) ≤ ∑_{k=k_min}^{k_max} fu(b + k) ≤ ∫_0^R fu + Mu * R^(u + 2g)`
  -- Lower bound on subtracted sum: `∑_{l ≥ 1, λ_l ≤ L} fv(b + l)`:
  -- Wait! Notice `hemiEig d l ≤ L` vs `b + l ≤ R`!
  -- Could there be a lattice point `l ≥ 1` with `L < λ_l ≤ L + a` (i.e. `b + l ≤ R` while `λ_l > L`)?!
  -- WAIT A SECOND!! CHECK THAT!!
  -- For any `l ≥ 1`, `fu(b + l) - b * fv(b + l) = l * (b + l)^v * (R^2 - (b + l)^2)^g ≥ 0`!!
  -- Because `l ≥ 1 > 0` and `(R^2 - (b + l)^2) ≥ 0` whenever `b + l ≤ R`!!
  -- SO EXTENDING THE SUM FROM `{l ≥ 1 : λ_l ≤ L}` TO ALL `{l ≥ 1 : b + l ≤ R}` ONLY **INCREASES** THE SUM!!
  -- WHAT A CLEAN CATCH!!
  have hextend_sum :
      ∑ l ∈ Finset.Icc 1 (Nat.sqrt ⌊L⌋₊),
        (if (hemiEig d l : ℝ) ≤ L then
          (((l : ℝ) + b) ^ u - b * ((l : ℝ) + b) ^ v) * (R ^ 2 - ((l : ℝ) + b) ^ 2) ^ g
         else 0) ≤
      ∑ k ∈ Finset.Icc (1 : ℤ) k_max, (fu (b + (k : ℝ)) - b * fv (b + (k : ℝ))) := by
    have hnn_term : ∀ k ∈ Finset.Icc (1 : ℤ) k_max, 0 ≤ fu (b + (k : ℝ)) - b * fv (b + (k : ℝ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hbk_leR : b + (k : ℝ) ≤ R := by
        have : (k : ℝ) ≤ (k_max : ℝ) := by exact_mod_cast hk.2
        linarith
      have hbk_nn : 0 ≤ b + (k : ℝ) := by linarith
      have harg_nn : 0 ≤ R ^ 2 - (b + (k : ℝ)) ^ 2 := by nlinarith
      have hrew : fu (b + (k : ℝ)) - b * fv (b + (k : ℝ)) =
          (k : ℝ) * (b + (k : ℝ)) ^ v * (R ^ 2 - (b + (k : ℝ)) ^ 2) ^ g := by
        simp only [fu, fv]
        have huv : u = v + 1 := by omega
        rw [huv, pow_succ']; ring
      rw [hrew]
      exact mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hbk_nn v)) (rpow_nonneg harg_nn g)
    -- Map `Nat` sum into `Int` sum over `Icc 1 k_max`
    have hmap : ∑ l ∈ Finset.Icc 1 (Nat.sqrt ⌊L⌋₊),
        (if (hemiEig d l : ℝ) ≤ L then
          (((l : ℝ) + b) ^ u - b * ((l : ℝ) + b) ^ v) * (R ^ 2 - ((l : ℝ) + b) ^ 2) ^ g
         else 0) =
      ∑ l ∈ (Finset.Icc 1 (Nat.sqrt ⌊L⌋₊)).filter (fun l => (hemiEig d l : ℝ) ≤ L),
        (fu (b + ((l : ℤ) : ℝ)) - b * fv (b + ((l : ℤ) : ℝ))) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs
      · simp only [fu, fv, Int.cast_natCast]; rw [add_comm b (l : ℝ)]; ring
      · rfl
    rw [hmap]
    let S_img := ((Finset.Icc 1 (Nat.sqrt ⌊L⌋₊)).filter (fun l => (hemiEig d l : ℝ) ≤ L)).image
      (fun l : ℕ => (l : ℤ))
    have hinj : Set.InjOn (fun l : ℕ => (l : ℤ))
        ↑((Finset.Icc 1 (Nat.sqrt ⌊L⌋₊)).filter (fun l => (hemiEig d l : ℝ) ≤ L)) :=
      fun _ _ _ _ h => Int.ofNat.inj h
    have hsum_img : ∑ l ∈ (Finset.Icc 1 (Nat.sqrt ⌊L⌋₊)).filter (fun l => (hemiEig d l : ℝ) ≤ L),
          (fu (b + ((l : ℤ) : ℝ)) - b * fv (b + ((l : ℤ) : ℝ))) =
        ∑ k ∈ S_img, (fu (b + (k : ℝ)) - b * fv (b + (k : ℝ))) :=
      (Finset.sum_image (f := fun k : ℤ => fu (b + (k : ℝ)) - b * fv (b + (k : ℝ)))
        (fun x hx y hy h => hinj hx hy h)).symm
    rw [hsum_img]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k hk _ => hnn_term k hk)
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨l, hl, rfl⟩ := hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hl
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl.1.1, hl_in_lat l hl.1.1 hl.2⟩
  -- Split `∑_{k=1}^{k_max} (fu - b * fv) = (∑_{k=1}^{k_max} fu) - b * (∑_{k=1}^{k_max} fv)`
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hextend_sum
  -- Apply upper unimodal bound to `∑_{k=1}^{k_max} fu`
  have hlat_1 : ∀ k ∈ Finset.Icc (1 : ℤ) k_max, b + (k : ℝ) ∈ Set.Icc 0 R := by
    intro k hk; rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hkm : (k : ℝ) ≤ (k_max : ℝ) := by exact_mod_cast hk.2
    exact ⟨by linarith, by linarith⟩
  have hsum_u_le : ∑ k ∈ Finset.Icc (1 : ℤ) k_max, fu (b + (k : ℝ)) ≤
      betaI u g * R ^ ((u : ℝ) + 2 * g + 1) + Mu * R ^ ((u : ℝ) + 2 * g) := by
    have h1 := unimodal_sum_le_integral_add_max (M := Mu * R ^ ((u : ℝ) + 2 * g))
      hfu.1 hfu.2.1 hfu.2.2.1 hfu.2.2.2.1
      (fun x hx => (hfu.2.2.2.2.1 x hx).trans (mul_le_mul_of_nonneg_right hMu (rpow_nonneg hR_pos.le _)))
      hfu.2.2.2.2.2.1 hfu.2.2.2.2.2.2 hlat_1
    rwa [integral_pow_mul_sub_sq_rpow hu1 hg hR_pos] at h1
  -- Apply lower unimodal bound to `∑_{k=k_min}^{k_max} fv`, then bound omitted points `k_min .. 0`!
  have hlat_all : ∀ k ∈ Finset.Icc k_min k_max, b + (k : ℝ) ∈ Set.Icc 0 R := by
    intro k hk; rw [Finset.mem_Icc] at hk
    have h1 : (k_min : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have h2 : (k : ℝ) ≤ (k_max : ℝ) := by exact_mod_cast hk.2
    exact ⟨by linarith, by linarith⟩
  have hsum_v_all : betaI v g * R ^ ((v : ℝ) + 2 * g + 1) ≤
      (∑ k ∈ Finset.Icc k_min k_max, fv (b + (k : ℝ))) + Mv * R ^ ((v : ℝ) + 2 * g) := by
    have h1 := integral_le_unimodal_sum_add_max (M := Mv * R ^ ((v : ℝ) + 2 * g))
      hfv.1 hfv.2.1 hfv.2.2.1 hfv.2.2.2.1
      (fun x hx => (hfv.2.2.2.2.1 x hx).trans (mul_le_mul_of_nonneg_right hMv (rpow_nonneg hR_pos.le _)))
      hfv.2.2.2.2.2.1 hfv.2.2.2.2.2.2 hlat_all hk_min_lo hk_max_hi
    rwa [integral_pow_mul_sub_sq_rpow hv1 hg hR_pos] at h1
  -- Bound the omitted points `k ∈ Icc k_min 0` and subtract from `hsum_v_all`
  have homit_le : ∑ k ∈ Finset.Icc k_min 0, (if b + (k : ℝ) ≤ R then fv (b + (k : ℝ)) else 0) ≤
      b ^ (d - 1) * R ^ (2 * g) := by
    have h1 : ∑ k ∈ Finset.Icc k_min 0, (if b + (k : ℝ) ≤ R then fv (b + (k : ℝ)) else 0) ≤
        (∑ k ∈ Finset.Icc k_min 0, (b + (k : ℝ)) ^ v) * R ^ (2 * g) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      have hk_nn : 0 ≤ b + (k : ℝ) := by
        have hk' : (k_min : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        linarith [hk_min_nn, hk']
      split_ifs with hleR
      · simp only [fv]
        have hsub_le : R ^ 2 - (b + (k : ℝ)) ^ 2 ≤ R ^ 2 :=
          sub_le_self _ (sq_nonneg _)
        have hsub_nn : 0 ≤ R ^ 2 - (b + (k : ℝ)) ^ 2 :=
          sub_nonneg.mpr (sq_le_sq' (by linarith [hR_pos, hk_nn]) hleR)
        have hpow : (R ^ 2 - (b + (k : ℝ)) ^ 2) ^ g ≤ R ^ (2 * g) := by
          calc (R ^ 2 - (b + (k : ℝ)) ^ 2) ^ g ≤ (R ^ 2) ^ g := rpow_le_rpow hsub_nn hsub_le hg.le
            _ = R ^ (2 * g) := by rw [← rpow_natCast R 2, ← rpow_mul hR_pos.le]; simp only [Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left hpow (pow_nonneg hk_nn v)
      · exact mul_nonneg (pow_nonneg hk_nn v) (rpow_nonneg hR_pos.le _)
    have hb1 : 1 ≤ b := by simp only [b]; linarith [hd_real]
    have hsum_b : ∑ k ∈ Finset.Icc k_min 0, (b + (k : ℝ)) ^ v ≤ b ^ (d - 1) := by
      have huv : d - 1 = v + 1 := by omega
      rw [huv]
      exact hemi_tail_omit_sum_le hb1 hv1
    exact h1.trans (mul_le_mul_of_nonneg_right hsum_b (rpow_nonneg hR_pos.le _))
  -- Combine `hsum_v_all` and `homit_le` to lower-bound `∑_{k=1}^{k_max} fv(b + k)`
  have hsum_v_ge : betaI v g * R ^ ((v : ℝ) + 2 * g + 1) -
        Mv * R ^ ((v : ℝ) + 2 * g) - b ^ (d - 1) * R ^ (2 * g) ≤
      ∑ k ∈ Finset.Icc (1 : ℤ) k_max, fv (b + (k : ℝ)) := by
    have hsplit : ∑ k ∈ Finset.Icc k_min k_max, fv (b + (k : ℝ)) ≤
        (∑ k ∈ Finset.Icc k_min 0, (if b + (k : ℝ) ≤ R then fv (b + (k : ℝ)) else 0)) +
        (∑ k ∈ Finset.Icc (1 : ℤ) k_max, fv (b + (k : ℝ))) := by
      have h1 : ∑ k ∈ Finset.Icc k_min k_max, fv (b + (k : ℝ)) =
          (∑ k ∈ (Finset.Icc k_min k_max).filter (fun k => k ≤ 0), fv (b + (k : ℝ))) +
          (∑ k ∈ (Finset.Icc k_min k_max).filter (fun k => ¬ k ≤ 0), fv (b + (k : ℝ))) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [h1]
      have hleft_le : ∑ k ∈ (Finset.Icc k_min k_max).filter (fun k => k ≤ 0), fv (b + (k : ℝ)) ≤
          ∑ k ∈ Finset.Icc k_min 0, (if b + (k : ℝ) ≤ R then fv (b + (k : ℝ)) else 0) := by
        have hrew : ∑ k ∈ (Finset.Icc k_min k_max).filter (fun k => k ≤ 0), fv (b + (k : ℝ)) =
            ∑ k ∈ (Finset.Icc k_min k_max).filter (fun k => k ≤ 0),
              (if b + (k : ℝ) ≤ R then fv (b + (k : ℝ)) else 0) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_filter] at hk
          simp only [(hlat_all k hk.1).2, ↓reduceIte]
        rw [hrew]
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => by
            rw [Finset.mem_filter, Finset.mem_Icc] at hk
            exact Finset.mem_Icc.mpr ⟨hk.1.1, hk.2⟩)
          (fun k hk _ => by
            split_ifs with hleR
            · exact hfv.2.2.2.1 _ ⟨by
                have hk' : (k_min : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
                linarith [hk_min_nn, hk'], hleR⟩
            · exact le_rfl)
      have hright_eq : (Finset.Icc k_min k_max).filter (fun k => ¬ k ≤ 0) =
          Finset.Icc (1 : ℤ) k_max := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hright_eq]
      exact add_le_add_left hleft_le _
    linarith [hsum_v_all, homit_le, hsplit]
  -- Step 3: Bernoulli lower bound on `(L + s)^P = (R^2 - c)^P ≥ R^(2P) - P * c * R^(2P - 2)`
  have hbernoulli : R ^ (2 * P) - P * c * R ^ (2 * P - 2) ≤ (L + s) ^ P := by
    rw [hLs_eq]
    have hc_le_R2 : c ≤ R ^ 2 := by linarith
    have hdiv : c / R ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hR_pos)).mpr hc_le_R2
    have h1 : 1 - P * (c / R ^ 2) ≤ (1 - c / R ^ 2) ^ P :=
      one_sub_mul_le_rpow hP_ge1 (div_nonneg hc_nn (sq_nonneg R)) hdiv
    have hR2P : (R ^ 2) ^ P = R ^ (2 * P) := by
      rw [← rpow_natCast R 2, ← rpow_mul hR_pos.le]; simp only [Nat.cast_ofNat]
    have hR2P_sub : R ^ (2 * P) / R ^ 2 = R ^ (2 * P - 2) := by
      rw [div_eq_mul_inv, ← rpow_natCast R 2, ← rpow_neg hR_pos.le, ← rpow_add hR_pos]
      simp only [Nat.cast_ofNat, sub_eq_add_neg]
    have hfact : R ^ 2 - c = R ^ 2 * (1 - c / R ^ 2) := by field_simp
    rw [hfact, mul_rpow (sq_nonneg R) (by linarith), hR2P]
    have hmul := mul_le_mul_of_nonneg_left h1 (rpow_nonneg hR_pos.le (2 * P))
    have hrew : R ^ (2 * P) * (1 - P * (c / R ^ 2)) = R ^ (2 * P) - P * c * R ^ (2 * P - 2) := by
      rw [← hR2P_sub]; ring
    exact (by linarith : R ^ (2 * P) - P * c * R ^ (2 * P - 2) ≤ R ^ (2 * P) * (1 - c / R ^ 2) ^ P)
  -- Step 4: Combine all terms using `hTail` and `R₀ ≤ R`!
  have hu_exp : (u : ℝ) + 2 * g + 1 = 2 * P := by
    simp only [u, P]; rw [Nat.cast_sub hd1, Nat.cast_one]; ring
  have hv_exp1 : (v : ℝ) + 2 * g + 1 = 2 * P - 1 := by
    simp only [v, P]; rw [Nat.cast_sub (by omega : 2 ≤ d)]; norm_num; ring
  have hv_exp0 : (v : ℝ) + 2 * g = 2 * P - 2 := by
    simp only [v, P]; rw [Nat.cast_sub (by omega : 2 ≤ d)]; norm_num; ring
  have hu_exp0 : (u : ℝ) + 2 * g = 2 * P - 1 := by
    simp only [u, P]; rw [Nat.cast_sub hd1, Nat.cast_one]; ring
  have h2g_eq : R ^ (2 * g) = R ^ (2 * P - 2) / R ^ v := by
    rw [eq_div_iff (pow_pos hR_pos v).ne', ← rpow_natCast R v, ← rpow_add hR_pos]
    congr 1; simp only [v, P]; rw [Nat.cast_sub (by omega : 2 ≤ d)]; norm_num; ring
  have hR_pow_mono : b ^ (d - 1) / R ^ v ≤ b ^ (d - 1) / R₀ ^ v :=
    div_le_div_of_nonneg_left (pow_nonneg hb_pos.le _) (pow_pos hR₀ v)
      (pow_le_pow_left₀ hR₀.le hR_ge v)
  have hR_tail : b * (Mv + b ^ (d - 1) / R ^ v) + P * c * betaI u g ≤ R * (b * betaI v g - Mu) := by
    have h1 : R₀ * (b * betaI v g - Mu) ≤ R * (b * betaI v g - Mu) :=
      mul_le_mul_of_nonneg_right hR_ge hGap_nn
    have h2 : b * (Mv + b ^ (d - 1) / R ^ v) ≤ b * (Mv + b ^ (d - 1) / R₀ ^ v) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hR_pow_mono Mv) hb_pos.le
    exact (add_le_add_left h2 _).trans (hTail.le.trans h1)
  have hR_split : R ^ (2 * P - 1) = R * R ^ (2 * P - 2) := by
    conv_rhs => lhs; rw [← rpow_one R]
    rw [← rpow_add hR_pos]; congr 1; ring
  have hbetaI_nn : 0 ≤ betaI u g := by
    unfold betaI
    have h1 := Gamma_pos_of_pos (by positivity : 0 < ((u : ℝ) + 1) / 2)
    have h2 := Gamma_pos_of_pos (by linarith : 0 < g + 1)
    have h3 := Gamma_pos_of_pos (by positivity : 0 < ((u : ℝ) + 1) / 2 + (g + 1))
    positivity
  have hfinal_alg :
      (betaI u g * R ^ ((u : ℝ) + 2 * g + 1) + Mu * R ^ ((u : ℝ) + 2 * g)) -
        b * (betaI v g * R ^ ((v : ℝ) + 2 * g + 1) -
          Mv * R ^ ((v : ℝ) + 2 * g) - b ^ (d - 1) * R ^ (2 * g)) ≤
      betaI u g * (R ^ (2 * P) - P * c * R ^ (2 * P - 2)) := by
    rw [hu_exp, hu_exp0, hv_exp1, hv_exp0, h2g_eq, hR_split]
    have hnonneg : 0 ≤ (R * (b * betaI v g - Mu) -
        (b * (Mv + b ^ (d - 1) / R ^ v) + P * c * betaI u g)) * R ^ (2 * P - 2) :=
      mul_nonneg (sub_nonneg.mpr hR_tail) (rpow_nonneg hR_pos.le _)
    have hlhs_rew :
        betaI u g * (R ^ (2 * P) - P * c * R ^ (2 * P - 2)) -
        ((betaI u g * R ^ (2 * P) + Mu * (R * R ^ (2 * P - 2))) -
          b * (betaI v g * (R * R ^ (2 * P - 2)) - Mv * R ^ (2 * P - 2) -
            b ^ (d - 1) * (R ^ (2 * P - 2) / R ^ v))) =
        (R * (b * betaI v g - Mu) - (b * (Mv + b ^ (d - 1) / R ^ v) + P * c * betaI u g)) *
          R ^ (2 * P - 2) := by ring
    exact sub_nonneg.mp (hlhs_rew ▸ hnonneg)
  have htarget_le : betaI u g * (R ^ (2 * P) - P * c * R ^ (2 * P - 2)) ≤ betaI u g * (L + s) ^ P :=
    mul_le_mul_of_nonneg_left hbernoulli hbetaI_nn
  have hcombine : (Nat.factorial (d - 1) : ℝ) *
      ∑ l ∈ Finset.Icc 1 (Nat.sqrt ⌊L⌋₊),
        (if (hemiEig d l : ℝ) ≤ L then (hemiMult d l : ℝ) * (L + a - (hemiEig d l : ℝ)) ^ g else 0) ≤
      (betaI u g * R ^ ((u : ℝ) + 2 * g + 1) + Mu * R ^ ((u : ℝ) + 2 * g)) -
        b * (betaI v g * R ^ ((v : ℝ) + 2 * g + 1) -
          Mv * R ^ ((v : ℝ) + 2 * g) - b ^ (d - 1) * R ^ (2 * g)) := by
    have hb_mul := mul_le_mul_of_nonneg_left hsum_v_ge hb_pos.le
    exact (hfac_sum.trans hextend_sum).trans (sub_le_sub hsum_u_le hb_mul)
  exact hcombine.trans (hfinal_alg.trans htarget_le)

/-! ### Part 5: Direct Self-Contained Analytic Proofs of `R_1(S^d_+) ≤ R_1^{cl}(S^d_+)` for `d = 3, 4, 5` -/

/-- Exact value of `rieszCl d |S^d_+| 1 1 Λ = (2 / ((d + 2) * d!)) * Λ^(1 + d / 2)` (no `π`!). -/
theorem rieszCl_hemisphere_one_eq (d : ℕ) (Λ : ℝ) :
    rieszCl (d : ℝ) (hemisphereVol d) 1 1 Λ =
      2 / (((d : ℝ) + 2) * (Nat.factorial d : ℝ)) * Λ ^ (1 + (d : ℝ) / 2) := by
  rw [rieszCl_hemisphere_eq]
  have hG2 : Gamma ((1 : ℝ) + 1) = 1 := by
    rw [Gamma_add_one one_ne_zero, Gamma_one, one_mul]
  have hGstep : Gamma ((1 : ℝ) + 1 + (d : ℝ) / 2) =
      (1 + (d : ℝ) / 2) * Gamma (1 + (d : ℝ) / 2) := by
    rw [show (1 : ℝ) + 1 + (d : ℝ) / 2 = (1 + (d : ℝ) / 2) + 1 by ring,
      Gamma_add_one (by positivity)]
  rw [hG2, hGstep]
  have hGne : Gamma (1 + (d : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hfne : (Nat.factorial d : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Convexity tangent lower bound for `L ↦ L^p` (`p ≥ 1`):
`a^p + p * a^(p - 1) * (L - a) ≤ L^p` for `0 < a ≤ L`. -/
theorem rpow_tangent_lower {p a L : ℝ} (hp : 1 ≤ p) (ha : 0 < a) (hL : a ≤ L) :
    a ^ p + p * a ^ (p - 1) * (L - a) ≤ L ^ p := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ p) := convexOn_rpow hp
  rcases eq_or_lt_of_le hL with rfl | hlt
  · simp
  have hderiv : HasDerivAt (fun x : ℝ => x ^ p) (p * a ^ (p - 1)) a :=
    hasDerivAt_rpow_const (Or.inl ha.ne')
  -- By convexity, `p * a^(p - 1) ≤ (L^p - a^p) / (L - a)`!
  have hslope : p * a ^ (p - 1) ≤ (L ^ p - a ^ p) / (L - a) := by
    -- Take limit of secant `(x^p - a^p) / (x - a) ≤ (L^p - a^p) / (L - a)` as `x → a+`!
    have hsec : ∀ x ∈ Set.Ioo a L, (x ^ p - a ^ p) / (x - a) ≤ (L ^ p - a ^ p) / (L - a) := by
      intro x hx
      exact hconv.secant_mono (Set.mem_Ici.mpr ha.le) (Set.mem_Ici.mpr (le_trans ha.le hx.1.le))
        (Set.mem_Ici.mpr (le_trans ha.le hL)) hx.1.ne' hlt.ne' hx.2.le
    have htend : Filter.Tendsto (fun x : ℝ => (x ^ p - a ^ p) / (x - a))
        (nhdsWithin a (Set.Ioi a)) (nhds (p * a ^ (p - 1))) := by
      have h1 := hasDerivAt_iff_tendsto_slope.mp hderiv
      have h2 := h1.mono_left (nhdsWithin_mono a (show Set.Ioi a ⊆ {a}ᶜ from fun x (hx : a < x) => hx.ne'))
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [slope_def_field]
    have hev : ∀ᶠ x in nhdsWithin a (Set.Ioi a),
        (x ^ p - a ^ p) / (x - a) ≤ (L ^ p - a ^ p) / (L - a) := by
      have hmem : Set.Ioo a L ∈ nhdsWithin a (Set.Ioi a) :=
        Ioo_mem_nhdsGT hlt
      filter_upwards [hmem] with x hx
      exact hsec x hx
    exact le_of_tendsto htend hev
  have hpos : 0 < L - a := sub_pos.mpr hlt
  have := (le_div_iff₀ hpos).mp hslope
  linarith

/-- Piecewise-linear representation of `hemiRiesz d 1 Λ` on `[λ_l, λ_{l+1}]`:
for `l ≥ 1` and `hemiEig d l ≤ Λ ≤ hemiEig d (l + 1)`,
`hemiRiesz d 1 Λ = hemiRiesz d 1 (hemiEig d l) + choose(l + d - 1, d) * (Λ - hemiEig d l)`. -/
theorem hemiRiesz_one_linear_between {d l : ℕ} {Λ : ℝ}
    (hd : 1 ≤ d) (hlo : (hemiEig d l : ℝ) ≤ Λ) (hhi : Λ ≤ (hemiEig d (l + 1) : ℝ)) :
    hemiRiesz d 1 Λ =
      hemiRiesz d 1 (hemiEig d l : ℝ) +
        (Nat.choose (l + d - 1) d : ℝ) * (Λ - (hemiEig d l : ℝ)) := by
  have hΛ_nn : 0 ≤ Λ := le_trans (Nat.cast_nonneg _) hlo
  set M : ℕ := max (l + 1) (Nat.sqrt ⌊Λ⌋₊)
  rw [hemiRiesz_eq_sum_of_ge hd one_pos hΛ_nn (le_max_right _ _),
    hemiRiesz_eq_sum_of_ge hd one_pos (Nat.cast_nonneg _)
      (le_trans (Nat.sqrt_le_sqrt (Nat.floor_mono hlo)) (le_max_right _ _))]
  -- Split both sums at `l` (terms `j > l` vanish!)
  have hzero1 : ∀ j ∈ Finset.Icc 1 M, l < j →
      (hemiMult d j : ℝ) * posPart (Λ - (hemiEig d j : ℝ)) ^ (1 : ℝ) = 0 := by
    intro j _ hjl
    have hge : hemiEig d (l + 1) ≤ hemiEig d j := (hemiEig_strictMono hd).monotone hjl
    have hge_r : (hemiEig d (l + 1) : ℝ) ≤ (hemiEig d j : ℝ) := by exact_mod_cast hge
    rw [rpow_one, posPart_eq_zero (by linarith), mul_zero]
  have hzero2 : ∀ j ∈ Finset.Icc 1 M, l < j →
      (hemiMult d j : ℝ) * posPart ((hemiEig d l : ℝ) - (hemiEig d j : ℝ)) ^ (1 : ℝ) = 0 := by
    intro j _ hjl
    have hge : hemiEig d l ≤ hemiEig d j := (hemiEig_strictMono hd).monotone (by omega)
    have hge_r : (hemiEig d l : ℝ) ≤ (hemiEig d j : ℝ) := by exact_mod_cast hge
    rw [rpow_one, posPart_eq_zero (by linarith), mul_zero]
  have htrim1 : ∑ j ∈ Finset.Icc 1 M,
        (hemiMult d j : ℝ) * posPart (Λ - (hemiEig d j : ℝ)) ^ (1 : ℝ) =
      ∑ j ∈ Finset.Icc 1 l, (hemiMult d j : ℝ) * (Λ - (hemiEig d j : ℝ)) := by
    have hsub : Finset.Icc 1 l ⊆ Finset.Icc 1 M := Finset.Icc_subset_Icc_right (by omega)
    rw [← Finset.sum_subset hsub (fun j hj hnot => by
      rw [Finset.mem_Icc] at hj hnot; exact hzero1 j (Finset.mem_Icc.mpr hj) (by omega))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hle : (hemiEig d j : ℝ) ≤ (hemiEig d l : ℝ) := by
      exact_mod_cast (hemiEig_strictMono hd).monotone (Finset.mem_Icc.mp hj).2
    rw [rpow_one, posPart_eq_self (by linarith)]
  have htrim2 : ∑ j ∈ Finset.Icc 1 M,
        (hemiMult d j : ℝ) * posPart ((hemiEig d l : ℝ) - (hemiEig d j : ℝ)) ^ (1 : ℝ) =
      ∑ j ∈ Finset.Icc 1 l, (hemiMult d j : ℝ) * ((hemiEig d l : ℝ) - (hemiEig d j : ℝ)) := by
    have hsub : Finset.Icc 1 l ⊆ Finset.Icc 1 M := Finset.Icc_subset_Icc_right (by omega)
    rw [← Finset.sum_subset hsub (fun j hj hnot => by
      rw [Finset.mem_Icc] at hj hnot; exact hzero2 j (Finset.mem_Icc.mpr hj) (by omega))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hle : (hemiEig d j : ℝ) ≤ (hemiEig d l : ℝ) := by
      exact_mod_cast (hemiEig_strictMono hd).monotone (Finset.mem_Icc.mp hj).2
    rw [rpow_one, posPart_eq_self (by linarith)]
  rw [htrim1, htrim2, ← sum_hemiMult_eq_choose hd l, Nat.cast_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Exact closed-form node sum for `d = 3`:
`60 * hemiRiesz 3 1 (m^2 - 1) = 4 m^5 - 15/2 m^4 - 5 m^3 + 15/2 m^2 + m` (for `m = l + 1 ≥ 2`). -/
theorem hemiRiesz_zero {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ) : hemiRiesz d γ 0 = 0 := by
  rw [hemiRiesz_eq_sum_of_ge hd hγ le_rfl (M := 0) (by simp)]
  simp

theorem hemiRiesz_one_d3_node (l : ℕ) :
    let m : ℝ := (l : ℝ) + 1
    60 * hemiRiesz 3 1 (hemiEig 3 l : ℝ) =
      4 * m ^ 5 - (15 / 2 : ℝ) * m ^ 4 - 5 * m ^ 3 + (15 / 2 : ℝ) * m ^ 2 + m := by
  induction l with
  | zero =>
    have h0 : hemiEig 3 0 = 0 := rfl
    rw [h0, Nat.cast_zero, hemiRiesz_zero (by norm_num) one_pos]; norm_num
  | succ k ih =>
    have hstep := hemiRiesz_one_linear_between (d := 3) (l := k) (Λ := (hemiEig 3 (k + 1) : ℝ))
      (by norm_num) (by exact_mod_cast (hemiEig_strictMono (by norm_num)).monotone (Nat.le_succ k))
      le_rfl
    have heig : ∀ n : ℕ, (hemiEig 3 n : ℝ) = ((n : ℝ) + 1) ^ 2 - 1 := fun n => by
      unfold hemiEig; push_cast; ring
    have hchoose : (Nat.choose (k + 3 - 1) 3 : ℝ) =
        (((k : ℝ) + 1) ^ 3 - ((k : ℝ) + 1)) / 6 := by
      have h1 := choose_mul_factorial_eq_prod 3 k
      have hsub : k + 3 - 1 = k + 2 := by omega
      rw [hsub] at h1 ⊢
      have hprod : ∏ i ∈ Finset.range 3, (k + i) = k * (k + 1) * (k + 2) := by
        simp [Finset.prod_range_succ]
      rw [hprod] at h1
      have hfac : Nat.factorial 3 = 6 := by decide
      rw [hfac] at h1
      have hcast : (Nat.choose (k + 2) 3 : ℝ) * 6 = (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
        exact_mod_cast h1
      linarith
    rw [hstep, mul_add, ih, hchoose, heig (k + 1), heig k]
    push_cast
    ring

private lemma hemi_R1_d3_step {m a Λ : ℝ} (hm3 : 3 ≤ m) (ha_eq : a = m ^ 2 - 1)
    (hlo : a ≤ Λ) (hstep_le : Λ - a ≤ 2 * m + 1) :
    (4 * m ^ 5 - (15 / 2 : ℝ) * m ^ 4 - 5 * m ^ 3 + (15 / 2 : ℝ) * m ^ 2 + m) +
      10 * (m ^ 3 - m) * (Λ - a) ≤ 4 * Λ ^ (5 / 2 : ℝ) := by
  have ha_pos : 0 < a := by rw [ha_eq]; nlinarith
  have htan := rpow_tangent_lower (p := (5 / 2 : ℝ)) (a := a) (L := Λ) (by norm_num) ha_pos hlo
  have h52_low : 4 * m ^ 5 - 10 * m ^ 3 ≤ 4 * a ^ (5 / 2 : ℝ) := by
    have h1 : (m ^ 2 - 1) ^ 5 ≥ (m ^ 5 - (5 / 2 : ℝ) * m ^ 3) ^ 2 := by
      have hdiff : (m ^ 2 - 1) ^ 5 - (m ^ 5 - (5 / 2 : ℝ) * m ^ 3) ^ 2 =
          (15 / 4 : ℝ) * m ^ 6 - 10 * m ^ 4 + 5 * m ^ 2 - 1 := by ring
      have : 0 ≤ (15 / 4 : ℝ) * m ^ 6 - 10 * m ^ 4 + 5 * m ^ 2 - 1 := by
        have hm2 : 9 ≤ m ^ 2 := by nlinarith
        have : 0 ≤ m ^ 4 := by positivity
        nlinarith [sq_nonneg (m ^ 2 - 4)]
      linarith
    have ha52_sq : (a ^ (5 / 2 : ℝ)) ^ 2 = (m ^ 2 - 1) ^ 5 := by
      rw [← rpow_natCast, ← rpow_mul ha_pos.le, ha_eq]; norm_num
    have hnn1 : 0 ≤ m ^ 5 - (5 / 2 : ℝ) * m ^ 3 := by
      have hrew : m ^ 5 - (5 / 2 : ℝ) * m ^ 3 = m ^ 3 * (m ^ 2 - 5 / 2) := by ring
      rw [hrew]; exact mul_nonneg (by positivity) (by nlinarith)
    have hnn2 : 0 ≤ a ^ (5 / 2 : ℝ) := rpow_nonneg ha_pos.le _
    nlinarith [sq_nonneg (a ^ (5 / 2 : ℝ) - (m ^ 5 - (5 / 2 : ℝ) * m ^ 3))]
  have h32_low : m ^ 3 - (3 / 2 : ℝ) * m ≤ a ^ (3 / 2 : ℝ) := by
    have h1 : (m ^ 2 - 1) ^ 3 ≥ (m ^ 3 - (3 / 2 : ℝ) * m) ^ 2 := by
      have hdiff : (m ^ 2 - 1) ^ 3 - (m ^ 3 - (3 / 2 : ℝ) * m) ^ 2 =
          (3 / 4 : ℝ) * m ^ 2 - 1 := by ring
      nlinarith
    have ha32_sq : (a ^ (3 / 2 : ℝ)) ^ 2 = (m ^ 2 - 1) ^ 3 := by
      rw [← rpow_natCast, ← rpow_mul ha_pos.le, ha_eq]; norm_num
    have hnn1 : 0 ≤ m ^ 3 - (3 / 2 : ℝ) * m := by
      have hrew : m ^ 3 - (3 / 2 : ℝ) * m = m * (m ^ 2 - 3 / 2) := by ring
      rw [hrew]; nlinarith
    have hnn2 : 0 ≤ a ^ (3 / 2 : ℝ) := rpow_nonneg ha_pos.le _
    nlinarith [sq_nonneg (a ^ (3 / 2 : ℝ) - (m ^ 3 - (3 / 2 : ℝ) * m))]
  have hexp_sub : (5 / 2 : ℝ) - 1 = 3 / 2 := by norm_num
  rw [hexp_sub] at htan
  have hslope_diff : (10 * (m ^ 3 - m) - 10 * a ^ (3 / 2 : ℝ)) * (Λ - a) ≤ 5 * m * (2 * m + 1) := by
    have h1 : 10 * (m ^ 3 - m) - 10 * a ^ (3 / 2 : ℝ) ≤ 5 * m := by linarith
    have h2 : 0 ≤ Λ - a := sub_nonneg.mpr hlo
    have h3 : (10 * (m ^ 3 - m) - 10 * a ^ (3 / 2 : ℝ)) * (Λ - a) ≤ (5 * m) * (Λ - a) :=
      mul_le_mul_of_nonneg_right h1 h2
    nlinarith
  have hpoly_pos : 0 ≤ (15 / 2 : ℝ) * m ^ 4 - 5 * m ^ 3 - (35 / 2 : ℝ) * m ^ 2 - 6 * m := by
    have hrew : (15 / 2 : ℝ) * m ^ 4 - 5 * m ^ 3 - (35 / 2 : ℝ) * m ^ 2 - 6 * m =
        (15 / 2 : ℝ) * m ^ 2 * (m - 3) ^ 2 + 40 * m ^ 2 * (m - 3) + 35 * m * (m - 3) + 99 * m := by
      ring
    rw [hrew]
    have h1 : 0 ≤ (15 / 2 : ℝ) * m ^ 2 * (m - 3) ^ 2 := by positivity
    have h2 : 0 ≤ 40 * m ^ 2 * (m - 3) := by
      have : 0 ≤ m ^ 2 := sq_nonneg m
      nlinarith
    have h3 : 0 ≤ 35 * m * (m - 3) := by nlinarith
    linarith
  linarith

/-- **Exact analytic proof of `R_1(S^3_+) ≤ R_1^{cl}(S^3_+)` for ALL `Λ ≥ 0`**! -/
theorem hemi_R1_d3 :
    ∀ Λ : ℝ, 0 ≤ Λ → hemiRiesz 3 1 Λ ≤ rieszCl (3 : ℝ) (hemisphereVol 3) 1 1 Λ := by
  intro Λ hΛ
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rieszCl_hemisphere_one_eq]
  have hcl_eq : 60 * (2 / ((((3 : ℕ) : ℝ) + 2) * (Nat.factorial 3 : ℝ)) * Λ ^ (1 + ((3 : ℕ) : ℝ) / 2)) =
      4 * Λ ^ (5 / 2 : ℝ) := by
    have hf : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hf]; norm_num; ring
  suffices h60 : 60 * hemiRiesz 3 1 Λ ≤ 4 * Λ ^ (5 / 2 : ℝ) by linarith [hcl_eq]
  by_cases hlt3 : Λ < 3
  · have h0 : hemiRiesz 3 1 Λ = 0 := by
      rw [hemiRiesz_eq_sum_of_ge (by norm_num) one_pos hΛ (M := 1) (by
        have hfl : ⌊Λ⌋₊ < 3 := (Nat.floor_lt hΛ).mpr hlt3
        exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by change ⌊Λ⌋₊ < 4; omega)))]
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have he1 : (hemiEig 3 1 : ℝ) = 3 := by unfold hemiEig; norm_num
      rw [he1, rpow_one, posPart_eq_zero (by linarith), mul_zero]
    rw [h0, mul_zero]; positivity
  push Not at hlt3
  by_cases hle8 : Λ ≤ 8
  · have hlin := hemiRiesz_one_linear_between (d := 3) (l := 1) (Λ := Λ) (by norm_num)
      (by unfold hemiEig; norm_num; linarith) (by unfold hemiEig; norm_num; linarith)
    have hnode := hemiRiesz_one_d3_node 1
    norm_num [hemiEig] at hnode
    have hch : (Nat.choose (1 + 3 - 1) 3 : ℝ) = 1 := by exact_mod_cast (by decide : Nat.choose 3 3 = 1)
    have he1 : (hemiEig 3 1 : ℝ) = 3 := by unfold hemiEig; norm_num
    have hR_eq : hemiRiesz 3 1 Λ = Λ - 3 := by rw [hlin, hch, he1]; linarith
    rw [hR_eq]
    have hsq : (15 * (Λ - 3)) ^ 2 ≤ Λ ^ 5 := by
      set t : ℝ := Λ - 3
      have ht0 : 0 ≤ t := by linarith
      have hΛ_eq : Λ = t + 3 := by simp only [t]; ring
      rw [hΛ_eq]
      have hdiff : (t + 3) ^ 5 - (15 * t) ^ 2 =
          t ^ 5 + 15 * t ^ 4 + 90 * t ^ 3 + 45 * t ^ 2 + 405 * t + 243 := by ring
      have hpos : 0 ≤ t ^ 5 + 15 * t ^ 4 + 90 * t ^ 3 + 45 * t ^ 2 + 405 * t + 243 := by positivity
      linarith
    have h52_sq : (Λ ^ (5 / 2 : ℝ)) ^ 2 = Λ ^ 5 := by
      rw [← rpow_natCast, ← rpow_mul hΛ]; norm_num
    have hnn : 0 ≤ Λ ^ (5 / 2 : ℝ) := rpow_nonneg hΛ _
    nlinarith [sq_nonneg (15 * (Λ - 3) - Λ ^ (5 / 2 : ℝ))]
  push Not at hle8
  set N : ℕ := ⌊Λ⌋₊
  have hN8 : 8 ≤ N := Nat.le_floor hle8.le
  let S := (Finset.range (N + 2)).filter fun j => hemiEig 3 j ≤ N
  have h2_mem : 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
    unfold hemiEig; omega⟩
  set l : ℕ := S.max' ⟨2, h2_mem⟩
  have hl2 : 2 ≤ l := Finset.le_max' S 2 h2_mem
  have hl_eig : hemiEig 3 l ≤ N := (Finset.mem_filter.mp (Finset.max'_mem S ⟨2, h2_mem⟩)).2
  have hl_next : N < hemiEig 3 (l + 1) := by
    by_contra hle; push Not at hle
    have hlt_r : l + 1 < N + 2 := by
      have hsq := le_trans (hemiEig_ge_sq (by norm_num : 1 ≤ 3)) hle
      nlinarith
    have hmem : l + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_r, hle⟩
    have := Finset.le_max' S (l + 1) hmem
    omega
  have hlo : (hemiEig 3 l : ℝ) ≤ Λ := le_trans (by exact_mod_cast hl_eig) (Nat.floor_le hΛ)
  have hhi : Λ ≤ (hemiEig 3 (l + 1) : ℝ) := by
    have h1 : (N : ℝ) + 1 ≤ (hemiEig 3 (l + 1) : ℝ) := by exact_mod_cast hl_next
    linarith [Nat.lt_floor_add_one Λ]
  rw [hemiRiesz_one_linear_between (by norm_num) hlo hhi, mul_add, hemiRiesz_one_d3_node l]
  set m : ℝ := (l : ℝ) + 1
  have hm3 : 3 ≤ m := by
    have : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
    simp only [m]; linarith
  set a : ℝ := (hemiEig 3 l : ℝ)
  have ha_eq : a = m ^ 2 - 1 := by simp only [a, m, hemiEig]; push_cast; ring
  have hstep_le : Λ - a ≤ 2 * m + 1 := by
    have hnext_eq : (hemiEig 3 (l + 1) : ℝ) = (m + 1) ^ 2 - 1 := by
      simp only [m, hemiEig]; push_cast; ring
    linarith
  have hchoose : 60 * (Nat.choose (l + 3 - 1) 3 : ℝ) = 10 * (m ^ 3 - m) := by
    have h1 := choose_mul_factorial_eq_prod 3 l
    have hsub : l + 3 - 1 = l + 2 := by omega
    rw [hsub] at h1 ⊢
    have hprod : ∏ i ∈ Finset.range 3, (l + i) = l * (l + 1) * (l + 2) := by
      simp [Finset.prod_range_succ]
    rw [hprod] at h1
    have hfac : Nat.factorial 3 = 6 := by decide
    rw [hfac] at h1
    have hcast : (Nat.choose (l + 2) 3 : ℝ) * 6 = (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2) := by
      exact_mod_cast h1
    simp only [m]; linarith
  rw [← mul_assoc, hchoose]
  exact hemi_R1_d3_step hm3 ha_eq hlo hstep_le

/-- Exact closed-form node sum for `d = 4`:
`360 * hemiRiesz 4 1 (l (l + 3)) = 5 * (l (l + 3))^3 - 2 * l * (l + 3) * (6 l^3 + 17 l^2 + 9 l + 8)`. -/
theorem hemiRiesz_one_d4_node (l : ℕ) :
    let x : ℝ := (l : ℝ)
    360 * hemiRiesz 4 1 (hemiEig 4 l : ℝ) =
      5 * (x * (x + 3)) ^ 3 - 2 * x * (x + 3) * (6 * x ^ 3 + 17 * x ^ 2 + 9 * x + 8) := by
  induction l with
  | zero =>
    have h0 : hemiEig 4 0 = 0 := rfl
    rw [h0, Nat.cast_zero, hemiRiesz_zero (by norm_num) one_pos]; norm_num
  | succ k ih =>
    have hstep := hemiRiesz_one_linear_between (d := 4) (l := k) (Λ := (hemiEig 4 (k + 1) : ℝ))
      (by norm_num) (by exact_mod_cast (hemiEig_strictMono (by norm_num)).monotone (Nat.le_succ k))
      le_rfl
    have heig : ∀ n : ℕ, (hemiEig 4 n : ℝ) = (n : ℝ) * ((n : ℝ) + 3) := fun n => by
      unfold hemiEig; push_cast; ring
    have hchoose : (Nat.choose (k + 4 - 1) 4 : ℝ) =
        (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) / 24 := by
      have h1 := choose_mul_factorial_eq_prod 4 k
      have hsub : k + 4 - 1 = k + 3 := by omega
      rw [hsub] at h1 ⊢
      have hprod : ∏ i ∈ Finset.range 4, (k + i) = k * (k + 1) * (k + 2) * (k + 3) := by
        simp [Finset.prod_range_succ]
      rw [hprod] at h1
      have hfac : Nat.factorial 4 = 24 := by decide
      rw [hfac] at h1
      have hcast : (Nat.choose (k + 3) 4 : ℝ) * 24 =
          (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) := by
        exact_mod_cast h1
      linarith
    rw [hstep, mul_add, ih, hchoose, heig (k + 1), heig k]
    push_cast
    ring

/-- **Exact analytic proof of `R_1(S^4_+) ≤ R_1^{cl}(S^4_+)` for ALL `Λ ≥ 0`**! -/
theorem hemi_R1_d4 :
    ∀ Λ : ℝ, 0 ≤ Λ → hemiRiesz 4 1 Λ ≤ rieszCl (4 : ℝ) (hemisphereVol 4) 1 1 Λ := by
  intro Λ hΛ
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rieszCl_hemisphere_one_eq]
  have hcl_eq : 2 / ((((4 : ℕ) : ℝ) + 2) * (Nat.factorial 4 : ℝ)) * Λ ^ (1 + ((4 : ℕ) : ℝ) / 2) =
      5 * Λ ^ 3 / 360 := by
    have hf : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    have hexp : (1 : ℝ) + ((4 : ℕ) : ℝ) / 2 = (3 : ℕ) := by norm_num
    rw [hf, hexp, rpow_natCast]; norm_num; ring
  rw [hcl_eq]
  suffices h360 : 360 * hemiRiesz 4 1 Λ ≤ 5 * Λ ^ 3 by linarith
  by_cases hlt4 : Λ < 4
  · have h0 : hemiRiesz 4 1 Λ = 0 := by
      rw [hemiRiesz_eq_sum_of_ge (by norm_num) one_pos hΛ (M := 1) (by
        have hfl : ⌊Λ⌋₊ < 4 := (Nat.floor_lt hΛ).mpr hlt4
        exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by change ⌊Λ⌋₊ < 4; omega)))]
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have he1 : (hemiEig 4 1 : ℝ) = 4 := by unfold hemiEig; norm_num
      rw [he1, rpow_one, posPart_eq_zero (by linarith), mul_zero]
    rw [h0, mul_zero]; positivity
  push Not at hlt4
  by_cases hlt10 : Λ ≤ 10
  · have hlin := hemiRiesz_one_linear_between (d := 4) (l := 1) (Λ := Λ) (by norm_num)
      (by unfold hemiEig; norm_num; linarith) (by unfold hemiEig; norm_num; linarith)
    have hnode := hemiRiesz_one_d4_node 1
    norm_num [hemiEig] at hnode
    have hch : (Nat.choose (1 + 4 - 1) 4 : ℝ) = 1 := by exact_mod_cast (by decide : Nat.choose 4 4 = 1)
    have he1 : (hemiEig 4 1 : ℝ) = 4 := by unfold hemiEig; norm_num
    have hR_eq : 360 * hemiRiesz 4 1 Λ = 360 * (Λ - 4) := by
      rw [hlin, mul_add, hch, he1]; linarith
    rw [hR_eq]
    have hfact : 5 * Λ ^ 3 - 360 * (Λ - 4) = 5 * (Λ - 5) ^ 2 * (Λ + 10) + 15 * Λ + 190 := by ring
    nlinarith [sq_nonneg (Λ - 5)]
  push Not at hlt10
  set N : ℕ := ⌊Λ⌋₊
  have hN10 : 10 ≤ N := Nat.le_floor hlt10.le
  let S := (Finset.range (N + 2)).filter fun j => hemiEig 4 j ≤ N
  have h2_mem : 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
    unfold hemiEig; omega⟩
  set l : ℕ := S.max' ⟨2, h2_mem⟩
  have hl2 : 2 ≤ l := Finset.le_max' S 2 h2_mem
  have hl_eig : hemiEig 4 l ≤ N := (Finset.mem_filter.mp (Finset.max'_mem S ⟨2, h2_mem⟩)).2
  have hl_next : N < hemiEig 4 (l + 1) := by
    by_contra hle; push Not at hle
    have hlt_r : l + 1 < N + 2 := by
      have hsq := le_trans (hemiEig_ge_sq (by norm_num : 1 ≤ 4)) hle
      nlinarith
    have := Finset.le_max' S (l + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_r, hle⟩)
    omega
  have hlo : (hemiEig 4 l : ℝ) ≤ Λ := le_trans (by exact_mod_cast hl_eig) (Nat.floor_le hΛ)
  have hhi : Λ ≤ (hemiEig 4 (l + 1) : ℝ) := by
    have h1 : (N : ℝ) + 1 ≤ (hemiEig 4 (l + 1) : ℝ) := by exact_mod_cast hl_next
    linarith [Nat.lt_floor_add_one Λ]
  rw [hemiRiesz_one_linear_between (by norm_num) hlo hhi, mul_add, hemiRiesz_one_d4_node l]
  set x : ℝ := (l : ℝ)
  have hx2 : 2 ≤ x := by simp only [x]; exact_mod_cast hl2
  set a : ℝ := x * (x + 3)
  have ha_eq : (hemiEig 4 l : ℝ) = a := by simp only [a, x, hemiEig]; push_cast; ring
  have hstep_le : Λ - a ≤ 2 * x + 4 := by
    have hnext_eq : (hemiEig 4 (l + 1) : ℝ) = (x + 1) * (x + 4) := by
      simp only [x, hemiEig]; push_cast; ring
    linarith
  have hch : 360 * (Nat.choose (l + 4 - 1) 4 : ℝ) = 15 * x * (x + 1) * (x + 2) * (x + 3) := by
    have h1 := choose_mul_factorial_eq_prod 4 l
    have hsub : l + 4 - 1 = l + 3 := by omega
    rw [hsub] at h1 ⊢
    have hprod : ∏ i ∈ Finset.range 4, (l + i) = l * (l + 1) * (l + 2) * (l + 3) := by
      simp [Finset.prod_range_succ]
    rw [hprod] at h1
    have hfac : Nat.factorial 4 = 24 := by decide
    rw [hfac] at h1
    have hcast : (Nat.choose (l + 3) 4 : ℝ) * 24 =
        (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2) * ((l : ℝ) + 3) := by
      exact_mod_cast h1
    simp only [x]; linarith
  rw [ha_eq, ← mul_assoc, hch]
  have hcubic : 5 * a ^ 3 + 15 * a ^ 2 * (Λ - a) ≤ 5 * Λ ^ 3 := by
    have hdiff : 5 * Λ ^ 3 - (5 * a ^ 3 + 15 * a ^ 2 * (Λ - a)) =
        5 * (Λ - a) ^ 2 * (Λ + 2 * a) := by ring
    have ha_nn : 0 ≤ a := by simp only [a]; nlinarith
    have hΛ_nn : 0 ≤ Λ := hΛ
    nlinarith [sq_nonneg (Λ - a)]
  have hslope_eq : 15 * x * (x + 1) * (x + 2) * (x + 3) - 15 * a ^ 2 = 30 * a := by
    simp only [a]; ring
  have hdrop_le : 30 * a * (Λ - a) ≤ 30 * a * (2 * x + 4) := by
    have ha_nn : 0 ≤ a := by simp only [a]; nlinarith
    exact mul_le_mul_of_nonneg_left hstep_le (by linarith)
  have hgap_beats : 30 * a * (2 * x + 4) ≤ 2 * a * (6 * x ^ 3 + 17 * x ^ 2 + 9 * x + 8) := by
    have ha_nn : 0 ≤ a := by simp only [a]; nlinarith
    have hpoly : 30 * (2 * x + 4) ≤ 2 * (6 * x ^ 3 + 17 * x ^ 2 + 9 * x + 8) := by
      nlinarith [sq_nonneg (x - 2)]
    nlinarith
  have hgoal_rew : 2 * x * (x + 3) * (6 * x ^ 3 + 17 * x ^ 2 + 9 * x + 8) =
      2 * a * (6 * x ^ 3 + 17 * x ^ 2 + 9 * x + 8) := by simp only [a]; ring
  linarith

/-- Exact closed-form node sum for `d = 5`:
`5040 * hemiRiesz 5 1 (m^2 - 4) = 12 m^7 - 35 m^6 - 63 m^5 + 175 m^4 + 63 m^3 - 140 m^2 - 12 m`
where `m = l + 2`. -/
theorem hemiRiesz_one_d5_node (l : ℕ) :
    let m : ℝ := (l : ℝ) + 2
    5040 * hemiRiesz 5 1 (hemiEig 5 l : ℝ) =
      12 * m ^ 7 - 35 * m ^ 6 - 63 * m ^ 5 + 175 * m ^ 4 + 63 * m ^ 3 - 140 * m ^ 2 - 12 * m := by
  induction l with
  | zero =>
    have h0 : hemiEig 5 0 = 0 := rfl
    rw [h0, Nat.cast_zero, hemiRiesz_zero (by norm_num) one_pos]; norm_num
  | succ k ih =>
    have hstep := hemiRiesz_one_linear_between (d := 5) (l := k) (Λ := (hemiEig 5 (k + 1) : ℝ))
      (by norm_num) (by exact_mod_cast (hemiEig_strictMono (by norm_num)).monotone (Nat.le_succ k))
      le_rfl
    have heig : ∀ n : ℕ, (hemiEig 5 n : ℝ) = ((n : ℝ) + 2) ^ 2 - 4 := fun n => by
      unfold hemiEig; push_cast; ring
    have hchoose : 5040 * (Nat.choose (k + 5 - 1) 5 : ℝ) =
        42 * (((k : ℝ) + 2) ^ 5 - 5 * ((k : ℝ) + 2) ^ 3 + 4 * ((k : ℝ) + 2)) := by
      have h1 := choose_mul_factorial_eq_prod 5 k
      have hsub : k + 5 - 1 = k + 4 := by omega
      rw [hsub] at h1 ⊢
      have hprod : ∏ i ∈ Finset.range 5, (k + i) = k * (k + 1) * (k + 2) * (k + 3) * (k + 4) := by
        simp [Finset.prod_range_succ]
      rw [hprod] at h1
      have hfac : Nat.factorial 5 = 120 := by decide
      rw [hfac] at h1
      have hcast : (Nat.choose (k + 4) 5 : ℝ) * 120 =
          (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4) := by
        exact_mod_cast h1
      linarith
    rw [hstep, mul_add, ih, ← mul_assoc, hchoose, heig (k + 1), heig k]
    push_cast
    ring

private lemma hemi_R1_d5_small {Λ : ℝ} (h5 : 5 ≤ Λ) (hle32 : Λ ≤ 32) :
    5040 * hemiRiesz 5 1 Λ ≤ 12 * Λ ^ (7 / 2 : ℝ) := by
  have hΛ : 0 ≤ Λ := by linarith
  have hsq_suff : (420 * hemiRiesz 5 1 Λ) ^ 2 ≤ Λ ^ 7 → 5040 * hemiRiesz 5 1 Λ ≤ 12 * Λ ^ (7 / 2 : ℝ) := by
    intro hsq
    have h7 : (Λ ^ (7 / 2 : ℝ)) ^ 2 = Λ ^ 7 := by
      rw [← rpow_natCast, ← rpow_mul hΛ]; norm_num
    have hnn : 0 ≤ Λ ^ (7 / 2 : ℝ) := rpow_nonneg hΛ _
    have hRnn : 0 ≤ hemiRiesz 5 1 Λ := by
      unfold hemiRiesz; simp only [not_lt.mpr hΛ, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg (posPart_nonneg _) _)
    nlinarith [sq_nonneg (420 * hemiRiesz 5 1 Λ - Λ ^ (7 / 2 : ℝ))]
  apply hsq_suff
  by_cases hle12 : Λ ≤ 12
  · -- `[5, 12]`: `hemiRiesz 5 1 Λ = Λ - 5`
    have hlin := hemiRiesz_one_linear_between (d := 5) (l := 1) (Λ := Λ) (by norm_num)
      (by unfold hemiEig; norm_num; linarith) (by unfold hemiEig; norm_num; linarith)
    have hnode := hemiRiesz_one_d5_node 1
    norm_num [hemiEig] at hnode
    have hch : (Nat.choose (1 + 5 - 1) 5 : ℝ) = 1 := by exact_mod_cast (by decide : Nat.choose 5 5 = 1)
    have he1 : (hemiEig 5 1 : ℝ) = 5 := by unfold hemiEig; norm_num
    have hR_eq : hemiRiesz 5 1 Λ = Λ - 5 := by rw [hlin, hch, he1]; linarith
    rw [hR_eq]
    set t : ℝ := Λ - 5
    have ht0 : 0 ≤ t := by linarith
    have hΛ_eq : Λ = t + 5 := by simp only [t]; ring
    rw [hΛ_eq]
    have hsos : 0 ≤ (t + 5) ^ 7 - (420 * t) ^ 2 := by
      by_cases ht1 : t ≤ 1
      · have hq : 0 ≤ 78125 + 109375 * t - 110775 * t ^ 2 := by nlinarith
        have hex : (t + 5) ^ 7 - (420 * t) ^ 2 =
            t ^ 7 + 35 * t ^ 6 + 525 * t ^ 5 + 4375 * t ^ 4 + 21875 * t ^ 3 +
            (78125 + 109375 * t - 110775 * t ^ 2) := by ring
        have hp : 0 ≤ t ^ 7 + 35 * t ^ 6 + 525 * t ^ 5 + 4375 * t ^ 4 + 21875 * t ^ 3 := by positivity
        linarith
      · push Not at ht1
        have h2 : (t + 5) ^ 7 - (420 * t) ^ 2 =
            t ^ 7 + 35 * t ^ 6 + 525 * t ^ 5 +
            4375 * t ^ 2 * (t - 2) ^ 2 +
            39375 * t * (t - 2) ^ 2 +
            (29225 * t ^ 2 - 48125 * t + 78125) := by ring
        have hq : 0 ≤ 29225 * t ^ 2 - 48125 * t + 78125 := by
          nlinarith [sq_nonneg (t - 1)]
        have hp : 0 ≤ t ^ 7 + 35 * t ^ 6 + 525 * t ^ 5 +
            4375 * t ^ 2 * (t - 2) ^ 2 + 39375 * t * (t - 2) ^ 2 := by positivity
        linarith
    linarith
  · push Not at hle12
    by_cases hle21 : Λ ≤ 21
    · -- `[12, 21]`: `hemiRiesz 5 1 Λ = 6 Λ - 65`
      have hlin := hemiRiesz_one_linear_between (d := 5) (l := 2) (Λ := Λ) (by norm_num)
        (by unfold hemiEig; norm_num; linarith) (by unfold hemiEig; norm_num; linarith)
      have hnode := hemiRiesz_one_d5_node 2
      norm_num [hemiEig] at hnode
      have hch : (Nat.choose (2 + 5 - 1) 5 : ℝ) = 6 := by exact_mod_cast (by decide : Nat.choose 6 5 = 6)
      have he2 : (hemiEig 5 2 : ℝ) = 12 := by unfold hemiEig; norm_num
      have hR_eq : hemiRiesz 5 1 Λ = 6 * Λ - 65 := by rw [hlin, hch, he2]; linarith
      rw [hR_eq]
      set t : ℝ := Λ - 12
      have ht0 : 0 ≤ t := by linarith
      have hΛ_eq : Λ = t + 12 := by simp only [t]; ring
      rw [hΛ_eq]
      have hpoly : (t + 12) ^ 7 - (420 * (6 * (t + 12) - 65)) ^ 2 =
          t ^ 7 + 84 * t ^ 6 + 3024 * t ^ 5 + 60480 * t ^ 4 +
          725760 * t * (t - 1) ^ 2 + 326592 * t ^ 2 + 5358528 * t + 27188208 := by ring
      have hnn : 0 ≤ t ^ 7 + 84 * t ^ 6 + 3024 * t ^ 5 + 60480 * t ^ 4 +
          725760 * t * (t - 1) ^ 2 + 326592 * t ^ 2 + 5358528 * t + 27188208 := by positivity
      linarith
    · -- `[21, 32]`: `hemiRiesz 5 1 Λ = 21 Λ - 380`
      push Not at hle21
      have hlin := hemiRiesz_one_linear_between (d := 5) (l := 3) (Λ := Λ) (by norm_num)
        (by unfold hemiEig; norm_num; linarith) (by unfold hemiEig; norm_num; linarith)
      have hnode := hemiRiesz_one_d5_node 3
      norm_num [hemiEig] at hnode
      have hch : (Nat.choose (3 + 5 - 1) 5 : ℝ) = 21 := by exact_mod_cast (by decide : Nat.choose 7 5 = 21)
      have he3 : (hemiEig 5 3 : ℝ) = 21 := by unfold hemiEig; norm_num
      have hR_eq : hemiRiesz 5 1 Λ = 21 * Λ - 380 := by rw [hlin, hch, he3]; linarith
      rw [hR_eq]
      set t : ℝ := Λ - 21
      have ht0 : 0 ≤ t := by linarith
      have hΛ_eq : Λ = t + 21 := by simp only [t]; ring
      rw [hΛ_eq]
      have hpoly : (t + 21) ^ 7 - (420 * (21 * (t + 21) - 380)) ^ 2 =
          t ^ 7 + 147 * t ^ 6 + 9261 * t ^ 5 + 324135 * t ^ 4 + 6806835 * t ^ 3 +
          7973721 * t ^ 2 + 148426047 * t + 1144704141 := by ring
      have hnn : 0 ≤ t ^ 7 + 147 * t ^ 6 + 9261 * t ^ 5 + 324135 * t ^ 4 + 6806835 * t ^ 3 +
          7973721 * t ^ 2 + 148426047 * t + 1144704141 := by positivity
      linarith

private lemma hemi_R1_d5_step {m a Λ : ℝ} (hm6 : 6 ≤ m) (ha_eq : a = m ^ 2 - 4)
    (hlo : a ≤ Λ) (hstep_le : Λ - a ≤ 2 * m + 1) :
    (12 * m ^ 7 - 35 * m ^ 6 - 63 * m ^ 5 + 175 * m ^ 4 + 63 * m ^ 3 - 140 * m ^ 2 - 12 * m) +
      42 * (m ^ 5 - 5 * m ^ 3 + 4 * m) * (Λ - a) ≤ 12 * Λ ^ (7 / 2 : ℝ) := by
  have ha_pos : 0 < a := by rw [ha_eq]; nlinarith
  have htan := rpow_tangent_lower (p := (7 / 2 : ℝ)) (a := a) (L := Λ) (by norm_num) ha_pos hlo
  have h72_low : m ^ 7 - 14 * m ^ 5 + 56 * m ^ 3 ≤ a ^ (7 / 2 : ℝ) := by
    have h1 : (m ^ 7 - 14 * m ^ 5 + 56 * m ^ 3) ^ 2 ≤ (m ^ 2 - 4) ^ 7 := by
      set u : ℝ := m ^ 2
      have hu36 : 36 ≤ u := by simp only [u]; nlinarith
      have hdiff : (u - 4) ^ 7 - u ^ 3 * (u ^ 2 - 14 * u + 56) ^ 2 =
          28 * u ^ 4 * (u - 24) + 5824 * u ^ 2 * (u - 4) +
          1792 * u ^ 2 + 28672 * u - 16384 := by ring
      have h1' : 0 ≤ 28 * u ^ 4 * (u - 24) := by
        have : 0 ≤ u ^ 4 := by positivity
        nlinarith
      have h2' : 0 ≤ 5824 * u ^ 2 * (u - 4) := by
        have : 0 ≤ u ^ 2 := sq_nonneg u
        nlinarith
      have hpos_d : 0 ≤ (u - 4) ^ 7 - u ^ 3 * (u ^ 2 - 14 * u + 56) ^ 2 := by
        rw [hdiff]; nlinarith [sq_nonneg u]
      have hlhs : (m ^ 7 - 14 * m ^ 5 + 56 * m ^ 3) ^ 2 = u ^ 3 * (u ^ 2 - 14 * u + 56) ^ 2 := by
        simp only [u]; ring
      linarith
    have ha72_sq : (a ^ (7 / 2 : ℝ)) ^ 2 = (m ^ 2 - 4) ^ 7 := by
      rw [← rpow_natCast, ← rpow_mul ha_pos.le, ha_eq]; norm_num
    have hnn1 : 0 ≤ m ^ 7 - 14 * m ^ 5 + 56 * m ^ 3 := by
      have : 0 ≤ m ^ 3 := by positivity
      have : 0 ≤ (m ^ 2 - 14) * m ^ 2 + 56 := by nlinarith
      nlinarith [show m ^ 7 - 14 * m ^ 5 + 56 * m ^ 3 = m ^ 3 * ((m ^ 2 - 14) * m ^ 2 + 56) by ring]
    have hnn2 : 0 ≤ a ^ (7 / 2 : ℝ) := rpow_nonneg ha_pos.le _
    nlinarith [sq_nonneg (a ^ (7 / 2 : ℝ) - (m ^ 7 - 14 * m ^ 5 + 56 * m ^ 3))]
  have h52_low : m ^ 5 - 10 * m ^ 3 ≤ a ^ (5 / 2 : ℝ) := by
    have h1 : (m ^ 5 - 10 * m ^ 3) ^ 2 ≤ (m ^ 2 - 4) ^ 5 := by
      set u : ℝ := m ^ 2
      have hu36 : 36 ≤ u := by simp only [u]; nlinarith
      have hdiff : (u - 4) ^ 5 - u ^ 3 * (u - 10) ^ 2 =
          60 * u ^ 2 * (u - 11) + 20 * u ^ 2 + 1280 * u - 1024 := by ring
      have hpos_d : 0 ≤ (u - 4) ^ 5 - u ^ 3 * (u - 10) ^ 2 := by
        rw [hdiff]; nlinarith [sq_nonneg u]
      have hlhs : (m ^ 5 - 10 * m ^ 3) ^ 2 = u ^ 3 * (u - 10) ^ 2 := by simp only [u]; ring
      linarith
    have ha52_sq : (a ^ (5 / 2 : ℝ)) ^ 2 = (m ^ 2 - 4) ^ 5 := by
      rw [← rpow_natCast, ← rpow_mul ha_pos.le, ha_eq]; norm_num
    have hnn1 : 0 ≤ m ^ 5 - 10 * m ^ 3 := by
      have hrew : m ^ 5 - 10 * m ^ 3 = m ^ 3 * (m ^ 2 - 10) := by ring
      rw [hrew]; exact mul_nonneg (by positivity) (by nlinarith)
    have hnn2 : 0 ≤ a ^ (5 / 2 : ℝ) := rpow_nonneg ha_pos.le _
    nlinarith [sq_nonneg (a ^ (5 / 2 : ℝ) - (m ^ 5 - 10 * m ^ 3))]
  have hexp_sub : (7 / 2 : ℝ) - 1 = 5 / 2 := by norm_num
  rw [hexp_sub] at htan
  have hslope_diff :
      (42 * (m ^ 5 - 5 * m ^ 3 + 4 * m) - 42 * a ^ (5 / 2 : ℝ)) * (Λ - a) ≤
      (42 * (5 * m ^ 3 + 4 * m)) * (2 * m + 1) := by
    have h1 : 42 * (m ^ 5 - 5 * m ^ 3 + 4 * m) - 42 * a ^ (5 / 2 : ℝ) ≤
        42 * (5 * m ^ 3 + 4 * m) := by linarith
    have h2 : 0 ≤ Λ - a := sub_nonneg.mpr hlo
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    have h4 : 0 ≤ 42 * (5 * m ^ 3 + 4 * m) := by positivity
    have h5 := mul_le_mul_of_nonneg_left hstep_le h4
    exact h3.trans h5
  have hpoly_pos : 0 ≤ 35 * m ^ 6 - 105 * m ^ 5 - 595 * m ^ 4 + 399 * m ^ 3 - 196 * m ^ 2 - 156 * m := by
    have hrew : 35 * m ^ 6 - 105 * m ^ 5 - 595 * m ^ 4 + 399 * m ^ 3 - 196 * m ^ 2 - 156 * m =
        35 * m ^ 4 * ((m - 6) * (m + 3) + 1) + m * (399 * m ^ 2 - 196 * m - 156) := by ring
    rw [hrew]
    have h1 : 0 ≤ 35 * m ^ 4 * ((m - 6) * (m + 3) + 1) := by
      have : 0 ≤ m ^ 4 := by positivity
      have : 0 ≤ (m - 6) * (m + 3) + 1 := by nlinarith
      nlinarith
    have h2 : 0 ≤ m * (399 * m ^ 2 - 196 * m - 156) := by
      have : 0 ≤ 399 * m ^ 2 - 196 * m - 156 := by nlinarith
      nlinarith
    linarith
  linarith

private lemma hemi_R1_d5_large {Λ : ℝ} (hgt32 : 32 < Λ) :
    5040 * hemiRiesz 5 1 Λ ≤ 12 * Λ ^ (7 / 2 : ℝ) := by
  have hΛ : 0 ≤ Λ := by linarith
  set N : ℕ := ⌊Λ⌋₊
  have hN32 : 32 ≤ N := Nat.le_floor hgt32.le
  let S := (Finset.range (N + 2)).filter fun j => hemiEig 5 j ≤ N
  have h4_mem : 4 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
    unfold hemiEig; omega⟩
  set l : ℕ := S.max' ⟨4, h4_mem⟩
  have hl4 : 4 ≤ l := Finset.le_max' S 4 h4_mem
  have hl_eig : hemiEig 5 l ≤ N := (Finset.mem_filter.mp (Finset.max'_mem S ⟨4, h4_mem⟩)).2
  have hl_next : N < hemiEig 5 (l + 1) := by
    by_contra hle; push Not at hle
    have hlt_r : l + 1 < N + 2 := by
      have hsq := le_trans (hemiEig_ge_sq (by norm_num : 1 ≤ 5)) hle
      nlinarith
    have := Finset.le_max' S (l + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_r, hle⟩)
    omega
  have hlo : (hemiEig 5 l : ℝ) ≤ Λ := le_trans (by exact_mod_cast hl_eig) (Nat.floor_le hΛ)
  have hhi : Λ ≤ (hemiEig 5 (l + 1) : ℝ) := by
    have h1 : (N : ℝ) + 1 ≤ (hemiEig 5 (l + 1) : ℝ) := by exact_mod_cast hl_next
    linarith [Nat.lt_floor_add_one Λ]
  rw [hemiRiesz_one_linear_between (by norm_num) hlo hhi, mul_add, hemiRiesz_one_d5_node l]
  set m : ℝ := (l : ℝ) + 2
  have hm6 : 6 ≤ m := by
    have : (4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl4
    simp only [m]; linarith
  set a : ℝ := (hemiEig 5 l : ℝ)
  have ha_eq : a = m ^ 2 - 4 := by simp only [a, m, hemiEig]; push_cast; ring
  have hstep_le : Λ - a ≤ 2 * m + 1 := by
    have hnext_eq : (hemiEig 5 (l + 1) : ℝ) = (m + 1) ^ 2 - 4 := by
      simp only [m, hemiEig]; push_cast; ring
    linarith
  have hchoose : 5040 * (Nat.choose (l + 5 - 1) 5 : ℝ) = 42 * (m ^ 5 - 5 * m ^ 3 + 4 * m) := by
    have h1 := choose_mul_factorial_eq_prod 5 l
    have hsub : l + 5 - 1 = l + 4 := by omega
    rw [hsub] at h1 ⊢
    have hprod : ∏ i ∈ Finset.range 5, (l + i) = l * (l + 1) * (l + 2) * (l + 3) * (l + 4) := by
      simp [Finset.prod_range_succ]
    rw [hprod] at h1
    have hfac : Nat.factorial 5 = 120 := by decide
    rw [hfac] at h1
    have hcast : (Nat.choose (l + 4) 5 : ℝ) * 120 =
        (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2) * ((l : ℝ) + 3) * ((l : ℝ) + 4) := by
      exact_mod_cast h1
    simp only [m]; linarith
  rw [← mul_assoc, hchoose]
  exact hemi_R1_d5_step hm6 ha_eq hlo hstep_le

/-- **Exact analytic proof of `R_1(S^5_+) ≤ R_1^{cl}(S^5_+)` for ALL `Λ ≥ 0`**! -/
theorem hemi_R1_d5 :
    ∀ Λ : ℝ, 0 ≤ Λ → hemiRiesz 5 1 Λ ≤ rieszCl (5 : ℝ) (hemisphereVol 5) 1 1 Λ := by
  intro Λ hΛ
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, rieszCl_hemisphere_one_eq]
  have hcl_eq : 5040 * (2 / ((((5 : ℕ) : ℝ) + 2) * (Nat.factorial 5 : ℝ)) * Λ ^ (1 + ((5 : ℕ) : ℝ) / 2)) =
      12 * Λ ^ (7 / 2 : ℝ) := by
    have hf : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [hf]; norm_num; ring
  suffices h5040 : 5040 * hemiRiesz 5 1 Λ ≤ 12 * Λ ^ (7 / 2 : ℝ) by linarith [hcl_eq]
  by_cases hlt5 : Λ < 5
  · have h0 : hemiRiesz 5 1 Λ = 0 := by
      rw [hemiRiesz_eq_sum_of_ge (by norm_num) one_pos hΛ (M := 2) (by
        have hfl : ⌊Λ⌋₊ < 5 := (Nat.floor_lt hΛ).mpr hlt5
        exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by change ⌊Λ⌋₊ < 9; omega)))]
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
      have he1 : (hemiEig 5 1 : ℝ) = 5 := by unfold hemiEig; norm_num
      have he2 : (hemiEig 5 2 : ℝ) = 12 := by unfold hemiEig; norm_num
      rw [he1, he2, rpow_one, rpow_one, posPart_eq_zero (by linarith),
        posPart_eq_zero (by linarith), mul_zero, mul_zero, add_zero]
    rw [h0, mul_zero]; positivity
  push Not at hlt5
  by_cases hle32 : Λ ≤ 32
  · exact hemi_R1_d5_small hlt5 hle32
  · exact hemi_R1_d5_large (lt_of_not_ge hle32)

end CurvedTensorPowerPolya
