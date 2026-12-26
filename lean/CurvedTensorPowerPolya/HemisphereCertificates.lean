module

public import CurvedTensorPowerPolya.HemisphereTail

@[expose] public section

/-!
# Pure-Kernel Finite-Energy Certificates for `S^d_+` (`d = 3, 4, 5, 6`)

All finite-energy bounds in this file are certified strictly in Lean's kernel via
`decide` (ZERO `native_decide`, ZERO `sorry`, strictly `[propext, Classical.choice, Quot.sound]`).

1. Fast closed-form multiplicities `mult3..mult6` and `sumUpTo` / `isqrt7`.
2. Linear-time `List.zipWith` exact convolution engine (`addScaledShifted` / `stepConvList`)
   for low-energy exact verification (`d = 4, n = 2` on `[0, 20]`; `d = 5, n = 3` on `[0, 113]`;
   `d = 6, n = 2` shift 3 on `[0, 85]`; half-shifted `d = 6, n = 11` on `[0, 469]`).
3. Monotone coarse-interval verifiers (`checkNatIntervals`, `checkContIntervals`) covering:
   - `d = 3, n = 2` on `[0, 4488]`
   - `d = 4, n = 2` on `[0, 1933]`
   - `d = 5, n = 3` on `[0, 2202]` (using the zero-computation shifted `n = 2` bound)
   - `d = 6, R_6` on `[0, 1150]` (continuous real intervals)
   - `d = 6, n = 2` (shift 3) on `[0, 2198]`
   - `d = 6, n = 11` on `[0, 5617]` (parameterized by `N_10(u) ≤ W_10(u + 3)`).
-/

namespace CurvedTensorPowerPolya

open Real Finset

set_option maxRecDepth 8192

/-! ### Part 1: Fast Kernel Multiplicity Formulas and Bounded Sums -/

def mult3 (l : ℕ) : ℕ := l * (l + 1) / 2
def mult4 (l : ℕ) : ℕ := l * (l + 1) * (l + 2) / 6
def mult5 (l : ℕ) : ℕ := l * (l + 1) * (l + 2) * (l + 3) / 24
def mult6 (l : ℕ) : ℕ := l * (l + 1) * (l + 2) * (l + 3) * (l + 4) / 120

theorem mult3_eq (l : ℕ) : mult3 l = hemiMult 3 l := by
  unfold mult3 hemiMult
  have h := choose_mul_factorial_eq_prod 2 l
  have hsub : l + 2 - 1 = l + 1 := by omega
  have hsub2 : l + 3 - 2 = l + 1 := by omega
  have hfac : Nat.factorial 2 = 2 := by decide
  have hprod : ∏ i ∈ Finset.range 2, (l + i) = l * (l + 1) := by
    simp [Finset.prod_range_succ]
  rw [hsub, hfac, hprod] at h
  rw [hsub2, ← h, Nat.mul_div_cancel _ (by omega)]

theorem mult4_eq (l : ℕ) : mult4 l = hemiMult 4 l := by
  unfold mult4 hemiMult
  have h := choose_mul_factorial_eq_prod 3 l
  have hsub : l + 3 - 1 = l + 2 := by omega
  have hsub2 : l + 4 - 2 = l + 2 := by omega
  have hfac : Nat.factorial 3 = 6 := by decide
  have hprod : ∏ i ∈ Finset.range 3, (l + i) = l * (l + 1) * (l + 2) := by
    simp [Finset.prod_range_succ]
  rw [hsub, hfac, hprod] at h
  rw [hsub2, ← h, Nat.mul_div_cancel _ (by omega)]

theorem mult5_eq (l : ℕ) : mult5 l = hemiMult 5 l := by
  unfold mult5 hemiMult
  have h := choose_mul_factorial_eq_prod 4 l
  have hsub : l + 4 - 1 = l + 3 := by omega
  have hsub2 : l + 5 - 2 = l + 3 := by omega
  have hfac : Nat.factorial 4 = 24 := by decide
  have hprod : ∏ i ∈ Finset.range 4, (l + i) = l * (l + 1) * (l + 2) * (l + 3) := by
    simp [Finset.prod_range_succ]
  rw [hsub, hfac, hprod] at h
  rw [hsub2, ← h, Nat.mul_div_cancel _ (by omega)]

theorem mult6_eq (l : ℕ) : mult6 l = hemiMult 6 l := by
  unfold mult6 hemiMult
  have h := choose_mul_factorial_eq_prod 5 l
  have hsub : l + 5 - 1 = l + 4 := by omega
  have hsub2 : l + 6 - 2 = l + 4 := by omega
  have hfac : Nat.factorial 5 = 120 := by decide
  have hprod : ∏ i ∈ Finset.range 5, (l + i) = l * (l + 1) * (l + 2) * (l + 3) * (l + 4) := by
    simp [Finset.prod_range_succ]
  rw [hsub, hfac, hprod] at h
  rw [hsub2, ← h, Nat.mul_div_cancel _ (by omega)]

/-- Kernel-friendly sum `∑_{l=1}^M f l`. -/
def sumUpTo : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => sumUpTo k f + f (k + 1)

theorem sumUpTo_eq_finset (M : ℕ) (f : ℕ → ℕ) :
    sumUpTo M f = ∑ l ∈ Finset.Icc 1 M, f l := by
  induction M with
  | zero => simp [sumUpTo]
  | succ k ih =>
    rw [sumUpTo, ih, show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp), add_comm]

theorem hemiCountNat_eq_zero_of_lt {d n L : ℕ} (hd : 1 ≤ d) (hL : L < n * d) :
    hemiCountNat d n L = 0 := by
  induction n generalizing L with
  | zero => omega
  | succ k ih =>
    rw [hemiCountNat_succ_eq_sum_sqrt hd]
    refine Finset.sum_eq_zero fun l hl => ?_
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    split_ifs with hle
    · have he1 : d ≤ hemiEig d l :=
        le_trans (by unfold hemiEig; omega : d ≤ hemiEig d 1) ((hemiEig_strictMono hd).monotone hl1)
      have hsub : L - hemiEig d l < k * d := by
        have : (k + 1) * d = k * d + d := by ring
        omega
      rw [ih hsub, mul_zero]
    · rfl

/-! ### Part 2: 7-Step Binary-Search Integer Square Root (for `d = 3, n = 2`) -/

def isqrtStep (u : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let mid := (p.1 + p.2 + 1) / 2
  if mid * mid ≤ u then (mid, p.2) else (p.1, mid - 1)

def isqrtIter : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, p => p
  | k + 1, u, p => isqrtIter k u (isqrtStep u p)

def isqrt7 (u : ℕ) : ℕ := (isqrtIter 7 u (0, 127)).1

private lemma isqrtStep_inv {u lo hi k : ℕ}
    (hlo : lo * lo ≤ u) (hhi : u < (hi + 1) * (hi + 1))
    (hle : lo ≤ hi) (hgap : hi - lo < 2 ^ (k + 1)) :
    let q := isqrtStep u (lo, hi)
    q.1 * q.1 ≤ u ∧ u < (q.2 + 1) * (q.2 + 1) ∧ q.1 ≤ q.2 ∧ q.2 - q.1 < 2 ^ k := by
  unfold isqrtStep
  dsimp only
  set mid := (lo + hi + 1) / 2
  have hmid_ge : lo ≤ mid := by omega
  have hmid_le : mid ≤ hi := by omega
  have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  split_ifs with h
  · refine ⟨h, hhi, hmid_le, ?_⟩
    omega
  · push Not at h
    have hmid_pos : 1 ≤ mid := by
      by_contra hm0; push Not at hm0
      have : mid = 0 := by omega
      rw [this] at h; omega
    refine ⟨hlo, ?_, ?_, ?_⟩
    · have : mid - 1 + 1 = mid := by omega
      rw [this]; exact h
    · by_contra hlt; push Not at hlt
      have heq : mid = lo := by omega
      rw [heq] at h; omega
    · omega

private lemma isqrtIter_inv {u lo hi k : ℕ}
    (hlo : lo * lo ≤ u) (hhi : u < (hi + 1) * (hi + 1))
    (hle : lo ≤ hi) (hgap : hi - lo < 2 ^ k) :
    let q := isqrtIter k u (lo, hi)
    q.1 * q.1 ≤ u ∧ u < (q.2 + 1) * (q.2 + 1) ∧ q.1 = q.2 := by
  induction k generalizing lo hi with
  | zero =>
    simp only [isqrtIter]
    refine ⟨hlo, hhi, by omega⟩
  | succ k ih =>
    simp only [isqrtIter]
    have hstep := isqrtStep_inv hlo hhi hle hgap
    exact ih hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2

theorem isqrt7_spec {u : ℕ} (hu : u < 16384) :
    isqrt7 u * isqrt7 u ≤ u ∧ u < (isqrt7 u + 1) * (isqrt7 u + 1) := by
  have h := isqrtIter_inv (u := u) (lo := 0) (hi := 127) (k := 7)
    (by omega) (by omega) (by omega) (by decide)
  unfold isqrt7
  refine ⟨h.1, ?_⟩
  rw [h.2.2]; exact h.2.1

def count3_1 (u : ℕ) : ℕ :=
  let m := isqrt7 (u + 1)
  (m - 1) * m * (m + 1) / 6

theorem count3_1_eq {u : ℕ} (hu : u < 16383) :
    count3_1 u = hemiCountNat 3 1 u := by
  unfold count3_1
  dsimp only
  set m := isqrt7 (u + 1) with hm_def
  have hm := isqrt7_spec (u := u + 1) (by omega)
  rw [← hm_def] at hm
  have hm1 : 1 ≤ m := by
    by_contra h0; push Not at h0
    have : m = 0 := by omega
    rw [this] at hm; omega
  set l := m - 1
  have hml : m = l + 1 := by omega
  have hlo : hemiEig 3 l ≤ u := by
    unfold hemiEig
    have h1 : l * (l + 3 - 1) + 1 = m * m := by
      have : l + 3 - 1 = l + 2 := by omega
      rw [this, hml]; ring
    omega
  have hhi : u < hemiEig 3 (l + 1) := by
    unfold hemiEig
    have h1 : (l + 1) * (l + 1 + 3 - 1) + 1 = (m + 1) * (m + 1) := by
      have : l + 1 + 3 - 1 = l + 3 := by omega
      rw [this, hml]; ring
    omega
  have hcount_eq : hemiCountNat 3 1 u = hemiCountNat 3 1 (hemiEig 3 l) := by
    apply le_antisymm
    · rw [hemiCountNat_succ_eq_sum_of_ge (by omega : 1 ≤ 3) (M := max l (Nat.sqrt u)) (le_max_right _ _),
        hemiCountNat_succ_eq_sum_of_ge (by omega : 1 ≤ 3) (M := max l (Nat.sqrt u))
          (le_trans (Nat.sqrt_le_sqrt hlo) (le_max_right _ _))]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with h1 h2
      · simp [hemiCountNat]
      · exfalso
        have hj_gt : l < j := by
          by_contra hle; push Not at hle
          exact h2 ((hemiEig_strictMono (by omega : 1 ≤ 3)).monotone hle)
        have hge : hemiEig 3 (l + 1) ≤ hemiEig 3 j :=
          (hemiEig_strictMono (by omega : 1 ≤ 3)).monotone (by omega)
        omega
      · exact Nat.zero_le _
      · exact le_rfl
    · exact hemiCountNat_mono (by omega : 1 ≤ 3) 1 hlo
  rw [hcount_eq, hemiCountNat_one_at_eig (by omega : 1 ≤ 3)]
  have hch := choose_mul_factorial_eq_prod 3 l
  have hsub : l + 3 - 1 = l + 2 := by omega
  have hfac : Nat.factorial 3 = 6 := by decide
  have hprod : ∏ i ∈ Finset.range 3, (l + i) = l * (l + 1) * (l + 2) := by
    simp [Finset.prod_range_succ]
  rw [hsub, hfac, hprod] at hch
  have hml' : (m - 1) * m * (m + 1) = l * (l + 1) * (l + 2) := by rw [hml]; simp
  rw [hml', hsub, ← hch, Nat.mul_div_cancel _ (by omega)]

/-! ### Part 3: Linear-Time Exact Convolution Engine (`List.zipWith`) -/

def addScaledShifted (shift mult : ℕ) (prev acc : List ℕ) : List ℕ :=
  List.zipWith (· + ·) acc (List.replicate shift 0 ++ prev.map (mult * ·))

private lemma length_addScaledShifted {shift mult : ℕ} {prev acc : List ℕ}
    (hlen : acc.length ≤ prev.length) :
    (addScaledShifted shift mult prev acc).length = acc.length := by
  unfold addScaledShifted
  rw [List.length_zipWith, List.length_append, List.length_replicate, List.length_map]
  omega

private lemma getD_addScaledShifted {shift mult k : ℕ} {prev acc : List ℕ}
    (hk : k < acc.length) (hlen : acc.length ≤ prev.length) :
    (addScaledShifted shift mult prev acc).getD k 0 =
      acc.getD k 0 + (if shift ≤ k then mult * prev.getD (k - shift) 0 else 0) := by
  unfold addScaledShifted
  set rhs := List.replicate shift 0 ++ prev.map (mult * ·)
  have hrhs_len : acc.length ≤ rhs.length := by
    simp only [rhs, List.length_append, List.length_replicate, List.length_map]; omega
  have hkl : k < (List.zipWith (· + ·) acc rhs).length := by
    rw [List.length_zipWith]; omega
  rw [List.getD_eq_getElem _ _ hkl, List.getElem_zipWith,
    ← List.getD_eq_getElem acc 0 hk]
  congr 1
  simp only [rhs]
  by_cases hsk : shift ≤ k
  · simp only [hsk, ↓reduceIte]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate]
    rw [List.getElem_map, ← List.getD_eq_getElem prev 0 (by omega)]
  · simp only [hsk, ↓reduceIte]
    rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]

def stepConvList (pairs : List (ℕ × ℕ)) (K : ℕ) (prev : List ℕ) : List ℕ :=
  pairs.foldl (fun acc p => addScaledShifted p.1 p.2 prev acc) (List.replicate (K + 1) 0)

private lemma length_foldl_addScaledShifted (pairs : List (ℕ × ℕ)) {prev acc : List ℕ}
    (hlen : acc.length ≤ prev.length) :
    (pairs.foldl (fun a p => addScaledShifted p.1 p.2 prev a) acc).length = acc.length := by
  induction pairs generalizing acc with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have h1 := length_addScaledShifted (shift := p.1) (mult := p.2) hlen
    rw [ih (by omega), h1]

private lemma getD_foldl_addScaledShifted (pairs : List (ℕ × ℕ)) {k : ℕ} {prev acc : List ℕ}
    (hk : k < acc.length) (hlen : acc.length ≤ prev.length) :
    (pairs.foldl (fun a p => addScaledShifted p.1 p.2 prev a) acc).getD k 0 =
      acc.getD k 0 + (pairs.map (fun p => if p.1 ≤ k then p.2 * prev.getD (k - p.1) 0 else 0)).sum := by
  induction pairs generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have h1 := length_addScaledShifted (shift := p.1) (mult := p.2) hlen
    rw [ih (by omega) (by omega), getD_addScaledShifted hk hlen]
    omega

theorem length_stepConvList (pairs : List (ℕ × ℕ)) {K : ℕ} {prev : List ℕ}
    (hlen : prev.length = K + 1) :
    (stepConvList pairs K prev).length = K + 1 := by
  unfold stepConvList
  rw [length_foldl_addScaledShifted pairs (by simp [hlen]), List.length_replicate]

theorem getD_stepConvList (pairs : List (ℕ × ℕ)) {K k : ℕ} {prev : List ℕ}
    (hk : k ≤ K) (hlen : prev.length = K + 1) :
    (stepConvList pairs K prev).getD k 0 =
      (pairs.map (fun p => if p.1 ≤ k then p.2 * prev.getD (k - p.1) 0 else 0)).sum := by
  unfold stepConvList
  rw [getD_foldl_addScaledShifted pairs (by simp; omega) (by simp [hlen])]
  have h0 : (List.replicate (K + 1) 0).getD k 0 = 0 := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
  rw [h0, zero_add]

theorem list_range_map_sum_eq_Icc (M : ℕ) (f : ℕ → ℕ) :
    ((List.range M).map (fun i => f (i + 1))).sum = ∑ l ∈ Finset.Icc 1 M, f l := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih,
      show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), add_comm]

theorem getD_stepConvList_range (M K k : ℕ) (e m : ℕ → ℕ) {prev : List ℕ}
    (hk : k ≤ K) (hlen : prev.length = K + 1) :
    (stepConvList ((List.range M).map (fun i => (e (i + 1), m (i + 1)))) K prev).getD k 0 =
      ∑ l ∈ Finset.Icc 1 M, if e l ≤ k then m l * prev.getD (k - e l) 0 else 0 := by
  rw [getD_stepConvList _ hk hlen, List.map_map]
  exact list_range_map_sum_eq_Icc M (fun l => if e l ≤ k then m l * prev.getD (k - e l) 0 else 0)

/-- Linear pass verifier checking `f idx x = true` for every element of `xs`. -/
def checkListIndexed (f : ℕ → ℕ → Bool) (idx : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => f idx x && checkListIndexed f (idx + 1) xs

theorem checkListIndexed_sound {f : ℕ → ℕ → Bool} {idx : ℕ} {xs : List ℕ}
    (h : checkListIndexed f idx xs = true) :
    ∀ k < xs.length, f (idx + k) (xs.getD k 0) = true := by
  induction xs generalizing idx with
  | nil => intro k hk; simp at hk
  | cons x xs ih =>
    simp only [checkListIndexed, Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero => simpa using h.1
    | succ j =>
      simp only [List.length_cons] at hk
      have hrec := ih h.2 j (by omega)
      have hidx : idx + (j + 1) = idx + 1 + j := by omega
      rw [hidx]
      simpa using hrec

/-! ### Part 4: Monotone Coarse-Interval Verifiers -/

def checkNatIntervals (p : ℕ → ℕ → Bool) (lo : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], hi => decide (hi < lo)
  | (a, b) :: rest, hi =>
      decide (a ≤ lo ∧ lo ≤ b) && p a b && checkNatIntervals p (b + 1) rest hi

theorem checkNatIntervals_sound {p : ℕ → ℕ → Bool} {lo hi : ℕ} {ivs : List (ℕ × ℕ)}
    (h : checkNatIntervals p lo ivs hi = true) :
    ∀ N : ℕ, lo ≤ N → N ≤ hi → ∃ a b : ℕ, a ≤ N ∧ N ≤ b ∧ p a b = true := by
  induction ivs generalizing lo with
  | nil =>
    simp only [checkNatIntervals, decide_eq_true_eq] at h
    intro N hlo hhi; omega
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [checkNatIntervals, Bool.and_eq_true, decide_eq_true_eq] at h
    intro N hlo hhi
    by_cases hNb : N ≤ b
    · exact ⟨a, b, le_trans h.1.1.1 hlo, hNb, h.1.2⟩
    · exact ih h.2 N (by omega) hhi

def checkContIntervals (p : ℕ → ℕ → Bool) (lo : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => false
  | [(a, b)], hi => decide (a ≤ lo ∧ hi ≤ b) && p a b
  | (a, b) :: rest, hi =>
      decide (a ≤ lo ∧ lo < b) && p a b && checkContIntervals p b rest hi

theorem checkContIntervals_sound {p : ℕ → ℕ → Bool} {lo hi : ℕ} {ivs : List (ℕ × ℕ)}
    (h : checkContIntervals p lo ivs hi = true) :
    ∀ x : ℝ, (lo : ℝ) ≤ x → x ≤ (hi : ℝ) →
      ∃ a b : ℕ, (a : ℝ) ≤ x ∧ x ≤ (b : ℝ) ∧ p a b = true := by
  induction ivs generalizing lo with
  | nil => simp [checkContIntervals] at h
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    cases rest with
    | nil =>
      simp only [checkContIntervals, Bool.and_eq_true, decide_eq_true_eq] at h
      intro x hlo hhi
      exact ⟨a, b, le_trans (by exact_mod_cast h.1.1) hlo,
        le_trans hhi (by exact_mod_cast h.1.2), h.2⟩
    | cons cd rest' =>
      simp only [checkContIntervals, Bool.and_eq_true, decide_eq_true_eq] at h
      intro x hlo hhi
      by_cases hxb : x ≤ (b : ℝ)
      · exact ⟨a, b, le_trans (by exact_mod_cast h.1.1.1) hlo, hxb, h.1.2⟩
      · exact ih h.2 x (le_of_not_ge hxb) hhi

/-! ### Part 5: Exact Weyl Closed Forms for `d = 3, 4, 5, 6` -/

private lemma Gamma_five_halves : Gamma (5 / 2 : ℝ) = 3 * √π / 4 := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
    Gamma_one_half_eq]
  ring

private lemma Gamma_seven_halves : Gamma (7 / 2 : ℝ) = 15 * √π / 8 := by
  rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_five_halves]
  ring

private lemma Gamma_seventeen_halves : Gamma (17 / 2 : ℝ) = 2027025 * √π / 256 := by
  rw [show (17 / 2 : ℝ) = 15 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
    show (15 / 2 : ℝ) = 13 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
    show (13 / 2 : ℝ) = 11 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
    show (11 / 2 : ℝ) = 9 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
    show (9 / 2 : ℝ) = 7 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
    Gamma_seven_halves]
  ring

theorem hemiWeyl_d3_n2 {Λ : ℝ} (_hΛ : 0 ≤ Λ) :
    hemiWeyl 3 2 Λ = π / 384 * Λ ^ 3 := by
  unfold hemiWeyl
  rw [weyl_hemisphere_eq]
  have h1 : (1 : ℝ) + ((3 : ℕ) : ℝ) / 2 = 5 / 2 := by norm_num
  have h2 : (1 : ℝ) + ((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) / 2 = ((3 : ℕ) : ℝ) + 1 := by norm_num
  have h3 : ((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) / 2 = (3 : ℕ) := by norm_num
  rw [h1, h2, h3, Gamma_five_halves, Gamma_nat_eq_factorial, rpow_natCast]
  have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hf3]
  have hsq : √π ^ 2 = π := sq_sqrt pi_pos.le
  calc (3 * √π / 4 / 6) ^ 2 * Λ ^ 3 / 6
      = 9 * (√π ^ 2) / (16 * 36 * 6) * Λ ^ 3 := by ring
    _ = π / 384 * Λ ^ 3 := by rw [hsq]; ring

theorem hemiWeyl_d4_n1 {Λ : ℝ} (_hΛ : 0 ≤ Λ) :
    hemiWeyl 4 1 Λ = Λ ^ 2 / 24 := by
  rw [hemiWeyl_one_eq]
  have h1 : ((4 : ℕ) : ℝ) / 2 = (2 : ℕ) := by norm_num
  have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h1, rpow_natCast, hf4]

theorem hemiWeyl_d4_n2 {Λ : ℝ} (_hΛ : 0 ≤ Λ) :
    hemiWeyl 4 2 Λ = Λ ^ 4 / 3456 := by
  unfold hemiWeyl
  rw [weyl_hemisphere_eq]
  have h1 : (1 : ℝ) + ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) + 1 := by norm_num
  have h2 : (1 : ℝ) + ((2 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) / 2 = ((4 : ℕ) : ℝ) + 1 := by norm_num
  have h3 : ((2 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) / 2 = (4 : ℕ) := by norm_num
  rw [h1, h2, h3, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial, rpow_natCast]
  have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
  have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf2, hf4]; ring

theorem hemiWeyl_d5_n2 {Λ : ℝ} (_hΛ : 0 ≤ Λ) :
    hemiWeyl 5 2 Λ = π / 491520 * Λ ^ 5 := by
  unfold hemiWeyl
  rw [weyl_hemisphere_eq]
  have h1 : (1 : ℝ) + ((5 : ℕ) : ℝ) / 2 = 7 / 2 := by norm_num
  have h2 : (1 : ℝ) + ((2 : ℕ) : ℝ) * ((5 : ℕ) : ℝ) / 2 = ((5 : ℕ) : ℝ) + 1 := by norm_num
  have h3 : ((2 : ℕ) : ℝ) * ((5 : ℕ) : ℝ) / 2 = (5 : ℕ) := by norm_num
  rw [h1, h2, h3, Gamma_seven_halves, Gamma_nat_eq_factorial, rpow_natCast]
  have hf5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hf5]
  have hsq : √π ^ 2 = π := sq_sqrt pi_pos.le
  calc (15 * √π / 8 / 120) ^ 2 * Λ ^ 5 / 120
      = 225 * (√π ^ 2) / (64 * 14400 * 120) * Λ ^ 5 := by ring
    _ = π / 491520 * Λ ^ 5 := by rw [hsq]; ring

theorem hemiWeyl_d5_n3 {Λ : ℝ} (_hΛ : 0 ≤ Λ) :
    hemiWeyl 5 3 Λ = π / 2075673600 * Λ ^ (15 / 2 : ℝ) := by
  unfold hemiWeyl
  rw [weyl_hemisphere_eq]
  have h1 : (1 : ℝ) + ((5 : ℕ) : ℝ) / 2 = 7 / 2 := by norm_num
  have h2 : (1 : ℝ) + ((3 : ℕ) : ℝ) * ((5 : ℕ) : ℝ) / 2 = 17 / 2 := by norm_num
  have h3 : ((3 : ℕ) : ℝ) * ((5 : ℕ) : ℝ) / 2 = 15 / 2 := by norm_num
  rw [h1, h2, h3, Gamma_seven_halves, Gamma_seventeen_halves]
  have hf5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hf5]
  have hsq : √π ^ 2 = π := sq_sqrt pi_pos.le
  have hsqrt_ne : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hcube : √π ^ 3 = π * √π := by rw [pow_succ, hsq]
  calc (15 * √π / 8 / 120) ^ 3 * Λ ^ (15 / 2 : ℝ) / (2027025 * √π / 256)
      = (1 / 64) ^ 3 * (√π ^ 3 / √π) * (256 / 2027025) * Λ ^ (15 / 2 : ℝ) := by field_simp; ring
    _ = (1 / 64) ^ 3 * π * (256 / 2027025) * Λ ^ (15 / 2 : ℝ) := by
          rw [hcube, mul_div_cancel_right₀ _ hsqrt_ne]
    _ = π / 2075673600 * Λ ^ (15 / 2 : ℝ) := by ring

theorem hemiWeyl_d6 (n : ℕ) {Λ : ℝ} (_hΛ : 0 ≤ Λ) :
    hemiWeyl 6 n Λ = Λ ^ (3 * n) / ((120 : ℝ) ^ n * (Nat.factorial (3 * n) : ℝ)) := by
  unfold hemiWeyl
  rw [weyl_hemisphere_eq]
  have h1 : (1 : ℝ) + ((6 : ℕ) : ℝ) / 2 = ((3 : ℕ) : ℝ) + 1 := by norm_num
  have h2 : (1 : ℝ) + (n : ℝ) * ((6 : ℕ) : ℝ) / 2 = ((3 * n : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have h3 : (n : ℝ) * ((6 : ℕ) : ℝ) / 2 = ((3 * n : ℕ) : ℝ) := by
    push_cast; ring
  rw [h1, h2, h3, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial, rpow_natCast]
  have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  have hf6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hf3, hf6]
  have hfrac : (6 : ℝ) / 720 = 1 / 120 := by norm_num
  rw [hfrac, one_div, inv_pow]
  field_simp

theorem rieszCl_d6_R6 {Λ : ℝ} (_hΛ : 0 ≤ Λ) :
    rieszCl (6 : ℝ) (hemisphereVol 6) 1 6 Λ = Λ ^ 9 / 60480 := by
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, rieszCl_hemisphere_eq]
  have h2 : (1 : ℝ) + ((6 : ℕ) : ℝ) / 2 = ((3 : ℕ) : ℝ) + 1 := by norm_num
  have h3 : ((6 : ℕ) : ℝ) + 1 + ((6 : ℕ) : ℝ) / 2 = ((9 : ℕ) : ℝ) + 1 := by norm_num
  have h4 : ((6 : ℕ) : ℝ) + ((6 : ℕ) : ℝ) / 2 = ((9 : ℕ) : ℝ) := by norm_num
  rw [h2, h3, h4, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial,
    rpow_natCast]
  have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  have hf6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
  have hf9 : (Nat.factorial 9 : ℝ) = 362880 := by norm_num [Nat.factorial]
  rw [hf3, hf6, hf9]; ring

/-! ### Part 6: Verified Coarse Interval Tables -/

def d3n2Intervals : List (ℕ × ℕ) := [
  (6, 10), (11, 15), (16, 22), (23, 29), (30, 38), (39, 47), (48, 58), (59, 69), (70, 82), (83, 95),
  (96, 110), (111, 125), (126, 142), (143, 159), (160, 178), (179, 197), (198, 218), (219, 241), (242, 262), (263, 286),
  (287, 310), (311, 335), (336, 362), (363, 389), (390, 418), (419, 447), (448, 478), (479, 509), (510, 542), (543, 577),
  (578, 610), (611, 647), (648, 682), (683, 721), (722, 758), (759, 798), (799, 838), (839, 879), (880, 922), (923, 965),
  (966, 1010), (1011, 1057), (1058, 1102), (1103, 1151), (1152, 1199), (1200, 1247), (1248, 1298), (1299, 1349), (1350, 1402), (1403, 1455),
  (1456, 1510), (1511, 1565), (1566, 1622), (1623, 1681), (1682, 1738), (1739, 1799), (1800, 1858), (1859, 1919), (1920, 1982), (1983, 2045),
  (2046, 2110), (2111, 2173), (2174, 2245), (2246, 2311), (2312, 2378), (2379, 2447), (2448, 2518), (2519, 2591), (2592, 2662), (2663, 2737),
  (2738, 2810), (2811, 2885), (2886, 2962), (2963, 3039), (3040, 3118), (3119, 3199), (3200, 3278), (3279, 3359), (3360, 3442), (3443, 3526),
  (3527, 3610), (3611, 3697), (3698, 3782), (3783, 3869), (3870, 3962), (3963, 4047), (4048, 4138), (4139, 4222), (4223, 4319), (4320, 4415),
  (4416, 4488)
]

def d4n2Intervals : List (ℕ × ℕ) := [
  (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30),
  (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (37, 38), (39, 40), (41, 42), (43, 44),
  (45, 46), (47, 48), (49, 50), (51, 52), (53, 54), (55, 56), (57, 58), (59, 61), (62, 64), (65, 67),
  (68, 70), (71, 73), (74, 76), (77, 79), (80, 82), (83, 86), (87, 90), (91, 94), (95, 98), (99, 102),
  (103, 106), (107, 110), (111, 115), (116, 120), (121, 125), (126, 130), (131, 135), (136, 140), (141, 145), (146, 151),
  (152, 157), (158, 163), (164, 169), (170, 175), (176, 181), (182, 188), (189, 195), (196, 202), (203, 209), (210, 216),
  (217, 223), (224, 230), (231, 238), (239, 246), (247, 254), (255, 262), (263, 270), (271, 279), (280, 288), (289, 297),
  (298, 306), (307, 315), (316, 324), (325, 334), (335, 344), (345, 354), (355, 364), (365, 374), (375, 385), (386, 396),
  (397, 407), (408, 418), (419, 429), (430, 440), (441, 452), (453, 464), (465, 476), (477, 488), (489, 500), (501, 513),
  (514, 526), (527, 539), (540, 552), (553, 565), (566, 579), (580, 593), (594, 607), (608, 621), (622, 635), (636, 650),
  (651, 665), (666, 680), (681, 695), (696, 710), (711, 726), (727, 742), (743, 758), (759, 774), (775, 790), (791, 807),
  (808, 824), (825, 841), (842, 858), (859, 875), (876, 893), (894, 911), (912, 929), (930, 947), (948, 965), (966, 984),
  (985, 1003), (1004, 1022), (1023, 1041), (1042, 1060), (1061, 1080), (1081, 1100), (1101, 1120), (1121, 1140), (1141, 1160), (1161, 1181),
  (1182, 1202), (1203, 1223), (1224, 1244), (1245, 1265), (1266, 1287), (1288, 1309), (1310, 1331), (1332, 1353), (1354, 1375), (1376, 1398),
  (1399, 1421), (1422, 1444), (1445, 1467), (1468, 1490), (1491, 1514), (1515, 1538), (1539, 1562), (1563, 1586), (1587, 1611), (1612, 1636),
  (1637, 1661), (1662, 1686), (1687, 1711), (1712, 1737), (1738, 1763), (1764, 1789), (1790, 1815), (1816, 1841), (1842, 1868), (1869, 1895),
  (1896, 1922), (1923, 1933)
]

def d5n3Intervals : List (ℕ × ℕ) := [
  (114, 114), (115, 115), (116, 116), (117, 117), (118, 118), (119, 119), (120, 120), (121, 121), (122, 122), (123, 123),
  (124, 124), (125, 125), (126, 126), (127, 127), (128, 128), (129, 129), (130, 130), (131, 131), (132, 132), (133, 133),
  (134, 134), (135, 135), (136, 136), (137, 137), (138, 138), (139, 139), (140, 140), (141, 141), (142, 142), (143, 143),
  (144, 144), (145, 145), (146, 146), (147, 147), (148, 148), (149, 149), (150, 150), (151, 151), (152, 152), (153, 153),
  (154, 154), (155, 155), (156, 156), (157, 157), (158, 159), (160, 161), (162, 163), (164, 165), (166, 167), (168, 169),
  (170, 171), (172, 173), (174, 175), (176, 177), (178, 179), (180, 181), (182, 183), (184, 185), (186, 187), (188, 189),
  (190, 191), (192, 193), (194, 195), (196, 197), (198, 199), (200, 201), (202, 203), (204, 205), (206, 207), (208, 210),
  (211, 213), (214, 216), (217, 219), (220, 222), (223, 225), (226, 228), (229, 231), (232, 234), (235, 237), (238, 240),
  (241, 243), (244, 246), (247, 249), (250, 252), (253, 255), (256, 258), (259, 261), (262, 264), (265, 268), (269, 272),
  (273, 276), (277, 280), (281, 284), (285, 288), (289, 292), (293, 296), (297, 300), (301, 304), (305, 308), (309, 312),
  (313, 316), (317, 320), (321, 324), (325, 329), (330, 334), (335, 339), (340, 344), (345, 349), (350, 354), (355, 359),
  (360, 364), (365, 369), (370, 374), (375, 379), (380, 384), (385, 389), (390, 394), (395, 400), (401, 406), (407, 412),
  (413, 418), (419, 424), (425, 430), (431, 436), (437, 442), (443, 448), (449, 454), (455, 460), (461, 466), (467, 472),
  (473, 479), (480, 486), (487, 493), (494, 500), (501, 507), (508, 514), (515, 521), (522, 528), (529, 535), (536, 542),
  (543, 549), (550, 557), (558, 565), (566, 573), (574, 581), (582, 589), (590, 597), (598, 605), (606, 613), (614, 621),
  (622, 629), (630, 637), (638, 646), (647, 655), (656, 664), (665, 673), (674, 682), (683, 691), (692, 700), (701, 709),
  (710, 718), (719, 727), (728, 736), (737, 746), (747, 756), (757, 766), (767, 776), (777, 786), (787, 796), (797, 806),
  (807, 816), (817, 826), (827, 836), (837, 847), (848, 858), (859, 869), (870, 880), (881, 891), (892, 902), (903, 913),
  (914, 924), (925, 935), (936, 946), (947, 958), (959, 970), (971, 982), (983, 994), (995, 1006), (1007, 1018), (1019, 1030),
  (1031, 1042), (1043, 1054), (1055, 1067), (1068, 1080), (1081, 1093), (1094, 1106), (1107, 1119), (1120, 1132), (1133, 1145), (1146, 1158),
  (1159, 1171), (1172, 1185), (1186, 1199), (1200, 1213), (1214, 1227), (1228, 1241), (1242, 1255), (1256, 1269), (1270, 1283), (1284, 1297),
  (1298, 1312), (1313, 1327), (1328, 1342), (1343, 1357), (1358, 1372), (1373, 1387), (1388, 1402), (1403, 1417), (1418, 1432), (1433, 1448),
  (1449, 1464), (1465, 1480), (1481, 1496), (1497, 1512), (1513, 1528), (1529, 1544), (1545, 1560), (1561, 1576), (1577, 1593), (1594, 1610),
  (1611, 1627), (1628, 1644), (1645, 1661), (1662, 1678), (1679, 1695), (1696, 1712), (1713, 1729), (1730, 1747), (1748, 1765), (1766, 1783),
  (1784, 1801), (1802, 1819), (1820, 1837), (1838, 1855), (1856, 1873), (1874, 1892), (1893, 1911), (1912, 1930), (1931, 1949), (1950, 1968),
  (1969, 1987), (1988, 2006), (2007, 2025), (2026, 2045), (2046, 2065), (2066, 2085), (2086, 2105), (2106, 2125), (2126, 2145), (2146, 2165),
  (2166, 2185), (2186, 2202)
]

def d6R6Intervals : List (ℕ × ℕ) := [
  (60, 83), (83, 98), (98, 108), (108, 116), (116, 123), (123, 128), (128, 133), (133, 137), (137, 140), (140, 143),
  (143, 146), (146, 149), (149, 151), (151, 153), (153, 155), (155, 157), (157, 159), (159, 161), (161, 163), (163, 165),
  (165, 166), (166, 167), (167, 168), (168, 169), (169, 170), (170, 171), (171, 172), (172, 173), (173, 174), (174, 175),
  (175, 176), (176, 177), (177, 178), (178, 179), (179, 180), (180, 181), (181, 182), (182, 183), (183, 184), (184, 185),
  (185, 186), (186, 187), (187, 188), (188, 189), (189, 190), (190, 191), (191, 192), (192, 193), (193, 194), (194, 195),
  (195, 196), (196, 197), (197, 198), (198, 199), (199, 200), (200, 201), (201, 202), (202, 203), (203, 204), (204, 205),
  (205, 206), (206, 207), (207, 208), (208, 209), (209, 210), (210, 211), (211, 212), (212, 213), (213, 214), (214, 215),
  (215, 217), (217, 219), (219, 221), (221, 223), (223, 225), (225, 227), (227, 229), (229, 231), (231, 233), (233, 235),
  (235, 237), (237, 239), (239, 241), (241, 243), (243, 245), (245, 247), (247, 249), (249, 251), (251, 253), (253, 255),
  (255, 257), (257, 259), (259, 261), (261, 263), (263, 265), (265, 267), (267, 269), (269, 271), (271, 273), (273, 275),
  (275, 277), (277, 280), (280, 283), (283, 286), (286, 289), (289, 292), (292, 295), (295, 298), (298, 301), (301, 304),
  (304, 307), (307, 310), (310, 313), (313, 316), (316, 320), (320, 324), (324, 328), (328, 332), (332, 336), (336, 340),
  (340, 344), (344, 348), (348, 353), (353, 358), (358, 363), (363, 368), (368, 373), (373, 378), (378, 383), (383, 389),
  (389, 395), (395, 401), (401, 407), (407, 413), (413, 419), (419, 426), (426, 433), (433, 440), (440, 447), (447, 455),
  (455, 463), (463, 471), (471, 479), (479, 488), (488, 497), (497, 506), (506, 515), (515, 525), (525, 535), (535, 545),
  (545, 556), (556, 567), (567, 578), (578, 590), (590, 602), (602, 614), (614, 627), (627, 640), (640, 653), (653, 667),
  (667, 681), (681, 696), (696, 711), (711, 726), (726, 742), (742, 758), (758, 775), (775, 792), (792, 810), (810, 828),
  (828, 847), (847, 866), (866, 886), (886, 906), (906, 927), (927, 948), (948, 970), (970, 993), (993, 1016), (1016, 1040),
  (1040, 1064), (1064, 1089), (1089, 1115), (1115, 1141), (1141, 1168), (1168, 1196), (1196, 1224), (1224, 1253), (1253, 1283), (1283, 1313),
  (1313, 1344), (1344, 1376), (1376, 1408), (1408, 1441), (1441, 1475), (1475, 1510), (1510, 1545), (1545, 1581), (1581, 1618), (1618, 1656),
  (1656, 1694), (1694, 1733), (1733, 1773), (1773, 1814), (1814, 1856), (1856, 1899), (1899, 1942), (1942, 1986), (1986, 2031), (2031, 2077),
  (2077, 2124), (2124, 2172), (2172, 2221), (2221, 2270), (2270, 2320), (2320, 2371), (2371, 2423), (2423, 2476), (2476, 2530), (2530, 2585),
  (2585, 2641), (2641, 2698), (2698, 2756), (2756, 2815), (2815, 2875), (2875, 2936), (2936, 2998), (2998, 3061), (3061, 3125), (3125, 3190),
  (3190, 3256), (3256, 3323), (3323, 3391), (3391, 3460), (3460, 3530), (3530, 3601), (3601, 3673), (3673, 3746), (3746, 3820), (3820, 3895),
  (3895, 3971), (3971, 4048), (4048, 4126), (4126, 4205), (4205, 4285), (4285, 4366), (4366, 4448), (4448, 4532), (4532, 4617), (4617, 4703),
  (4703, 4790), (4790, 4878), (4878, 4967), (4967, 5057), (5057, 5148), (5148, 5240), (5240, 5334), (5334, 5429), (5429, 5525), (5525, 5622),
  (5622, 5720), (5720, 5819), (5819, 5919), (5919, 6020), (6020, 6123), (6123, 6227), (6227, 6332), (6332, 6438), (6438, 6545), (6545, 6653),
  (6653, 6763), (6763, 6874), (6874, 6986), (6986, 7099), (7099, 7213), (7213, 7329), (7329, 7446), (7446, 7564), (7564, 7683), (7683, 7803),
  (7803, 7925), (7925, 8048), (8048, 8172), (8172, 8297), (8297, 8423), (8423, 8551), (8551, 8680), (8680, 8810), (8810, 8941), (8941, 9074),
  (9074, 9208), (9208, 9343), (9343, 9479), (9479, 9616), (9616, 9755), (9755, 9895), (9895, 10036), (10036, 10178), (10178, 10322), (10322, 10467),
  (10467, 10613), (10613, 10760), (10760, 10909), (10909, 11059), (11059, 11210), (11210, 11363), (11363, 11500)
]

def d6n2Intervals : List (ℕ × ℕ) := [
  (86, 86), (87, 87), (88, 88), (89, 89), (90, 90), (91, 91), (92, 92), (93, 93), (94, 94), (95, 95),
  (96, 96), (97, 97), (98, 98), (99, 99), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105),
  (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115),
  (116, 116), (117, 117), (118, 119), (120, 121), (122, 123), (124, 125), (126, 127), (128, 129), (130, 131), (132, 133),
  (134, 135), (136, 137), (138, 139), (140, 141), (142, 143), (144, 145), (146, 147), (148, 149), (150, 151), (152, 154),
  (155, 157), (158, 160), (161, 163), (164, 166), (167, 169), (170, 172), (173, 175), (176, 178), (179, 181), (182, 184),
  (185, 187), (188, 190), (191, 194), (195, 198), (199, 202), (203, 206), (207, 210), (211, 214), (215, 218), (219, 222),
  (223, 226), (227, 230), (231, 234), (235, 239), (240, 244), (245, 249), (250, 254), (255, 259), (260, 264), (265, 269),
  (270, 274), (275, 279), (280, 284), (285, 290), (291, 296), (297, 302), (303, 308), (309, 314), (315, 320), (321, 326),
  (327, 332), (333, 339), (340, 346), (347, 353), (354, 360), (361, 367), (368, 374), (375, 381), (382, 388), (389, 396),
  (397, 404), (405, 412), (413, 420), (421, 428), (429, 436), (437, 444), (445, 452), (453, 461), (462, 470), (471, 479),
  (480, 488), (489, 497), (498, 506), (507, 515), (516, 525), (526, 535), (536, 545), (546, 555), (556, 565), (566, 575),
  (576, 585), (586, 596), (597, 607), (608, 618), (619, 629), (630, 640), (641, 651), (652, 663), (664, 675), (676, 687),
  (688, 699), (700, 711), (712, 723), (724, 735), (736, 748), (749, 761), (762, 774), (775, 787), (788, 800), (801, 813),
  (814, 827), (828, 841), (842, 855), (856, 869), (870, 883), (884, 897), (898, 912), (913, 927), (928, 942), (943, 957),
  (958, 972), (973, 987), (988, 1003), (1004, 1019), (1020, 1035), (1036, 1051), (1052, 1067), (1068, 1083), (1084, 1100), (1101, 1117),
  (1118, 1134), (1135, 1151), (1152, 1168), (1169, 1185), (1186, 1203), (1204, 1221), (1222, 1239), (1240, 1257), (1258, 1275), (1276, 1294),
  (1295, 1313), (1314, 1332), (1333, 1351), (1352, 1370), (1371, 1389), (1390, 1409), (1410, 1429), (1430, 1449), (1450, 1469), (1470, 1489),
  (1490, 1510), (1511, 1531), (1532, 1552), (1553, 1573), (1574, 1594), (1595, 1615), (1616, 1637), (1638, 1659), (1660, 1681), (1682, 1703),
  (1704, 1725), (1726, 1748), (1749, 1771), (1772, 1794), (1795, 1817), (1818, 1840), (1841, 1863), (1864, 1887), (1888, 1911), (1912, 1935),
  (1936, 1959), (1960, 1983), (1984, 2008), (2009, 2033), (2034, 2058), (2059, 2083), (2084, 2108), (2109, 2134), (2135, 2160), (2161, 2186),
  (2187, 2198)
]

def d6n11Intervals1 : List (ℕ × ℕ) := [
  (470, 470), (471, 471), (472, 472), (473, 473), (474, 474), (475, 475), (476, 476), (477, 477), (478, 478), (479, 479),
  (480, 480), (481, 481), (482, 482), (483, 483), (484, 484), (485, 485), (486, 486), (487, 487), (488, 488), (489, 489),
  (490, 490), (491, 491), (492, 492), (493, 493), (494, 494), (495, 495), (496, 496), (497, 497), (498, 498), (499, 499),
  (500, 500), (501, 501), (502, 502), (503, 503), (504, 504), (505, 505), (506, 506), (507, 507), (508, 508), (509, 509),
  (510, 510), (511, 511), (512, 512), (513, 513), (514, 514), (515, 515), (516, 516), (517, 517), (518, 518), (519, 519),
  (520, 520), (521, 521), (522, 522), (523, 523), (524, 524), (525, 525), (526, 526), (527, 527), (528, 528), (529, 529),
  (530, 530), (531, 531), (532, 532), (533, 533), (534, 534), (535, 535), (536, 536), (537, 537), (538, 538), (539, 539),
  (540, 540), (541, 541), (542, 542), (543, 543), (544, 544), (545, 545), (546, 546), (547, 547), (548, 548), (549, 549),
  (550, 550), (551, 551), (552, 552), (553, 553), (554, 554), (555, 555), (556, 556), (557, 557), (558, 558), (559, 559),
  (560, 560), (561, 561), (562, 562), (563, 563), (564, 564), (565, 565), (566, 566), (567, 567), (568, 568), (569, 569),
  (570, 570), (571, 571), (572, 572), (573, 573), (574, 574), (575, 575), (576, 576), (577, 577), (578, 578), (579, 579),
  (580, 580), (581, 581), (582, 582), (583, 583), (584, 584), (585, 585), (586, 586), (587, 587), (588, 588), (589, 589),
  (590, 590), (591, 591), (592, 592), (593, 593), (594, 594), (595, 595), (596, 596), (597, 597), (598, 598), (599, 599),
  (600, 600), (601, 601), (602, 602), (603, 603), (604, 604), (605, 605), (606, 606), (607, 607), (608, 608), (609, 609),
  (610, 610), (611, 611), (612, 612), (613, 613), (614, 614), (615, 615), (616, 616), (617, 617), (618, 618), (619, 619),
  (620, 620), (621, 621), (622, 622), (623, 623), (624, 624), (625, 625), (626, 626), (627, 627), (628, 628), (629, 629),
  (630, 630), (631, 631), (632, 632), (633, 633), (634, 634), (635, 635), (636, 636), (637, 637), (638, 638), (639, 639),
  (640, 640), (641, 641), (642, 643), (644, 645), (646, 647), (648, 649), (650, 651), (652, 653), (654, 655), (656, 657),
  (658, 659), (660, 661), (662, 663), (664, 665), (666, 667), (668, 669), (670, 671), (672, 673), (674, 675), (676, 677),
  (678, 679), (680, 681), (682, 683), (684, 685), (686, 687), (688, 689), (690, 691), (692, 693), (694, 695), (696, 697),
  (698, 699), (700, 701), (702, 703), (704, 705), (706, 707), (708, 709), (710, 711), (712, 713), (714, 715), (716, 717),
  (718, 719), (720, 721)
]

def d6n11Intervals2 : List (ℕ × ℕ) := [
  (722, 723), (724, 725), (726, 727), (728, 729), (730, 731), (732, 733), (734, 735), (736, 737), (738, 739), (740, 741),
  (742, 743), (744, 745), (746, 747), (748, 749), (750, 751), (752, 753), (754, 755), (756, 757), (758, 759), (760, 761),
  (762, 763), (764, 765), (766, 767), (768, 769), (770, 771), (772, 773), (774, 775), (776, 777), (778, 779), (780, 781),
  (782, 783), (784, 785), (786, 787), (788, 789), (790, 791), (792, 793), (794, 795), (796, 797), (798, 799), (800, 801),
  (802, 803), (804, 805), (806, 807), (808, 809), (810, 811), (812, 813), (814, 815), (816, 817), (818, 819), (820, 821),
  (822, 823), (824, 825), (826, 827), (828, 829), (830, 831), (832, 833), (834, 835), (836, 838), (839, 841), (842, 844),
  (845, 847), (848, 850), (851, 853), (854, 856), (857, 859), (860, 862), (863, 865), (866, 868), (869, 871), (872, 874),
  (875, 877), (878, 880), (881, 883), (884, 886), (887, 889), (890, 892), (893, 895), (896, 898), (899, 901), (902, 904),
  (905, 907), (908, 910), (911, 913), (914, 916), (917, 919), (920, 922), (923, 925), (926, 928), (929, 931), (932, 934),
  (935, 937), (938, 940), (941, 943), (944, 946), (947, 949), (950, 952), (953, 955), (956, 958), (959, 961), (962, 964),
  (965, 967), (968, 970), (971, 973), (974, 976), (977, 979), (980, 982), (983, 985), (986, 988), (989, 991), (992, 994),
  (995, 997), (998, 1000), (1001, 1003), (1004, 1006), (1007, 1009), (1010, 1012), (1013, 1015), (1016, 1018), (1019, 1021), (1022, 1024),
  (1025, 1027), (1028, 1030), (1031, 1033), (1034, 1036), (1037, 1039), (1040, 1042), (1043, 1045), (1046, 1048), (1049, 1051), (1052, 1054),
  (1055, 1058), (1059, 1062), (1063, 1066), (1067, 1070), (1071, 1074), (1075, 1078), (1079, 1082), (1083, 1086), (1087, 1090), (1091, 1094),
  (1095, 1098), (1099, 1102), (1103, 1106), (1107, 1110), (1111, 1114), (1115, 1118), (1119, 1122), (1123, 1126), (1127, 1130), (1131, 1134),
  (1135, 1138), (1139, 1142), (1143, 1146), (1147, 1150), (1151, 1154), (1155, 1158), (1159, 1162), (1163, 1166), (1167, 1170), (1171, 1174),
  (1175, 1178), (1179, 1182), (1183, 1186), (1187, 1190), (1191, 1194), (1195, 1198), (1199, 1202), (1203, 1206), (1207, 1210), (1211, 1214),
  (1215, 1218), (1219, 1222), (1223, 1226), (1227, 1230), (1231, 1234), (1235, 1238), (1239, 1242), (1243, 1246), (1247, 1250), (1251, 1254),
  (1255, 1258), (1259, 1262), (1263, 1266), (1267, 1270), (1271, 1274), (1275, 1278), (1279, 1282), (1283, 1286), (1287, 1290), (1291, 1294),
  (1295, 1299), (1300, 1304), (1305, 1309), (1310, 1314), (1315, 1319), (1320, 1324), (1325, 1329), (1330, 1334), (1335, 1339), (1340, 1344),
  (1345, 1349), (1350, 1354), (1355, 1359), (1360, 1364), (1365, 1369), (1370, 1374), (1375, 1379), (1380, 1384), (1385, 1389), (1390, 1394),
  (1395, 1399), (1400, 1404), (1405, 1409)
]

def d6n11Intervals3 : List (ℕ × ℕ) := [
  (1410, 1414), (1415, 1419), (1420, 1424), (1425, 1429), (1430, 1434), (1435, 1439), (1440, 1444), (1445, 1449), (1450, 1454), (1455, 1459),
  (1460, 1464), (1465, 1469), (1470, 1474), (1475, 1479), (1480, 1484), (1485, 1489), (1490, 1494), (1495, 1499), (1500, 1504), (1505, 1509),
  (1510, 1514), (1515, 1519), (1520, 1524), (1525, 1529), (1530, 1534), (1535, 1539), (1540, 1544), (1545, 1549), (1550, 1554), (1555, 1559),
  (1560, 1565), (1566, 1571), (1572, 1577), (1578, 1583), (1584, 1589), (1590, 1595), (1596, 1601), (1602, 1607), (1608, 1613), (1614, 1619),
  (1620, 1625), (1626, 1631), (1632, 1637), (1638, 1643), (1644, 1649), (1650, 1655), (1656, 1661), (1662, 1667), (1668, 1673), (1674, 1679),
  (1680, 1685), (1686, 1691), (1692, 1697), (1698, 1703), (1704, 1709), (1710, 1715), (1716, 1721), (1722, 1727), (1728, 1733), (1734, 1739),
  (1740, 1745), (1746, 1751), (1752, 1757), (1758, 1763), (1764, 1769), (1770, 1775), (1776, 1781), (1782, 1787), (1788, 1793), (1794, 1799),
  (1800, 1805), (1806, 1811), (1812, 1817), (1818, 1823), (1824, 1829), (1830, 1835), (1836, 1841), (1842, 1847), (1848, 1854), (1855, 1861),
  (1862, 1868), (1869, 1875), (1876, 1882), (1883, 1889), (1890, 1896), (1897, 1903), (1904, 1910), (1911, 1917), (1918, 1924), (1925, 1931),
  (1932, 1938), (1939, 1945), (1946, 1952), (1953, 1959), (1960, 1966), (1967, 1973), (1974, 1980), (1981, 1987), (1988, 1994), (1995, 2001),
  (2002, 2008), (2009, 2015), (2016, 2022), (2023, 2029), (2030, 2036), (2037, 2043), (2044, 2050), (2051, 2057), (2058, 2064), (2065, 2071),
  (2072, 2078), (2079, 2085), (2086, 2092), (2093, 2099), (2100, 2106), (2107, 2113), (2114, 2120), (2121, 2127), (2128, 2134), (2135, 2141),
  (2142, 2148), (2149, 2155), (2156, 2162), (2163, 2170), (2171, 2178), (2179, 2186), (2187, 2194), (2195, 2202), (2203, 2210), (2211, 2218),
  (2219, 2226), (2227, 2234), (2235, 2242), (2243, 2250), (2251, 2258), (2259, 2266), (2267, 2274), (2275, 2282), (2283, 2290), (2291, 2298),
  (2299, 2306), (2307, 2314), (2315, 2322), (2323, 2330), (2331, 2338), (2339, 2346), (2347, 2354), (2355, 2362), (2363, 2370), (2371, 2378),
  (2379, 2386), (2387, 2394), (2395, 2402), (2403, 2410), (2411, 2418), (2419, 2426), (2427, 2434), (2435, 2442), (2443, 2450), (2451, 2458),
  (2459, 2466), (2467, 2474), (2475, 2482), (2483, 2490), (2491, 2498), (2499, 2507), (2508, 2516), (2517, 2525), (2526, 2534), (2535, 2543),
  (2544, 2552), (2553, 2561), (2562, 2570), (2571, 2579), (2580, 2588), (2589, 2597), (2598, 2606), (2607, 2615), (2616, 2624), (2625, 2633),
  (2634, 2642), (2643, 2651), (2652, 2660), (2661, 2669), (2670, 2678), (2679, 2687), (2688, 2696), (2697, 2705), (2706, 2714), (2715, 2723),
  (2724, 2732), (2733, 2741), (2742, 2750), (2751, 2759), (2760, 2768), (2769, 2777), (2778, 2786), (2787, 2795), (2796, 2804), (2805, 2813),
  (2814, 2822), (2823, 2831), (2832, 2840), (2841, 2849), (2850, 2858), (2859, 2868), (2869, 2878), (2879, 2888), (2889, 2898), (2899, 2908),
  (2909, 2918), (2919, 2928), (2929, 2938)
]

def d6n11Intervals4 : List (ℕ × ℕ) := [
  (2939, 2948), (2949, 2958), (2959, 2968), (2969, 2978), (2979, 2988), (2989, 2998), (2999, 3008), (3009, 3018), (3019, 3028), (3029, 3038),
  (3039, 3048), (3049, 3058), (3059, 3068), (3069, 3078), (3079, 3088), (3089, 3098), (3099, 3108), (3109, 3118), (3119, 3128), (3129, 3138),
  (3139, 3148), (3149, 3158), (3159, 3168), (3169, 3178), (3179, 3188), (3189, 3198), (3199, 3208), (3209, 3218), (3219, 3228), (3229, 3238),
  (3239, 3249), (3250, 3260), (3261, 3271), (3272, 3282), (3283, 3293), (3294, 3304), (3305, 3315), (3316, 3326), (3327, 3337), (3338, 3348),
  (3349, 3359), (3360, 3370), (3371, 3381), (3382, 3392), (3393, 3403), (3404, 3414), (3415, 3425), (3426, 3436), (3437, 3447), (3448, 3458),
  (3459, 3469), (3470, 3480), (3481, 3491), (3492, 3502), (3503, 3513), (3514, 3524), (3525, 3535), (3536, 3546), (3547, 3557), (3558, 3568),
  (3569, 3579), (3580, 3590), (3591, 3601), (3602, 3612), (3613, 3623), (3624, 3634), (3635, 3645), (3646, 3657), (3658, 3669), (3670, 3681),
  (3682, 3693), (3694, 3705), (3706, 3717), (3718, 3729), (3730, 3741), (3742, 3753), (3754, 3765), (3766, 3777), (3778, 3789), (3790, 3801),
  (3802, 3813), (3814, 3825), (3826, 3837), (3838, 3849), (3850, 3861), (3862, 3873), (3874, 3885), (3886, 3897), (3898, 3909), (3910, 3921),
  (3922, 3933), (3934, 3945), (3946, 3957), (3958, 3969), (3970, 3981), (3982, 3993), (3994, 4005), (4006, 4017), (4018, 4029), (4030, 4041),
  (4042, 4053), (4054, 4065), (4066, 4077), (4078, 4090), (4091, 4103), (4104, 4116), (4117, 4129), (4130, 4142), (4143, 4155), (4156, 4168),
  (4169, 4181), (4182, 4194), (4195, 4207), (4208, 4220), (4221, 4233), (4234, 4246), (4247, 4259), (4260, 4272), (4273, 4285), (4286, 4298),
  (4299, 4311), (4312, 4324), (4325, 4337), (4338, 4350), (4351, 4363), (4364, 4376), (4377, 4389), (4390, 4402), (4403, 4415), (4416, 4428),
  (4429, 4441), (4442, 4454), (4455, 4467), (4468, 4480), (4481, 4493), (4494, 4506), (4507, 4519), (4520, 4532), (4533, 4546), (4547, 4560),
  (4561, 4574), (4575, 4588), (4589, 4602), (4603, 4616), (4617, 4630), (4631, 4644), (4645, 4658), (4659, 4672), (4673, 4686), (4687, 4700),
  (4701, 4714), (4715, 4728), (4729, 4742), (4743, 4756), (4757, 4770), (4771, 4784), (4785, 4798), (4799, 4812), (4813, 4826), (4827, 4840),
  (4841, 4854), (4855, 4868), (4869, 4882), (4883, 4896), (4897, 4910), (4911, 4924), (4925, 4938), (4939, 4952), (4953, 4966), (4967, 4980),
  (4981, 4994), (4995, 5008), (5009, 5023), (5024, 5038), (5039, 5053), (5054, 5068), (5069, 5083), (5084, 5098), (5099, 5113), (5114, 5128),
  (5129, 5143), (5144, 5158), (5159, 5173), (5174, 5188), (5189, 5203), (5204, 5218), (5219, 5233), (5234, 5248), (5249, 5263), (5264, 5278),
  (5279, 5293), (5294, 5308), (5309, 5323), (5324, 5338), (5339, 5353), (5354, 5368), (5369, 5383), (5384, 5398), (5399, 5413), (5414, 5428),
  (5429, 5443), (5444, 5458), (5459, 5473), (5474, 5488), (5489, 5503), (5504, 5519), (5520, 5535), (5536, 5551), (5552, 5567), (5568, 5583),
  (5584, 5599), (5600, 5615), (5616, 5617)
]
/-! ### Part 7: Certificate 1 (`d = 3, n = 2` on `[0, 4488]`) -/

def check_d3_n2_interval (A B : ℕ) : Bool :=
  decide (B ≤ 4488) &&
  let s := sumUpTo 68 (fun l =>
    let e := hemiEig 3 l
    if e ≤ B then mult3 l * count3_1 (B - e) else 0)
  decide (384 * 106 * s ≤ 333 * A ^ 3)

theorem cert_d3_n2_ok : checkNatIntervals check_d3_n2_interval 6 d3n2Intervals 4488 = true := by
  decide

theorem hemiCount_d3_n2_finite :
    ∀ Λ : ℝ, 0 ≤ Λ → Λ ≤ 4488 → hemiCount 3 2 Λ ≤ hemiWeyl 3 2 Λ := by
  intro Λ hΛ hΛ_le
  unfold hemiCount
  simp only [not_lt.mpr hΛ, ↓reduceIte]
  rw [hemiWeyl_d3_n2 hΛ]
  set N : ℕ := ⌊Λ⌋₊
  have hN_le : N ≤ 4488 := Nat.floor_le_of_le (by exact_mod_cast hΛ_le)
  have hN_real : (N : ℝ) ≤ Λ := Nat.floor_le hΛ
  by_cases hlt6 : N < 6
  · have h0 : hemiCountNat 3 2 N = 0 := hemiCountNat_eq_zero_of_lt (by omega) (by omega)
    rw [h0, Nat.cast_zero]
    positivity
  · push Not at hlt6
    obtain ⟨A, B, hAN, hNB, hok⟩ := checkNatIntervals_sound cert_d3_n2_ok N hlt6 hN_le
    simp only [check_d3_n2_interval, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hB_le : B ≤ 4488 := hok.1
    have hB_bound := hok.2
    have hmono : hemiCountNat 3 2 N ≤ hemiCountNat 3 2 B := hemiCountNat_mono (by omega) 2 hNB
    have hcount_eq : hemiCountNat 3 2 B =
        sumUpTo 68 (fun l => let e := hemiEig 3 l; if e ≤ B then mult3 l * count3_1 (B - e) else 0) := by
      rw [hemiCountNat_succ_eq_sum_of_ge (by omega : 1 ≤ 3) (M := 68)
        (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by change B < 4761; omega))), sumUpTo_eq_finset]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only
      split_ifs with hle
      · rw [mult3_eq, count3_1_eq (by omega)]
      · rfl
    have hineq : 384 * 106 * hemiCountNat 3 2 N ≤ 333 * A ^ 3 := by
      rw [← hcount_eq] at hB_bound
      exact le_trans (Nat.mul_le_mul_left _ hmono) hB_bound
    have hineq_r : (384 : ℝ) * 106 * (hemiCountNat 3 2 N : ℝ) ≤ 333 * (A : ℝ) ^ 3 := by
      exact_mod_cast hineq
    have hpi : (333 : ℝ) / 106 < π := pi_gt_333_div_106
    have hA_le : (A : ℝ) ≤ Λ := le_trans (by exact_mod_cast hAN) hN_real
    have hA_pow : (A : ℝ) ^ 3 ≤ Λ ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg A) hA_le 3
    have h1 : (hemiCountNat 3 2 N : ℝ) ≤ 333 / 106 / 384 * (A : ℝ) ^ 3 := by linarith
    have h2 : 333 / 106 / 384 * (A : ℝ) ^ 3 ≤ π / 384 * Λ ^ 3 := by
      have hA3_nn : 0 ≤ (A : ℝ) ^ 3 := by positivity
      calc 333 / 106 / 384 * (A : ℝ) ^ 3 ≤ π / 384 * (A : ℝ) ^ 3 := by
            exact mul_le_mul_of_nonneg_right (by linarith) hA3_nn
        _ ≤ π / 384 * Λ ^ 3 := mul_le_mul_of_nonneg_left hA_pow (by positivity)
    exact le_trans h1 h2

/-! ### Part 8: Certificate 2 (`d = 4, n = 2` on `[0, 1933]`) -/

def pairs4_20 : List (ℕ × ℕ) :=
  (List.range 4).map (fun i => (hemiEig 4 (i + 1), mult4 (i + 1)))

def tbl4_2 : List ℕ :=
  stepConvList pairs4_20 20 (stepConvList pairs4_20 20 (List.replicate 21 1))

theorem cert_d4_n2_exact :
    checkListIndexed (fun L c => decide (3456 * c ≤ L ^ 4)) 0 tbl4_2 = true := by
  decide

def check_d4_n2_interval (A B : ℕ) : Bool :=
  decide (B ≤ 1933) &&
  let s := sumUpTo 45 (fun l =>
    let e := hemiEig 4 l
    if e ≤ B then mult4 l * (4 * B + 9 - 4 * e) ^ 2 else 0)
  decide (9 * s ≤ A ^ 4)

theorem cert_d4_n2_ok : checkNatIntervals check_d4_n2_interval 21 d4n2Intervals 1933 = true := by
  decide

private lemma tbl4_2_getD_eq {L : ℕ} (hL : L ≤ 20) :
    tbl4_2.getD L 0 = hemiCountNat 4 2 L := by
  have hstep1 : ∀ u ≤ 20, (stepConvList pairs4_20 20 (List.replicate 21 1)).getD u 0 =
      hemiCountNat 4 1 u := by
    intro u hu
    rw [getD_stepConvList pairs4_20 hu List.length_replicate]
    simp only [pairs4_20, List.map_map, Function.comp_def]
    rw [list_range_map_sum_eq_Icc 4 (fun l =>
      if hemiEig 4 l ≤ u then mult4 l * (List.replicate 21 1).getD (u - hemiEig 4 l) 0 else 0)]
    rw [hemiCountNat_succ_eq_sum_of_ge (by omega : 1 ≤ 4) (M := 4)
      (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by change u < 25; omega)))]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hle
    · rw [mult4_eq, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
      simp [hemiCountNat]
    · rfl
  have hlen1 : (stepConvList pairs4_20 20 (List.replicate 21 1)).length = 21 :=
    length_stepConvList pairs4_20 List.length_replicate
  unfold tbl4_2
  conv_lhs => rw [show stepConvList pairs4_20 20 (stepConvList pairs4_20 20 (List.replicate 21 1)) =
      stepConvList ((List.range 4).map (fun i => (hemiEig 4 (i + 1), mult4 (i + 1)))) 20
        (stepConvList pairs4_20 20 (List.replicate 21 1)) by rfl]
  rw [getD_stepConvList_range 4 20 L (hemiEig 4) mult4 hL hlen1]
  rw [hemiCountNat_succ_eq_sum_of_ge (by omega : 1 ≤ 4) (M := 4)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by change L < 25; omega)))]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hle
  · rw [mult4_eq, hstep1 (L - hemiEig 4 l) (by omega)]
  · rfl

theorem hemiCount_d4_n2_finite :
    ∀ Λ : ℝ, 0 ≤ Λ → Λ ≤ 1933 → hemiCount 4 2 Λ ≤ hemiWeyl 4 2 Λ := by
  intro Λ hΛ hΛ_le
  unfold hemiCount
  simp only [not_lt.mpr hΛ, ↓reduceIte]
  rw [hemiWeyl_d4_n2 hΛ]
  set N : ℕ := ⌊Λ⌋₊
  have hN_le : N ≤ 1933 := Nat.floor_le_of_le (by exact_mod_cast hΛ_le)
  have hN_real : (N : ℝ) ≤ Λ := Nat.floor_le hΛ
  by_cases hle20 : N ≤ 20
  · have hlen : tbl4_2.length = 21 := by
      unfold tbl4_2
      exact length_stepConvList pairs4_20 (length_stepConvList pairs4_20 List.length_replicate)
    have hok := checkListIndexed_sound cert_d4_n2_exact N (by omega)
    simp only [zero_add, decide_eq_true_eq] at hok
    rw [tbl4_2_getD_eq hle20] at hok
    have hok_r : (3456 : ℝ) * (hemiCountNat 4 2 N : ℝ) ≤ (N : ℝ) ^ 4 := by exact_mod_cast hok
    have hN_pow : (N : ℝ) ^ 4 ≤ Λ ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_real 4
    linarith
  · push Not at hle20
    obtain ⟨A, B, hAN, hNB, hok⟩ := checkNatIntervals_sound cert_d4_n2_ok N (by omega) hN_le
    simp only [check_d4_n2_interval, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hB_le : B ≤ 1933 := hok.1
    have hB_bound := hok.2
    have hmono : (hemiCountNat 4 2 N : ℝ) ≤ (hemiCountNat 4 2 B : ℝ) := by
      exact_mod_cast hemiCountNat_mono (by omega : 1 ≤ 4) 2 hNB
    set S_nat := sumUpTo 45 (fun l => let e := hemiEig 4 l; if e ≤ B then mult4 l * (4 * B + 9 - 4 * e) ^ 2 else 0)
    have hconv : (hemiCountNat 4 2 B : ℝ) ≤ (S_nat : ℝ) / 384 := by
      rw [hemiCountNat_succ_eq_sum_of_ge (by omega : 1 ≤ 4) (M := 45)
        (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by change B < 2116; omega))),
        show S_nat = ∑ l ∈ Finset.Icc 1 45, (if hemiEig 4 l ≤ B then mult4 l * (4 * B + 9 - 4 * hemiEig 4 l) ^ 2 else 0) by
          simp only [S_nat, sumUpTo_eq_finset],
        Nat.cast_sum, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun l _ => ?_
      split_ifs with hle
      · rw [mult4_eq, Nat.cast_mul, Nat.cast_mul]
        have h1 := hemiCount_one_le_weyl_shift (d := 4) (by omega)
          (Λ := ((B - hemiEig 4 l : ℕ) : ℝ)) (Nat.cast_nonneg _)
        unfold hemiCount at h1
        simp only [not_lt.mpr (Nat.cast_nonneg _), ↓reduceIte, Nat.floor_natCast] at h1
        rw [hemiWeyl_d4_n1 (by positivity)] at h1
        have hrew : ((((B - hemiEig 4 l : ℕ) : ℝ) + (((4 : ℕ) : ℝ) - 1) ^ 2 / 4) ^ 2 / 24) =
            (((4 * B + 9 - 4 * hemiEig 4 l : ℕ) : ℝ) ^ 2) / 384 := by
          have hcast1 : ((B - hemiEig 4 l : ℕ) : ℝ) = (B : ℝ) - (hemiEig 4 l : ℝ) :=
            Nat.cast_sub hle
          have hcast2 : ((4 * B + 9 - 4 * hemiEig 4 l : ℕ) : ℝ) =
              4 * (B : ℝ) + 9 - 4 * (hemiEig 4 l : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [hcast1, hcast2]; norm_num; ring
        rw [hrew] at h1
        rw [Nat.cast_pow, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      · simp
    have hB_r : (9 : ℝ) * (S_nat : ℝ) ≤ (A : ℝ) ^ 4 := by exact_mod_cast hB_bound
    have hA_pow : (A : ℝ) ^ 4 ≤ Λ ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg A) (le_trans (by exact_mod_cast hAN) hN_real) 4
    linarith

/-! ### Part 9: Certificate 3 (`d = 5, n = 2` shift 4 AND `d = 5, n = 3` on `[0, 2202]`) -/

/-- Zero-computation shifted Polya bound for `(S^5_+)^2`:
`N_2(Λ) ≤ W_2(Λ + 4)` for ALL `Λ ≥ 0`. -/
theorem hemiCount_d5_n2_shift4 :
    ∀ Λ : ℝ, 0 ≤ Λ → hemiCount 5 2 Λ ≤ hemiWeyl 5 2 (Λ + 4) := by
  have h1 : ∀ u : ℝ, 0 ≤ u → hemiCount 5 1 u ≤ hemiWeyl 5 1 (u + 4) := by
    intro u hu
    have h := hemiCount_one_le_weyl_shift (d := 5) (by omega) hu
    have h4 : (((5 : ℕ) : ℝ) - 1) ^ 2 / 4 = 4 := by norm_num
    rwa [h4] at h
  have hR52 : ∀ τ : ℝ, 0 ≤ τ → hemiRiesz 5 (5 / 2 : ℝ) τ ≤
      rieszCl (5 : ℝ) (hemisphereVol 5) 1 (5 / 2 : ℝ) τ :=
    hemiRiesz_lift_pos (d := 5) (γ₁ := 1) (γ₂ := 5 / 2) (by omega) one_pos (by norm_num) hemi_R1_d5
  have hR52' : ∀ τ : ℝ, 0 ≤ τ → hemiRiesz 5 (((1 : ℕ) : ℝ) * ((5 : ℕ) : ℝ) / 2) τ ≤
      rieszCl (((5 : ℕ) : ℝ)) (hemisphereVol 5) 1 (((1 : ℕ) : ℝ) * ((5 : ℕ) : ℝ) / 2) τ := by
    simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hR52
  exact hemi_propagate_shifted (d := 5) (n := 1) (s := 4) (by omega) (by omega) (by norm_num) h1 hR52'

def pairs5_113 : List (ℕ × ℕ) :=
  (List.range 10).map (fun i => (hemiEig 5 (i + 1), mult5 (i + 1)))

def tbl5_3 : List ℕ :=
  stepConvList pairs5_113 113
    (stepConvList pairs5_113 113
      (stepConvList pairs5_113 113 (List.replicate 114 1)))

theorem cert_d5_n3_exact :
    checkListIndexed (fun L c => decide ((106 * 2075673600 * c) ^ 2 ≤ 333 ^ 2 * L ^ 15)) 0 tbl5_3 = true := by
  decide

def check_d5_n3_interval (A B : ℕ) : Bool :=
  decide (B ≤ 2202) &&
  let s := sumUpTo 46 (fun l =>
    let e := hemiEig 5 l
    if e ≤ B then mult5 l * (B + 4 - e) ^ 5 else 0)
  decide ((135135 * s) ^ 2 ≤ 1024 * A ^ 15)

theorem cert_d5_n3_ok : checkNatIntervals check_d5_n3_interval 114 d5n3Intervals 2202 = true := by
  decide

private lemma tbl5_step_eq (n : ℕ) :
    ∀ L ≤ 113, ((stepConvList pairs5_113 113)^[n] (List.replicate 114 1)).getD L 0 =
      hemiCountNat 5 n L := by
  have hlen : ∀ m, ((stepConvList pairs5_113 113)^[m] (List.replicate 114 1)).length = 114 := by
    intro m; induction m with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; exact length_stepConvList pairs5_113 ih
  induction n with
  | zero =>
    intro L hL
    simp only [Function.iterate_zero, id_eq, hemiCountNat]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
  | succ k ih =>
    intro L hL
    rw [Function.iterate_succ_apply']
    have hstep_eq : stepConvList pairs5_113 113 ((stepConvList pairs5_113 113)^[k] (List.replicate 114 1)) =
        stepConvList ((List.range 10).map (fun i => (hemiEig 5 (i + 1), mult5 (i + 1)))) 113
          ((stepConvList pairs5_113 113)^[k] (List.replicate 114 1)) := rfl
    rw [hstep_eq, getD_stepConvList_range 10 113 L (hemiEig 5) mult5 hL (hlen k)]
    rw [hemiCountNat_succ_eq_sum_of_ge (by omega : 1 ≤ 5) (M := 10)
      (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by change L < 121; omega)))]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hle
    · rw [mult5_eq, ih (L - hemiEig 5 l) (by omega)]
    · rfl

theorem hemiCount_d5_n3_finite :
    ∀ Λ : ℝ, 0 ≤ Λ → Λ ≤ 2202 → hemiCount 5 3 Λ ≤ hemiWeyl 5 3 Λ := by
  intro Λ hΛ hΛ_le
  unfold hemiCount
  simp only [not_lt.mpr hΛ, ↓reduceIte]
  rw [hemiWeyl_d5_n3 hΛ]
  set N : ℕ := ⌊Λ⌋₊
  have hN_le : N ≤ 2202 := Nat.floor_le_of_le (by exact_mod_cast hΛ_le)
  have hN_real : (N : ℝ) ≤ Λ := Nat.floor_le hΛ
  by_cases hle113 : N ≤ 113
  · have hlen : tbl5_3.length = 114 := by
      unfold tbl5_3
      exact length_stepConvList pairs5_113 (length_stepConvList pairs5_113
        (length_stepConvList pairs5_113 List.length_replicate))
    have hok := checkListIndexed_sound cert_d5_n3_exact N (by omega)
    simp only [zero_add, decide_eq_true_eq] at hok
    have htbl : tbl5_3.getD N 0 = hemiCountNat 5 3 N := by
      simpa [tbl5_3, Function.iterate_succ_apply'] using tbl5_step_eq 3 N hle113
    rw [htbl] at hok
    have hok_r : ((106 : ℝ) * 2075673600 * (hemiCountNat 5 3 N : ℝ)) ^ 2 ≤
        (333 : ℝ) ^ 2 * (N : ℝ) ^ 15 := by exact_mod_cast hok
    have hN15 : (N : ℝ) ^ 15 ≤ Λ ^ 15 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_real 15
    have hΛ15 : (Λ ^ (15 / 2 : ℝ)) ^ 2 = Λ ^ 15 := by
      rw [← rpow_natCast, ← rpow_mul hΛ]; norm_num
    have hsq : ((106 : ℝ) * 2075673600 * (hemiCountNat 5 3 N : ℝ)) ^ 2 ≤
        (333 * Λ ^ (15 / 2 : ℝ)) ^ 2 := by
      have h1 : (333 * Λ ^ (15 / 2 : ℝ)) ^ 2 = 333 ^ 2 * Λ ^ 15 := by rw [mul_pow, hΛ15]
      rw [h1]; nlinarith
    have hlin : (106 : ℝ) * 2075673600 * (hemiCountNat 5 3 N : ℝ) ≤ 333 * Λ ^ (15 / 2 : ℝ) := by
      have hnn1 : 0 ≤ (106 : ℝ) * 2075673600 * (hemiCountNat 5 3 N : ℝ) := by positivity
      have hnn2 : 0 ≤ 333 * Λ ^ (15 / 2 : ℝ) := by positivity
      nlinarith [sq_nonneg ((106 : ℝ) * 2075673600 * (hemiCountNat 5 3 N : ℝ) - 333 * Λ ^ (15 / 2 : ℝ))]
    have hpi : (333 : ℝ) / 106 < π := pi_gt_333_div_106
    have hpow_nn : 0 ≤ Λ ^ (15 / 2 : ℝ) := rpow_nonneg hΛ _
    have h1 : (hemiCountNat 5 3 N : ℝ) ≤ (333 / 106) / 2075673600 * Λ ^ (15 / 2 : ℝ) := by linarith
    have h2 : (333 / 106) / 2075673600 * Λ ^ (15 / 2 : ℝ) ≤ π / 2075673600 * Λ ^ (15 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hpow_nn
    exact le_trans h1 h2
  · push Not at hle113
    obtain ⟨A, B, hAN, hNB, hok⟩ := checkNatIntervals_sound cert_d5_n3_ok N (by omega) hN_le
    simp only [check_d5_n3_interval, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hB_le : B ≤ 2202 := hok.1
    have hB_bound := hok.2
    have hmono : (hemiCountNat 5 3 N : ℝ) ≤ (hemiCountNat 5 3 B : ℝ) := by
      exact_mod_cast hemiCountNat_mono (by omega : 1 ≤ 5) 3 hNB
    set S_nat := sumUpTo 46 (fun l => let e := hemiEig 5 l; if e ≤ B then mult5 l * (B + 4 - e) ^ 5 else 0)
    have hconv : (hemiCountNat 5 3 B : ℝ) ≤ π / 491520 * (S_nat : ℝ) := by
      rw [hemiCountNat_succ_eq_sum_of_ge (by omega : 1 ≤ 5) (M := 46)
        (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by change B < 2209; omega))),
        show S_nat = ∑ l ∈ Finset.Icc 1 46, (if hemiEig 5 l ≤ B then mult5 l * (B + 4 - hemiEig 5 l) ^ 5 else 0) by
          simp only [S_nat, sumUpTo_eq_finset],
        Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      split_ifs with hle
      · rw [mult5_eq, Nat.cast_mul, Nat.cast_mul]
        have h1 := hemiCount_d5_n2_shift4 ((B - hemiEig 5 l : ℕ) : ℝ) (Nat.cast_nonneg _)
        unfold hemiCount at h1
        simp only [not_lt.mpr (Nat.cast_nonneg _), ↓reduceIte, Nat.floor_natCast] at h1
        rw [hemiWeyl_d5_n2 (by positivity)] at h1
        have hcast : ((B - hemiEig 5 l : ℕ) : ℝ) + 4 = ((B + 4 - hemiEig 5 l : ℕ) : ℝ) := by
          rw [Nat.cast_sub hle, Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast, ← Nat.cast_pow] at h1
        calc (hemiMult 5 l : ℝ) * (hemiCountNat 5 2 (B - hemiEig 5 l) : ℝ)
            ≤ (hemiMult 5 l : ℝ) * (π / 491520 * ((B + 4 - hemiEig 5 l) ^ 5 : ℕ)) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ = π / 491520 * ((hemiMult 5 l : ℝ) * ((B + 4 - hemiEig 5 l) ^ 5 : ℕ)) := by ring
      · simp
    have hB_r : ((135135 : ℝ) * (S_nat : ℝ)) ^ 2 ≤ 1024 * (A : ℝ) ^ 15 := by exact_mod_cast hB_bound
    have hA_le : (A : ℝ) ≤ Λ := le_trans (by exact_mod_cast hAN) hN_real
    have hA15 : (A : ℝ) ^ 15 ≤ Λ ^ 15 := pow_le_pow_left₀ (Nat.cast_nonneg A) hA_le 15
    have hΛ15 : (Λ ^ (15 / 2 : ℝ)) ^ 2 = Λ ^ 15 := by
      rw [← rpow_natCast, ← rpow_mul hΛ]; norm_num
    have hsq : ((135135 : ℝ) * (S_nat : ℝ)) ^ 2 ≤ (32 * Λ ^ (15 / 2 : ℝ)) ^ 2 := by
      have : (32 * Λ ^ (15 / 2 : ℝ)) ^ 2 = 1024 * Λ ^ 15 := by rw [mul_pow, hΛ15]; ring
      rw [this]; nlinarith
    have hlin : (135135 : ℝ) * (S_nat : ℝ) ≤ 32 * Λ ^ (15 / 2 : ℝ) := by
      have hnn1 : 0 ≤ (135135 : ℝ) * (S_nat : ℝ) := by positivity
      have hnn2 : 0 ≤ 32 * Λ ^ (15 / 2 : ℝ) := by positivity
      nlinarith [sq_nonneg ((135135 : ℝ) * (S_nat : ℝ) - 32 * Λ ^ (15 / 2 : ℝ))]
    have hratio : π / 491520 * (S_nat : ℝ) ≤ π / 2075673600 * Λ ^ (15 / 2 : ℝ) := by
      have hpi_nn : 0 ≤ π := pi_pos.le
      have : (S_nat : ℝ) / 491520 ≤ Λ ^ (15 / 2 : ℝ) / 2075673600 := by linarith
      calc π / 491520 * (S_nat : ℝ) = π * ((S_nat : ℝ) / 491520) := by ring
        _ ≤ π * (Λ ^ (15 / 2 : ℝ) / 2075673600) := mul_le_mul_of_nonneg_left this hpi_nn
        _ = π / 2075673600 * Λ ^ (15 / 2 : ℝ) := by ring
    exact le_trans hmono (le_trans hconv hratio)

/-! ### Part 10: Certificate 4 (`d = 6, R_6` on `[0, 1150]`) -/

def check_d6_R6_interval (a b : ℕ) : Bool :=
  decide (b ≤ 11500) &&
  let s := sumUpTo 34 (fun l =>
    let e := 10 * hemiEig 6 l
    if e ≤ b then mult6 l * (b - e) ^ 6 else 0)
  decide (60480000 * s ≤ a ^ 9)

theorem cert_d6_R6_ok : checkContIntervals check_d6_R6_interval 60 d6R6Intervals 11500 = true := by
  decide

theorem hemiRiesz_d6_R6_finite :
    ∀ Λ : ℝ, 0 ≤ Λ → Λ ≤ 1150 → hemiRiesz 6 6 Λ ≤ rieszCl (6 : ℝ) (hemisphereVol 6) 1 6 Λ := by
  intro Λ hΛ hΛ_le
  rw [rieszCl_d6_R6 hΛ]
  by_cases hlt6 : Λ < 6
  · have h0 : hemiRiesz 6 6 Λ = 0 := by
      rw [hemiRiesz_eq_sum_of_ge (by omega : 1 ≤ 6) (by norm_num : (0 : ℝ) < 6) hΛ (M := 2) (by
        have hfl : ⌊Λ⌋₊ < 6 := (Nat.floor_lt hΛ).mpr hlt6
        exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by change ⌊Λ⌋₊ < 9; omega)))]
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
      have he1 : (hemiEig 6 1 : ℝ) = 6 := by unfold hemiEig; norm_num
      have he2 : (hemiEig 6 2 : ℝ) = 14 := by unfold hemiEig; norm_num
      rw [he1, he2, posPart_eq_zero (by linarith), posPart_eq_zero (by linarith),
        zero_rpow (by norm_num)]
      simp only [mul_zero, add_zero]
    rw [h0]; positivity
  · push Not at hlt6
    obtain ⟨a, b, ha_le, hle_b, hok⟩ := checkContIntervals_sound cert_d6_R6_ok (10 * Λ)
      (by norm_num; linarith) (by norm_num; linarith)
    simp only [check_d6_R6_interval, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hb_le : b ≤ 11500 := hok.1
    have hbound := hok.2
    have hM : Nat.sqrt ⌊Λ⌋₊ ≤ 34 := by
      have hfl : ⌊Λ⌋₊ ≤ 1150 := Nat.floor_le_of_le (by exact_mod_cast hΛ_le)
      exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by change ⌊Λ⌋₊ < 1225; omega))
    rw [hemiRiesz_eq_sum_of_ge (by omega : 1 ≤ 6) (by norm_num : (0 : ℝ) < 6) hΛ hM]
    set S_nat := sumUpTo 34 (fun l => let e := 10 * hemiEig 6 l; if e ≤ b then mult6 l * (b - e) ^ 6 else 0)
    have hsum_le : ∑ l ∈ Finset.Icc 1 34, (hemiMult 6 l : ℝ) * posPart (Λ - (hemiEig 6 l : ℝ)) ^ (6 : ℝ) ≤
        (S_nat : ℝ) / 10 ^ 6 := by
      rw [show S_nat = ∑ l ∈ Finset.Icc 1 34,
          (if 10 * hemiEig 6 l ≤ b then mult6 l * (b - 10 * hemiEig 6 l) ^ 6 else 0) by
        simp only [S_nat, sumUpTo_eq_finset], Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun l _ => ?_
      have hexp : (6 : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
      rw [hexp, rpow_natCast]
      split_ifs with hle
      · rw [mult6_eq, Nat.cast_mul, Nat.cast_pow, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hcast : ((b - 10 * hemiEig 6 l : ℕ) : ℝ) = (b : ℝ) - 10 * (hemiEig 6 l : ℝ) := by
          rw [Nat.cast_sub hle]; push_cast; ring
        have hpos_le : posPart (Λ - (hemiEig 6 l : ℝ)) ≤ ((b - 10 * hemiEig 6 l : ℕ) : ℝ) / 10 := by
          rw [hcast]
          unfold posPart
          have h10e : (10 : ℝ) * (hemiEig 6 l : ℝ) ≤ (b : ℝ) := by exact_mod_cast hle
          exact max_le (by linarith) (by linarith)
        calc posPart (Λ - (hemiEig 6 l : ℝ)) ^ 6
            ≤ (((b - 10 * hemiEig 6 l : ℕ) : ℝ) / 10) ^ 6 :=
              pow_le_pow_left₀ (posPart_nonneg _) hpos_le 6
          _ = ((b - 10 * hemiEig 6 l : ℕ) : ℝ) ^ 6 / 10 ^ 6 := div_pow _ _ _
      · push Not at hle
        have hgt : (b : ℝ) < 10 * (hemiEig 6 l : ℝ) := by exact_mod_cast hle
        rw [posPart_eq_zero (by linarith), zero_pow (by norm_num)]
        simp
    have hbound_r : (60480000 : ℝ) * (S_nat : ℝ) ≤ (a : ℝ) ^ 9 := by exact_mod_cast hbound
    have ha_pow : (a : ℝ) ^ 9 ≤ (10 * Λ) ^ 9 := pow_le_pow_left₀ (Nat.cast_nonneg a) ha_le 9
    have h10 : (10 * Λ) ^ 9 = 10 ^ 9 * Λ ^ 9 := mul_pow 10 Λ 9
    linarith

/-! ### Part 11: Certificate 5 (`d = 6, n = 2` shift 3 on `[0, 2198]`) -/

def pairs6_85 : List (ℕ × ℕ) :=
  (List.range 9).map (fun i => (hemiEig 6 (i + 1), mult6 (i + 1)))

def tbl6_2 : List ℕ :=
  stepConvList pairs6_85 85 (stepConvList pairs6_85 85 (List.replicate 86 1))

theorem cert_d6_n2_exact :
    checkListIndexed (fun L c => decide (10368000 * c ≤ (L + 3) ^ 6)) 0 tbl6_2 = true := by
  decide

def check_d6_n2_interval (A B : ℕ) : Bool :=
  decide (B ≤ 2198) &&
  let s := sumUpTo 46 (fun l =>
    let e := hemiEig 6 l
    if e ≤ B then mult6 l * (4 * B + 25 - 4 * e) ^ 3 else 0)
  decide (225 * s ≤ (A + 3) ^ 6)

theorem cert_d6_n2_ok : checkNatIntervals check_d6_n2_interval 86 d6n2Intervals 2198 = true := by
  decide

private lemma tbl6_2_getD_eq {L : ℕ} (hL : L ≤ 85) :
    tbl6_2.getD L 0 = hemiCountNat 6 2 L := by
  have hstep1 : ∀ u ≤ 85, (stepConvList pairs6_85 85 (List.replicate 86 1)).getD u 0 =
      hemiCountNat 6 1 u := by
    intro u hu
    rw [getD_stepConvList pairs6_85 hu List.length_replicate]
    simp only [pairs6_85, List.map_map, Function.comp_def]
    rw [list_range_map_sum_eq_Icc 9 (fun l =>
      if hemiEig 6 l ≤ u then mult6 l * (List.replicate 86 1).getD (u - hemiEig 6 l) 0 else 0)]
    rw [hemiCountNat_succ_eq_sum_of_ge (by omega : 1 ≤ 6) (M := 9)
      (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by change u < 100; omega)))]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hle
    · rw [mult6_eq, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
      simp [hemiCountNat]
    · rfl
  have hlen1 : (stepConvList pairs6_85 85 (List.replicate 86 1)).length = 86 :=
    length_stepConvList pairs6_85 List.length_replicate
  unfold tbl6_2
  conv_lhs => rw [show stepConvList pairs6_85 85 (stepConvList pairs6_85 85 (List.replicate 86 1)) =
      stepConvList ((List.range 9).map (fun i => (hemiEig 6 (i + 1), mult6 (i + 1)))) 85
        (stepConvList pairs6_85 85 (List.replicate 86 1)) by rfl]
  rw [getD_stepConvList_range 9 85 L (hemiEig 6) mult6 hL hlen1]
  rw [hemiCountNat_succ_eq_sum_of_ge (by omega : 1 ≤ 6) (M := 9)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by change L < 100; omega)))]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hle
  · rw [mult6_eq, hstep1 (L - hemiEig 6 l) (by omega)]
  · rfl

theorem hemiCount_d6_n2_shift3_finite :
    ∀ Λ : ℝ, 0 ≤ Λ → Λ ≤ 2198 → hemiCount 6 2 Λ ≤ hemiWeyl 6 2 (Λ + 3) := by
  intro Λ hΛ hΛ_le
  unfold hemiCount
  simp only [not_lt.mpr hΛ, ↓reduceIte]
  rw [hemiWeyl_d6 2 (by linarith)]
  have hden : (120 : ℝ) ^ 2 * (Nat.factorial (3 * 2) : ℝ) = 10368000 := by
    norm_num [Nat.factorial]
  rw [hden]
  set N : ℕ := ⌊Λ⌋₊
  have hN_le : N ≤ 2198 := Nat.floor_le_of_le (by exact_mod_cast hΛ_le)
  have hN_real : (N : ℝ) ≤ Λ := Nat.floor_le hΛ
  by_cases hle85 : N ≤ 85
  · have hlen : tbl6_2.length = 86 := by
      unfold tbl6_2
      exact length_stepConvList pairs6_85 (length_stepConvList pairs6_85 List.length_replicate)
    have hok := checkListIndexed_sound cert_d6_n2_exact N (by omega)
    simp only [zero_add, decide_eq_true_eq] at hok
    rw [tbl6_2_getD_eq hle85] at hok
    have hok_r : (10368000 : ℝ) * (hemiCountNat 6 2 N : ℝ) ≤ ((N : ℝ) + 3) ^ 6 := by
      exact_mod_cast hok
    have hN_pow : ((N : ℝ) + 3) ^ 6 ≤ (Λ + 3) ^ 6 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 6
    linarith
  · push Not at hle85
    obtain ⟨A, B, hAN, hNB, hok⟩ := checkNatIntervals_sound cert_d6_n2_ok N (by omega) hN_le
    simp only [check_d6_n2_interval, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hB_le : B ≤ 2198 := hok.1
    have hB_bound := hok.2
    have hmono : (hemiCountNat 6 2 N : ℝ) ≤ (hemiCountNat 6 2 B : ℝ) := by
      exact_mod_cast hemiCountNat_mono (by omega : 1 ≤ 6) 2 hNB
    set S_nat := sumUpTo 46 (fun l => let e := hemiEig 6 l; if e ≤ B then mult6 l * (4 * B + 25 - 4 * e) ^ 3 else 0)
    have hconv : (hemiCountNat 6 2 B : ℝ) ≤ (S_nat : ℝ) / 46080 := by
      rw [hemiCountNat_succ_eq_sum_of_ge (by omega : 1 ≤ 6) (M := 46)
        (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by change B < 2209; omega))),
        show S_nat = ∑ l ∈ Finset.Icc 1 46, (if hemiEig 6 l ≤ B then mult6 l * (4 * B + 25 - 4 * hemiEig 6 l) ^ 3 else 0) by
          simp only [S_nat, sumUpTo_eq_finset],
        Nat.cast_sum, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun l _ => ?_
      split_ifs with hle
      · rw [mult6_eq, Nat.cast_mul, Nat.cast_mul]
        have h1 := hemiCount_one_le_weyl_shift (d := 6) (by omega)
          (Λ := ((B - hemiEig 6 l : ℕ) : ℝ)) (Nat.cast_nonneg _)
        unfold hemiCount at h1
        simp only [not_lt.mpr (Nat.cast_nonneg _), ↓reduceIte, Nat.floor_natCast] at h1
        rw [hemiWeyl_d6 1 (by positivity)] at h1
        have hden1 : (120 : ℝ) ^ 1 * (Nat.factorial (3 * 1) : ℝ) = 720 := by
          norm_num [Nat.factorial]
        rw [hden1] at h1
        have hrew : ((((B - hemiEig 6 l : ℕ) : ℝ) + (((6 : ℕ) : ℝ) - 1) ^ 2 / 4) ^ 3 / 720) =
            (((4 * B + 25 - 4 * hemiEig 6 l : ℕ) : ℝ) ^ 3) / 46080 := by
          have hcast1 : ((B - hemiEig 6 l : ℕ) : ℝ) = (B : ℝ) - (hemiEig 6 l : ℝ) :=
            Nat.cast_sub hle
          have hcast2 : ((4 * B + 25 - 4 * hemiEig 6 l : ℕ) : ℝ) =
              4 * (B : ℝ) + 25 - 4 * (hemiEig 6 l : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [hcast1, hcast2]; norm_num; ring
        rw [hrew] at h1
        rw [Nat.cast_pow, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      · simp
    have hB_r : (225 : ℝ) * (S_nat : ℝ) ≤ ((A : ℝ) + 3) ^ 6 := by exact_mod_cast hB_bound
    have hA_pow : ((A : ℝ) + 3) ^ 6 ≤ (Λ + 3) ^ 6 :=
      pow_le_pow_left₀ (by positivity) (by linarith [show (A : ℝ) ≤ Λ from le_trans (by exact_mod_cast hAN) hN_real]) 6
    linarith

/-! ### Part 12: Certificate 6 (`d = 6, n = 11` on `[0, 5617]`) -/

def halfEig6 (l : ℕ) : ℕ := (l * (l + 5) - 6) / 2

theorem hemiEig6_eq_half {l : ℕ} (hl : 1 ≤ l) :
    hemiEig 6 l = 6 + 2 * halfEig6 l := by
  unfold hemiEig halfEig6
  have hev : 2 ∣ l * (l + 5) := by
    rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 5), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 3), by ring⟩
  have hge6 : 6 ≤ l * (l + 5) := by nlinarith
  have hsub : l + 6 - 1 = l + 5 := by omega
  rw [hsub]
  rcases hev with ⟨m, hm⟩
  omega

theorem hemiCountNat_d6_odd (n m : ℕ) :
    hemiCountNat 6 n (2 * m + 1) = hemiCountNat 6 n (2 * m) := by
  induction n generalizing m with
  | zero => simp [hemiCountNat]
  | succ k ih =>
    rw [hemiCountNat_succ_eq_sum_of_ge (by omega : 1 ≤ 6) (M := Nat.sqrt (2 * m + 1)) le_rfl,
      hemiCountNat_succ_eq_sum_of_ge (by omega : 1 ≤ 6) (M := Nat.sqrt (2 * m + 1))
        (Nat.sqrt_le_sqrt (by omega))]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hev := hemiEig6_eq_half hl1
    split_ifs with h1 h2
    · have hsub : 2 * m + 1 - hemiEig 6 l = 2 * (m - 3 - halfEig6 l) + 1 := by omega
      have hsub2 : 2 * m - hemiEig 6 l = 2 * (m - 3 - halfEig6 l) := by omega
      rw [hsub, hsub2, ih]
    · omega
    · omega
    · rfl

def pairs6_half : List (ℕ × ℕ) :=
  (List.range 18).map (fun i => (halfEig6 (i + 1), mult6 (i + 1)))

def tbl6_11 : List ℕ :=
  (stepConvList pairs6_half 201)^[11] (List.replicate 202 1)

def denom6_11 : ℕ := 120 ^ 11 * Nat.factorial 33

theorem cert_d6_n11_exact :
    checkListIndexed (fun k c => decide (denom6_11 * c ≤ (66 + 2 * k) ^ 33)) 0 tbl6_11 = true := by
  decide

private lemma tbl6_half_step_eq (n : ℕ) :
    ∀ k ≤ 201, ((stepConvList pairs6_half 201)^[n] (List.replicate 202 1)).getD k 0 =
      hemiCountNat 6 n (6 * n + 2 * k) := by
  have hlen : ∀ m, ((stepConvList pairs6_half 201)^[m] (List.replicate 202 1)).length = 202 := by
    intro m; induction m with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; exact length_stepConvList pairs6_half ih
  induction n with
  | zero =>
    intro k hk
    simp only [Function.iterate_zero, id_eq, hemiCountNat]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
  | succ m ih =>
    intro k hk
    rw [Function.iterate_succ_apply']
    have hstep_eq : stepConvList pairs6_half 201 ((stepConvList pairs6_half 201)^[m] (List.replicate 202 1)) =
        stepConvList ((List.range 18).map (fun i => (halfEig6 (i + 1), mult6 (i + 1)))) 201
          ((stepConvList pairs6_half 201)^[m] (List.replicate 202 1)) := rfl
    rw [hstep_eq, getD_stepConvList_range 18 201 k halfEig6 mult6 hk (hlen m)]
    set M := max 18 (Nat.sqrt (6 * (m + 1) + 2 * k))
    rw [hemiCountNat_succ_eq_sum_of_ge (by omega : 1 ≤ 6) (M := M) (le_max_right _ _)]
    symm
    have hsub : Finset.Icc 1 18 ⊆ Finset.Icc 1 M := Finset.Icc_subset_Icc_right (le_max_left _ _)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      have hev := hemiEig6_eq_half hl1
      split_ifs with h1 h2
      · have hdiff : 6 * (m + 1) + 2 * k - hemiEig 6 l = 6 * m + 2 * (k - halfEig6 l) := by omega
        rw [mult6_eq, hdiff, ih (k - halfEig6 l) (by omega)]
      · have hlt : 6 * (m + 1) + 2 * k - hemiEig 6 l < m * 6 := by omega
        rw [hemiCountNat_eq_zero_of_lt (by omega) hlt, mul_zero]
      · omega
      · rfl
    · intro l hl hnot
      rw [Finset.mem_Icc] at hl hnot
      have hl19 : 19 ≤ l := by omega
      have hev := hemiEig6_eq_half (by omega : 1 ≤ l)
      have hge19 : 225 ≤ halfEig6 l := by
        unfold halfEig6
        have : 19 * 24 ≤ l * (l + 5) := by nlinarith
        omega
      split_ifs with hle
      · have hlt : 6 * (m + 1) + 2 * k - hemiEig 6 l < m * 6 := by omega
        rw [hemiCountNat_eq_zero_of_lt (by omega) hlt, mul_zero]
      · rfl

def check_d6_n11_interval (A B : ℕ) : Bool :=
  decide (B ≤ 5617) &&
  let s := sumUpTo 75 (fun l =>
    let e := hemiEig 6 l
    if e ≤ B then mult6 l * (B + 3 - e) ^ 30 else 0)
  decide (3928320 * s ≤ A ^ 33)

theorem cert_d6_n11_ok1 : checkNatIntervals check_d6_n11_interval 470 d6n11Intervals1 721 = true := by
  decide

theorem cert_d6_n11_ok2 : checkNatIntervals check_d6_n11_interval 722 d6n11Intervals2 1409 = true := by
  decide

theorem cert_d6_n11_ok3 : checkNatIntervals check_d6_n11_interval 1410 d6n11Intervals3 2938 = true := by
  decide

theorem cert_d6_n11_ok4 : checkNatIntervals check_d6_n11_interval 2939 d6n11Intervals4 5617 = true := by
  decide

private lemma d6_n11_find_interval {N : ℕ} (hlo : 470 ≤ N) (hhi : N ≤ 5617) :
    ∃ A B : ℕ, A ≤ N ∧ N ≤ B ∧ check_d6_n11_interval A B = true := by
  by_cases h1 : N ≤ 721
  · exact checkNatIntervals_sound cert_d6_n11_ok1 N hlo h1
  · by_cases h2 : N ≤ 1409
    · exact checkNatIntervals_sound cert_d6_n11_ok2 N (by omega) h2
    · by_cases h3 : N ≤ 2938
      · exact checkNatIntervals_sound cert_d6_n11_ok3 N (by omega) h3
      · exact checkNatIntervals_sound cert_d6_n11_ok4 N (by omega) hhi

theorem hemiCount_d6_n11_finite
    (h6_10 : ∀ u : ℝ, 0 ≤ u → hemiCount 6 10 u ≤ hemiWeyl 6 10 (u + 3)) :
    ∀ Λ : ℝ, 0 ≤ Λ → Λ ≤ 5617 → hemiCount 6 11 Λ ≤ hemiWeyl 6 11 Λ := by
  intro Λ hΛ hΛ_le
  unfold hemiCount
  simp only [not_lt.mpr hΛ, ↓reduceIte]
  rw [hemiWeyl_d6 11 hΛ]
  set N : ℕ := ⌊Λ⌋₊
  have hN_le : N ≤ 5617 := Nat.floor_le_of_le (by exact_mod_cast hΛ_le)
  have hN_real : (N : ℝ) ≤ Λ := Nat.floor_le hΛ
  by_cases hlt66 : N < 66
  · have h0 : hemiCountNat 6 11 N = 0 := hemiCountNat_eq_zero_of_lt (by omega) (by omega)
    rw [h0, Nat.cast_zero]
    positivity
  · push Not at hlt66
    by_cases hle469 : N ≤ 469
    · set k : ℕ := (N - 66) / 2
      have hk_le : k ≤ 201 := by omega
      have hcount_eq : hemiCountNat 6 11 N = hemiCountNat 6 11 (66 + 2 * k) := by
        rcases Nat.even_or_odd (N - 66) with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hN_eq : N = 66 + 2 * k := by omega
          rw [hN_eq]
        · have hN_eq : N = 2 * (33 + k) + 1 := by omega
          have h2 : 66 + 2 * k = 2 * (33 + k) := by omega
          rw [hN_eq, h2, hemiCountNat_d6_odd]
      have hlen : tbl6_11.length = 202 := by
        have hl : ∀ m, ((stepConvList pairs6_half 201)^[m] (List.replicate 202 1)).length = 202 := by
          intro m; induction m with
          | zero => simp
          | succ j ih => rw [Function.iterate_succ_apply']; exact length_stepConvList pairs6_half ih
        exact hl 11
      have hok := checkListIndexed_sound cert_d6_n11_exact k (by omega)
      simp only [zero_add, decide_eq_true_eq] at hok
      have htbl : tbl6_11.getD k 0 = hemiCountNat 6 11 (66 + 2 * k) := by
        simpa [tbl6_11] using tbl6_half_step_eq 11 k hk_le
      rw [htbl, ← hcount_eq] at hok
      have hden_eq : (denom6_11 : ℝ) = (120 : ℝ) ^ 11 * (Nat.factorial (3 * 11) : ℝ) := by
        unfold denom6_11; push_cast; norm_num
      have hok_r : ((120 : ℝ) ^ 11 * (Nat.factorial (3 * 11) : ℝ)) * (hemiCountNat 6 11 N : ℝ) ≤
          ((66 + 2 * k : ℕ) : ℝ) ^ 33 := by
        rw [← hden_eq]; exact_mod_cast hok
      have hk_le_Λ : ((66 + 2 * k : ℕ) : ℝ) ≤ Λ :=
        le_trans (by exact_mod_cast (by omega : 66 + 2 * k ≤ N)) hN_real
      have hpow : ((66 + 2 * k : ℕ) : ℝ) ^ 33 ≤ Λ ^ 33 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le_Λ 33
      have hden_pos : (0 : ℝ) < (120 : ℝ) ^ 11 * (Nat.factorial (3 * 11) : ℝ) := by
        have : (0 : ℝ) < (Nat.factorial (3 * 11) : ℝ) := by exact_mod_cast Nat.factorial_pos 33
        positivity
      rw [le_div_iff₀ hden_pos]
      have hmul : (hemiCountNat 6 11 N : ℝ) * ((120 : ℝ) ^ 11 * (Nat.factorial (3 * 11) : ℝ)) ≤
          Λ ^ 33 := by linarith
      simpa only [show 3 * 11 = 33 by norm_num] using hmul
    · push Not at hle469
      obtain ⟨A, B, hAN, hNB, hok⟩ := d6_n11_find_interval (by omega) hN_le
      simp only [check_d6_n11_interval, Bool.and_eq_true, decide_eq_true_eq] at hok
      have hB_le : B ≤ 5617 := hok.1
      have hB_bound := hok.2
      have hmono : (hemiCountNat 6 11 N : ℝ) ≤ (hemiCountNat 6 11 B : ℝ) := by
        exact_mod_cast hemiCountNat_mono (by omega : 1 ≤ 6) 11 hNB
      set S_nat := sumUpTo 75 (fun l => let e := hemiEig 6 l; if e ≤ B then mult6 l * (B + 3 - e) ^ 30 else 0)
      set D10 : ℝ := (120 : ℝ) ^ 10 * (Nat.factorial 30 : ℝ)
      have hD10_pos : 0 < D10 := by
        have : (0 : ℝ) < (Nat.factorial 30 : ℝ) := by exact_mod_cast Nat.factorial_pos 30
        simp only [D10]; positivity
      have hconv : (hemiCountNat 6 11 B : ℝ) ≤ (S_nat : ℝ) / D10 := by
        rw [hemiCountNat_succ_eq_sum_of_ge (by omega : 1 ≤ 6) (M := 75)
          (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by change B < 5776; omega))),
          show S_nat = ∑ l ∈ Finset.Icc 1 75, (if hemiEig 6 l ≤ B then mult6 l * (B + 3 - hemiEig 6 l) ^ 30 else 0) by
            simp only [S_nat, sumUpTo_eq_finset],
          Nat.cast_sum, Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun l _ => ?_
        split_ifs with hle
        · rw [mult6_eq, Nat.cast_mul, Nat.cast_mul]
          have h1 := h6_10 ((B - hemiEig 6 l : ℕ) : ℝ) (Nat.cast_nonneg _)
          unfold hemiCount at h1
          simp only [not_lt.mpr (Nat.cast_nonneg _), ↓reduceIte, Nat.floor_natCast] at h1
          rw [hemiWeyl_d6 10 (by positivity)] at h1
          have hcast : ((B - hemiEig 6 l : ℕ) : ℝ) + 3 = ((B + 3 - hemiEig 6 l : ℕ) : ℝ) := by
            rw [Nat.cast_sub hle, Nat.cast_sub (by omega)]; push_cast; ring
          rw [hcast, show 3 * 10 = 30 by norm_num] at h1
          rw [Nat.cast_pow, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        · simp
      have hD11 : (120 : ℝ) ^ 11 * (Nat.factorial (3 * 11) : ℝ) = 3928320 * D10 := by
        simp only [D10]
        have hf33 : (Nat.factorial (3 * 11) : ℝ) = 33 * 32 * 31 * (Nat.factorial 30 : ℝ) := by
          have : Nat.factorial 33 = 33 * (32 * (31 * Nat.factorial 30)) := by
            simp only [Nat.factorial]
          have hcast : (Nat.factorial 33 : ℝ) = 33 * (32 * (31 * (Nat.factorial 30 : ℝ))) := by
            exact_mod_cast this
          have h33 : 3 * 11 = 33 := by norm_num
          rw [h33, hcast]; ring
        rw [hf33]; ring
      have hB_r : (3928320 : ℝ) * (S_nat : ℝ) ≤ (A : ℝ) ^ 33 := by exact_mod_cast hB_bound
      have hA_pow : (A : ℝ) ^ 33 ≤ Λ ^ 33 :=
        pow_le_pow_left₀ (Nat.cast_nonneg A) (le_trans (by exact_mod_cast hAN) hN_real) 33
      have hD11_pos : (0 : ℝ) < (120 : ℝ) ^ 11 * (Nat.factorial (3 * 11) : ℝ) := by
        rw [hD11]; positivity
      rw [hD11, le_div_iff₀ (by positivity)]
      have h1 : (hemiCountNat 6 11 N : ℝ) * (3928320 * D10) ≤ (S_nat : ℝ) / D10 * (3928320 * D10) :=
        mul_le_mul_of_nonneg_right (le_trans hmono hconv) (by positivity)
      have h2 : (S_nat : ℝ) / D10 * (3928320 * D10) = 3928320 * (S_nat : ℝ) := by
        field_simp
      rw [h2] at h1
      have h33 : 3 * 11 = 33 := by norm_num
      rw [h33]
      linarith

end CurvedTensorPowerPolya
