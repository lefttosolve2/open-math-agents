import OMAStatements.S_oeis_a218225
import Mathlib

/-!
# Proof of OEIS A218225 (Burstein permutation avoidance conjectures)

We prove that for any formal power series `A` over `ℚ` satisfying
`1 - X * A = (1 - X) * (1 - X ^ 2 * A ^ 2) ^ 2`, the coefficient `coeff n A` equals
the number of permutations of `Fin (n + 1)` avoiding each of the three pattern sets:
1. `(2134, 42153, 24153)`
2. `(3124, 42153, 24153)`
3. `(2143, 42135, 24135)`

For sets (1) and (3), we establish an identical two-parameter generating tree `(a, c)` under
appending a new rightmost element, and solve its functional equation in `PowerSeries ℚ` by
evaluating at an explicit series `u0` constructed from `A`.
For set (2), we establish a direct bijective decomposition of skew-indecomposable avoiding
permutations at the minimum element `1`, yielding `I = X + (1 - X) * Y ^ 2` together with
the skew-sum relation `Y = I * (1 + Y)`.
-/

namespace OMA.A218225Proof

open OMA.S_oeis_a218225 PowerSeries

/-! ## Section 1: Power series algebra and formal evaluation -/

section PowerSeriesAlgebra

lemma coeff_mul_range (f g : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)]

lemma coeff_zero_X_mul (f : PowerSeries ℚ) : PowerSeries.coeff 0 (X * f) = 0 := by
  simp [coeff_mul_range]

lemma coeff_succ_X_mul (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (X * f) = PowerSeries.coeff n f := by
  rw [coeff_mul_range]
  have hterm : ∀ i ∈ Finset.range (n + 2),
      PowerSeries.coeff i (X : PowerSeries ℚ) * PowerSeries.coeff (n + 1 - i) f =
      if i = 1 then PowerSeries.coeff n f else 0 := by
    intro i _
    rw [PowerSeries.coeff_X]
    split_ifs with hi
    · subst hi; simp
    · simp
  rw [Finset.sum_congr rfl hterm]
  have hmem : (1 : ℕ) ∈ Finset.range (n + 2) := by simp
  rw [Finset.sum_ite_eq' _ _ _, if_pos hmem]

lemma coeff_zero_A {A : PowerSeries ℚ}
    (hA : 1 - X * A = (1 - X) * (1 - X ^ 2 * A ^ 2) ^ 2) :
    PowerSeries.coeff 0 A = 1 := by
  have hrew : X * A = X + X * (X * (2 * A ^ 2 - 2 * X * A ^ 2 - X ^ 2 * A ^ 4 + X ^ 3 * A ^ 4)) := by
    linear_combination -hA
  have h1 := congr_arg (PowerSeries.coeff 1) hrew
  rw [coeff_succ_X_mul, map_add, PowerSeries.coeff_X, if_pos rfl, coeff_succ_X_mul, coeff_zero_X_mul] at h1
  linarith

lemma coeff_one_A {A : PowerSeries ℚ}
    (hA : 1 - X * A = (1 - X) * (1 - X ^ 2 * A ^ 2) ^ 2) :
    PowerSeries.coeff 1 A = 2 := by
  have h0 := coeff_zero_A hA
  have hrew : X * A = X + X * (X * (2 * A ^ 2)) +
      X * (X * (X * (-2 * A ^ 2 - X * A ^ 4 + X ^ 2 * A ^ 4))) := by
    linear_combination -hA
  have h2 := congr_arg (PowerSeries.coeff 2) hrew
  simp only [map_add, coeff_succ_X_mul, coeff_zero_X_mul, PowerSeries.coeff_X] at h2
  have hA20 : PowerSeries.coeff 0 (2 * A ^ 2) = 2 := by
    rw [pow_two, coeff_mul_range]
    simp [coeff_mul_range, map_ofNat, h0]
  rw [hA20] at h2
  norm_num at h2
  linarith

lemma coeff_two_A {A : PowerSeries ℚ}
    (hA : 1 - X * A = (1 - X) * (1 - X ^ 2 * A ^ 2) ^ 2) :
    PowerSeries.coeff 2 A = 6 := by
  have h0 := coeff_zero_A hA
  have h1 := coeff_one_A hA
  have hrew : X * A = X + X * (X * (2 * A ^ 2)) + X * (X * (X * (-2 * A ^ 2))) +
      X * (X * (X * (X * (-A ^ 4 + X * A ^ 4)))) := by
    linear_combination -hA
  have h3 := congr_arg (PowerSeries.coeff 3) hrew
  simp only [map_add, coeff_succ_X_mul, coeff_zero_X_mul, PowerSeries.coeff_X] at h3
  have hA20 : PowerSeries.coeff 0 (-2 * A ^ 2) = -2 := by
    rw [pow_two, coeff_mul_range]
    simp [coeff_mul_range, map_ofNat, h0]
  have hA21 : PowerSeries.coeff 1 (2 * A ^ 2) = 8 := by
    have h2eq : (2 : PowerSeries ℚ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
    rw [h2eq, PowerSeries.coeff_C_mul, pow_two, coeff_mul_range]
    simp [Finset.sum_range_succ, h0, h1]
    ring
  rw [hA20, hA21] at h3
  norm_num at h3
  linarith

lemma unit_of_coeff_zero_ne_zero {f : PowerSeries ℚ} (h : PowerSeries.coeff 0 f ≠ 0) :
    IsUnit f := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
  exact isUnit_iff_ne_zero.mpr h

lemma eq_of_func_eq {y₁ y₂ : PowerSeries ℚ}
    (hy₁0 : PowerSeries.coeff 0 y₁ = 0) (hy₂0 : PowerSeries.coeff 0 y₂ = 0)
    (h₁ : 1 - y₁ = (1 - X) * (1 - y₁ ^ 2) ^ 2)
    (h₂ : 1 - y₂ = (1 - X) * (1 - y₂ ^ 2) ^ 2) : y₁ = y₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [hy₁0, hy₂0]
    | succ k =>
      have hc1 := congr_arg (PowerSeries.coeff (k + 1)) h₁
      have hc2 := congr_arg (PowerSeries.coeff (k + 1)) h₂
      have hsq : ∀ m ≤ k + 1, PowerSeries.coeff m (y₁ ^ 2) = PowerSeries.coeff m (y₂ ^ 2) := by
        intro m hm
        rw [pow_two, pow_two, coeff_mul_range, coeff_mul_range]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        by_cases hi0 : i = 0
        · simp [hi0, hy₁0, hy₂0]
        · by_cases hi1 : m - i = 0
          · simp [hi1, hy₁0, hy₂0]
          · rw [ih i (by omega), ih (m - i) (by omega)]
      have h1sq : ∀ m ≤ k + 1,
          PowerSeries.coeff m ((1 - y₁ ^ 2) ^ 2) = PowerSeries.coeff m ((1 - y₂ ^ 2) ^ 2) := by
        intro m hm
        have hp1 : (1 - y₁ ^ 2) ^ 2 = (1 - y₁ ^ 2) * (1 - y₁ ^ 2) := pow_two _
        have hp2 : (1 - y₂ ^ 2) ^ 2 = (1 - y₂ ^ 2) * (1 - y₂ ^ 2) := pow_two _
        rw [hp1, hp2, coeff_mul_range, coeff_mul_range]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        simp [hsq i (by omega), hsq (m - i) (by omega)]
      have hrhs : PowerSeries.coeff (k + 1) ((1 - X) * (1 - y₁ ^ 2) ^ 2) =
          PowerSeries.coeff (k + 1) ((1 - X) * (1 - y₂ ^ 2) ^ 2) := by
        rw [coeff_mul_range, coeff_mul_range]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [h1sq (k + 1 - i) (by omega)]
      rw [hrhs] at hc1
      have hsub : PowerSeries.coeff (k + 1) (1 - y₁) = PowerSeries.coeff (k + 1) (1 - y₂) :=
        hc1.trans hc2.symm
      simp at hsub
      exact hsub

/-- Construct the explicit power series `u0` from `A` satisfying the kernel equation. -/
noncomputable def buildU0 (A : PowerSeries ℚ) : PowerSeries ℚ :=
  let A_shift : PowerSeries ℚ := PowerSeries.mk (fun n => PowerSeries.coeff (n + 1) A)
  (A_shift - A) * Ring.inverse A

lemma X_mul_shift {A : PowerSeries ℚ} (h0 : PowerSeries.coeff 0 A = 1) :
    X * PowerSeries.mk (fun n => PowerSeries.coeff (n + 1) A) = A - 1 := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, map_sub, h0, PowerSeries.coeff_one, if_pos rfl, sub_self]
  | succ k =>
    rw [coeff_succ_X_mul, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one,
      if_neg (Nat.succ_ne_zero k), sub_zero]

lemma buildU0_props {A : PowerSeries ℚ}
    (hA : 1 - X * A = (1 - X) * (1 - X ^ 2 * A ^ 2) ^ 2) :
    let u0 := buildU0 A
    PowerSeries.coeff 0 u0 = 1 ∧
    PowerSeries.coeff 1 u0 ≠ 0 ∧
    A * (1 - X * (u0 + 1)) = 1 ∧
    (u0 - 1 - X * u0 ^ 2) * (1 - X * u0 - 2 * X) = X := by
  have h0 := coeff_zero_A hA
  have h1 := coeff_one_A hA
  have h2 := coeff_two_A hA
  have hAunit : IsUnit A := unit_of_coeff_zero_ne_zero (by rw [h0]; norm_num)
  have hAinv' : Ring.inverse A * A = 1 := Ring.inverse_mul_cancel A hAunit
  set A_shift : PowerSeries ℚ := PowerSeries.mk (fun n => PowerSeries.coeff (n + 1) A)
  have hXs : X * A_shift = A - 1 := X_mul_shift h0
  have hu0_def : buildU0 A = (A_shift - A) * Ring.inverse A := rfl
  have hu0_mul : buildU0 A * A = A_shift - A := by
    rw [hu0_def, mul_assoc, hAinv', mul_one]
  have hXu0 : X * buildU0 A * A = A - 1 - X * A := by
    calc X * buildU0 A * A = X * (buildU0 A * A) := by ring
      _ = X * (A_shift - A) := by rw [hu0_mul]
      _ = X * A_shift - X * A := by ring
      _ = A - 1 - X * A := by rw [hXs]
  have hA_rel : A * (1 - X * (buildU0 A + 1)) = 1 := by
    linear_combination -hXu0
  have hu0_0 : PowerSeries.coeff 0 (buildU0 A) = 1 := by
    have hc := congr_arg (PowerSeries.coeff 0) hu0_mul
    rw [coeff_mul_range] at hc
    simp only [Finset.sum_range_one, Nat.sub_zero, map_sub, PowerSeries.coeff_mk, A_shift,
      zero_add, h0, h1, mul_one] at hc
    linarith
  have hu0_1 : PowerSeries.coeff 1 (buildU0 A) ≠ 0 := by
    have hc := congr_arg (PowerSeries.coeff 1) hu0_mul
    rw [coeff_mul_range] at hc
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      map_sub, PowerSeries.coeff_mk, A_shift, h0, h1, h2, hu0_0, mul_one, one_mul] at hc
    linarith
  have h1mXA_unit : IsUnit (1 - X * A) := unit_of_coeff_zero_ne_zero (by
    rw [map_sub, PowerSeries.coeff_one, if_pos rfl, coeff_zero_X_mul]; norm_num)
  have hreduced : (1 - X) * (1 - X * A) * (1 + X * A) ^ 2 = 1 := by
    have hfac : (1 - X) * (1 - X ^ 2 * A ^ 2) ^ 2 =
        (1 - X * A) * ((1 - X) * (1 - X * A) * (1 + X * A) ^ 2) := by ring
    rw [hfac] at hA
    have hmul : (1 - X * A) * 1 = (1 - X * A) * ((1 - X) * (1 - X * A) * (1 + X * A) ^ 2) := by
      simpa using hA
    exact (h1mXA_unit.mul_left_cancel hmul).symm
  have hker : (buildU0 A - 1 - X * buildU0 A ^ 2) * (1 - X * buildU0 A - 2 * X) = X := by
    have hA3_unit : IsUnit (A ^ 3) := hAunit.pow 3
    apply hA3_unit.mul_right_cancel
    have hX4 : X ^ 4 * ((buildU0 A - 1 - X * buildU0 A ^ 2) * (1 - X * buildU0 A - 2 * X) * A ^ 3) =
        X ^ 4 * (X * A ^ 3) := by
      have hLHS : X ^ 4 * ((buildU0 A - 1 - X * buildU0 A ^ 2) * (1 - X * buildU0 A - 2 * X) * A ^ 3) =
          X * (X * (X * buildU0 A * A) * A - X ^ 2 * A ^ 2 - X * (X * buildU0 A * A) ^ 2) *
          (X * A - X * (X * buildU0 A * A) - 2 * X ^ 2 * A) := by ring
      rw [hLHS, hXu0]
      linear_combination X ^ 2 * hreduced
    have hX4_ne : (X ^ 4 : PowerSeries ℚ) ≠ 0 := pow_ne_zero 4 PowerSeries.X_ne_zero
    exact mul_left_cancel₀ hX4_ne hX4
  exact ⟨hu0_0, hu0_1, hA_rel, hker⟩

/-- Evaluate a sequence of polynomials `P m ∈ ℚ[u]` as `∑ m, (P m)(u) * X^m ∈ ℚ⟦X⟧`. -/
noncomputable def evalPS (P : ℕ → Polynomial ℚ) (u : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => ∑ m ∈ Finset.range (n + 1),
    PowerSeries.coeff (n - m) (Polynomial.aeval u (P m)))

lemma coeff_evalPS (P : ℕ → Polynomial ℚ) (u : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (evalPS P u) =
      ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - m) (Polynomial.aeval u (P m)) := by
  simp [evalPS]

lemma evalPS_add (P Q : ℕ → Polynomial ℚ) (u : PowerSeries ℚ) :
    evalPS (fun m => P m + Q m) u = evalPS P u + evalPS Q u := by
  ext n
  simp [evalPS, map_add, Finset.sum_add_distrib]

lemma evalPS_sub (P Q : ℕ → Polynomial ℚ) (u : PowerSeries ℚ) :
    evalPS (fun m => P m - Q m) u = evalPS P u - evalPS Q u := by
  ext n
  simp [evalPS, map_sub, Finset.sum_sub_distrib]

lemma evalPS_mul_const_poly (q : Polynomial ℚ) (P : ℕ → Polynomial ℚ) (u : PowerSeries ℚ) :
    evalPS (fun m => q * P m) u = Polynomial.aeval u q * evalPS P u := by
  ext n
  simp only [coeff_evalPS, map_mul, coeff_mul_range]
  simp_rw [Finset.mul_sum]
  trans ∑ x ∈ (Finset.range (n + 1)).sigma (fun m => Finset.range (n - m + 1)),
      PowerSeries.coeff x.2 (Polynomial.aeval u q) *
      PowerSeries.coeff (n - x.1 - x.2) (Polynomial.aeval u (P x.1))
  · rw [Finset.sum_sigma]
  trans ∑ x ∈ (Finset.range (n + 1)).sigma (fun i => Finset.range (n - i + 1)),
      PowerSeries.coeff x.1 (Polynomial.aeval u q) *
      PowerSeries.coeff (n - x.1 - x.2) (Polynomial.aeval u (P x.2))
  · refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨m, i⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
      omega
    · intro ⟨m₁, i₁⟩ _ ⟨m₂, i₂⟩ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      ext <;> simp [h]
    · intro ⟨i, m⟩ hx
      refine ⟨⟨m, i⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
      omega
    · intro ⟨m, i⟩ _
      have : n - m - i = n - i - m := by omega
      rw [this]
  · rw [Finset.sum_sigma]

lemma evalPS_C (c : ℕ → ℚ) (u : PowerSeries ℚ) :
    evalPS (fun m => Polynomial.C (c m)) u = PowerSeries.mk c := by
  ext n
  rw [coeff_evalPS, PowerSeries.coeff_mk]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      PowerSeries.coeff (n - m) (Polynomial.aeval u (Polynomial.C (c m))) =
      if m = n then c m else 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, PowerSeries.coeff_smul,
      PowerSeries.coeff_one, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · rfl
  rw [Finset.sum_congr rfl hterm]
  simp

lemma evalPS_shift (P : ℕ → Polynomial ℚ) (u : PowerSeries ℚ) :
    evalPS (fun m => if m = 0 then 0 else P (m - 1)) u = X * evalPS P u := by
  ext n
  cases n with
  | zero => simp [coeff_evalPS, coeff_zero_X_mul]
  | succ k =>
    rw [coeff_succ_X_mul, coeff_evalPS, coeff_evalPS]
    rw [Finset.sum_range_succ']
    simp

end PowerSeriesAlgebra

/-! ## Section 2: The `(a, c)` generating tree -/

section GeneratingTree

/-- Number of nodes with label `(a, c)` at level `m` in the generating tree.
Valid labels at level `m ≥ 1` satisfy `1 ≤ a ≤ m` and `2 ≤ c ≤ a + 1`. -/
def treeN : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, a, c => if a = 1 ∧ c = 2 then 1 else 0
  | m + 2, a', c' =>
    (if 2 ≤ a' ∧ 2 ≤ c' then
      ∑ c ∈ Finset.Icc (max 2 (c' - 1)) a', treeN (m + 1) (a' - 1) c
     else 0) +
    (if a' = c' then
      ∑ a ∈ Finset.Icc c' (m + 1), (a + 1 - c') * treeN (m + 1) a c'
     else 0)

lemma treeN_eq_zero_of_invalid : ∀ m a c,
    (m = 0 ∨ a = 0 ∨ m < a ∨ c < 2 ∨ a + 1 < c) → treeN m a c = 0
  | 0, _, _, _ => rfl
  | 1, a, c, h => by
    simp only [treeN]
    split_ifs with h1
    · omega
    · rfl
  | m + 2, a', c', h => by
    simp only [treeN]
    have h1 : (if 2 ≤ a' ∧ 2 ≤ c' then
        ∑ c ∈ Finset.Icc (max 2 (c' - 1)) a', treeN (m + 1) (a' - 1) c else 0) = 0 := by
      split_ifs with hge
      · apply Finset.sum_eq_zero
        intro c hc
        rw [Finset.mem_Icc] at hc
        apply treeN_eq_zero_of_invalid
        omega
      · rfl
    have h2 : (if a' = c' then
        ∑ a ∈ Finset.Icc c' (m + 1), (a + 1 - c') * treeN (m + 1) a c' else 0) = 0 := by
      split_ifs with heq
      · apply Finset.sum_eq_zero
        intro a ha
        rw [Finset.mem_Icc] at ha
        have hz : treeN (m + 1) a c' = 0 := treeN_eq_zero_of_invalid (m + 1) a c' (by omega)
        rw [hz, mul_zero]
      · rfl
    rw [h1, h2, add_zero]

/-- Key push-forward identity for summing any function `g a' c'` over level `m + 2`. -/
lemma sum_treeN_succ {R : Type*} [AddCommMonoid R] (m : ℕ) (g : ℕ → ℕ → R) :
    ∑ a' ∈ Finset.range (m + 3), ∑ c' ∈ Finset.range (m + 4), treeN (m + 2) a' c' • g a' c' =
    ∑ a ∈ Finset.range (m + 2), ∑ c ∈ Finset.range (m + 3), treeN (m + 1) a c •
      ((∑ j ∈ Finset.Icc 2 (c + 1), g (a + 1) j) + (a + 1 - c) • g c c) := by
  have hsplit : ∀ a' c',
      treeN (m + 2) a' c' • g a' c' =
      (if 2 ≤ a' ∧ 2 ≤ c' then
        ∑ c ∈ Finset.Icc (max 2 (c' - 1)) a', treeN (m + 1) (a' - 1) c else 0) • g a' c' +
      (if a' = c' then
        ∑ a ∈ Finset.Icc c' (m + 1), (a + 1 - c') * treeN (m + 1) a c' else 0) • g a' c' := by
    intro a' c'; rw [treeN, add_nsmul]
  simp_rw [hsplit, nsmul_add, Finset.sum_add_distrib]
  congr 1
  · -- First part: Catalan steps (a, c) -> (a + 1, j) for j ∈ [2, c + 1]
    have hL : ∀ a' ∈ Finset.range (m + 3), ∀ c' ∈ Finset.range (m + 4),
        (if 2 ≤ a' ∧ 2 ≤ c' then
          ∑ c ∈ Finset.Icc (max 2 (c' - 1)) a', treeN (m + 1) (a' - 1) c else 0) • g a' c' =
        ∑ c ∈ Finset.range (m + 3),
          (if 2 ≤ a' ∧ 2 ≤ c' ∧ c' ≤ c + 1 ∧ c ≤ a' ∧ 2 ≤ c then
            treeN (m + 1) (a' - 1) c • g a' c' else 0) := by
      intro a' ha' c' hc'
      rw [Finset.mem_range] at ha' hc'
      split_ifs with hge
      · rw [Finset.sum_smul]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext c
        simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
        omega
      · rw [zero_nsmul]
        symm
        apply Finset.sum_eq_zero
        intro c _
        split_ifs with hc
        · omega
        · rfl
    simp_rw [Finset.sum_congr rfl (fun a' ha' => Finset.sum_congr rfl (fun c' hc' => hL a' ha' c' hc'))]
    -- Reindex a' = a + 1
    rw [Finset.sum_range_succ']
    have h0 : ∑ c' ∈ Finset.range (m + 4), ∑ c ∈ Finset.range (m + 3),
        (if 2 ≤ 0 ∧ 2 ≤ c' ∧ c' ≤ c + 1 ∧ c ≤ 0 ∧ 2 ≤ c then
          treeN (m + 1) (0 - 1) c • g 0 c' else 0) = 0 := by simp
    rw [h0, add_zero]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_range] at ha
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.mem_range] at hc
    rw [Finset.smul_sum]
    by_cases hvalid : 1 ≤ a ∧ 2 ≤ c ∧ c ≤ a + 1
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext c'
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    · have hz : treeN (m + 1) a c = 0 := treeN_eq_zero_of_invalid (m + 1) a c (by omega)
      simp only [hz, zero_nsmul, Finset.sum_const_zero]
      apply Finset.sum_eq_zero
      intro c' _
      split_ifs with hcond
      · simp [hz]
      · rfl
  · -- Second part: reset steps (a, c) -> (c, c) with multiplicity (a + 1 - c)
    have hL : ∑ a' ∈ Finset.range (m + 3), ∑ c' ∈ Finset.range (m + 4),
        (if a' = c' then ∑ a ∈ Finset.Icc c' (m + 1), (a + 1 - c') * treeN (m + 1) a c' else 0) •
          g a' c' =
        ∑ c ∈ Finset.range (m + 3),
          (∑ a ∈ Finset.Icc c (m + 1), (a + 1 - c) * treeN (m + 1) a c) • g c c := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.mem_range] at hc
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hne
        simp [hne.symm]
      · intro hnot
        exfalso; apply hnot; rw [Finset.mem_range]; omega
    rw [hL]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.mem_range] at hc
    rw [Finset.sum_smul]
    symm
    calc ∑ a ∈ Finset.range (m + 2), treeN (m + 1) a c • ((a + 1 - c) • g c c)
        = ∑ a ∈ Finset.range (m + 2), ((a + 1 - c) * treeN (m + 1) a c) • g c c := by
          apply Finset.sum_congr rfl
          intro a _
          rw [← mul_nsmul, mul_comm]
      _ = ∑ a ∈ Finset.Icc c (m + 1), ((a + 1 - c) * treeN (m + 1) a c) • g c c := by
          symm
          apply Finset.sum_subset
          · intro a ha; rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
          · intro a ha hnot
            rw [Finset.mem_range] at ha
            rw [Finset.mem_Icc] at hnot
            have hle : a < c := by omega
            have hsub : a + 1 - c = 0 := by omega
            simp [hsub]

/-- Total count at level `m` of the generating tree. -/
def treeY (m : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m + 2), treeN m a c

lemma treeY_zero : treeY 0 = 0 := by simp [treeY, treeN]

lemma treeY_one : treeY 1 = 1 := by
  simp [treeY, treeN, Finset.sum_range_succ]

lemma treeY_succ (m : ℕ) :
    treeY (m + 2) =
      ∑ a ∈ Finset.range (m + 2), ∑ c ∈ Finset.range (m + 3), (a + 1) * treeN (m + 1) a c := by
  unfold treeY
  have h := sum_treeN_succ m (R := ℕ) (fun _ _ => (1 : ℕ))
  simp only [smul_eq_mul, mul_one] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro c hc
  by_cases hvalid : 1 ≤ a ∧ 2 ≤ c ∧ c ≤ a + 1
  · have hcard : (Finset.Icc 2 (c + 1)).card = c := by simp
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard]
    have hadd : c + (a + 1 - c) = a + 1 := by omega
    rw [hadd, mul_comm]
  · have hz : treeN (m + 1) a c = 0 := treeN_eq_zero_of_invalid (m + 1) a c (by omega)
    simp [hz]

/-- Univariate polynomial `P_m(u) = ∑_{a,c} treeN m a c * u^c`. -/
noncomputable def polyP (m : ℕ) : Polynomial ℚ :=
  ∑ a ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m + 2),
    (treeN m a c : Polynomial ℚ) * Polynomial.X ^ c

/-- Univariate polynomial `H_m(u) = ∑_{a,c} (a + 1 - c) * treeN m a c * u^c`. -/
noncomputable def polyH (m : ℕ) : Polynomial ℚ :=
  ∑ a ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m + 2),
    (((a + 1 - c) * treeN m a c : ℕ) : Polynomial ℚ) * Polynomial.X ^ c

lemma polyP_zero : polyP 0 = 0 := by simp [polyP, treeN]

lemma polyP_one : polyP 1 = Polynomial.X ^ 2 := by
  simp [polyP, treeN, Finset.sum_range_succ]

lemma polyH_zero : polyH 0 = 0 := by simp [polyH, treeN]

lemma polyH_one : polyH 1 = 0 := by
  simp [polyH, treeN, Finset.sum_range_succ]

lemma poly_geom_sum (c : ℕ) (hc : 2 ≤ c) :
    (Polynomial.X - 1 : Polynomial ℚ) * (∑ j ∈ Finset.Icc 2 (c + 1), Polynomial.X ^ j) =
    Polynomial.X ^ (c + 2) - Polynomial.X ^ 2 := by
  induction c, hc using Nat.le_induction with
  | base =>
    have h23 : Finset.Icc 2 3 = {2, 3} := by decide
    rw [h23, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]; ring
  | succ k hk ih =>
    have hIcc : Finset.Icc 2 (k + 2) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 2 ∉ Finset.Icc 2 (k + 1) := by simp
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    ring

lemma poly_weighted_sum (a c : ℕ) (hc : 2 ≤ c) (hca : c ≤ a + 1) :
    (Polynomial.X - 1 : Polynomial ℚ) *
      (∑ j ∈ Finset.Icc 2 (c + 1), ((a + 2 - j : ℕ) : Polynomial ℚ) * Polynomial.X ^ j) =
    ((a + 1 - c : ℕ) : Polynomial ℚ) * Polynomial.X ^ (c + 2) -
    ((a + 1 : ℕ) : Polynomial ℚ) * Polynomial.X ^ 2 +
    (∑ j ∈ Finset.Icc 2 (c + 1), Polynomial.X ^ j) := by
  induction c, hc using Nat.le_induction with
  | base =>
    have h23 : Finset.Icc 2 3 = {2, 3} := by decide
    rw [h23, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
    have ha1 : 1 ≤ a := by omega
    have h1 : a + 2 - 2 = a := by omega
    have h2 : a + 2 - 3 = a - 1 := by omega
    have h3 : a + 1 - 2 = a - 1 := by omega
    rw [h1, h2, h3, Nat.cast_sub ha1]
    push_cast
    ring
  | succ k hk ih =>
    have hka : k ≤ a + 1 := by omega
    have hIcc : Finset.Icc 2 (k + 2) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 2 ∉ Finset.Icc 2 (k + 1) := by simp
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, mul_add, ih hka]
    have hsub1 : a + 1 - k = (a + 1 - (k + 1)) + 1 := by omega
    have hsub2 : a + 2 - (k + 2) = a + 1 - (k + 1) := by omega
    rw [hsub1, hsub2]
    push_cast
    ring

lemma polyP_recurrence (m : ℕ) :
    (Polynomial.X - 1 : Polynomial ℚ) * polyP (m + 2) =
    Polynomial.X ^ 2 * polyP (m + 1) -
    Polynomial.X ^ 2 * Polynomial.C (treeY (m + 1) : ℚ) +
    (Polynomial.X - 1) * polyH (m + 1) := by
  have hpush := sum_treeN_succ m (R := Polynomial ℚ) (fun _ c' => Polynomial.X ^ c')
  have hP2 : polyP (m + 2) = ∑ a' ∈ Finset.range (m + 3), ∑ c' ∈ Finset.range (m + 4),
      treeN (m + 2) a' c' • (Polynomial.X : Polynomial ℚ) ^ c' := by
    simp only [polyP, nsmul_eq_mul]
  rw [hP2, hpush, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ a ∈ Finset.range (m + 2), ∀ c ∈ Finset.range (m + 3),
      (Polynomial.X - 1 : Polynomial ℚ) *
        (treeN (m + 1) a c •
          ((∑ j ∈ Finset.Icc 2 (c + 1), Polynomial.X ^ j) +
           (a + 1 - c) • Polynomial.X ^ c)) =
      Polynomial.X ^ 2 * ((treeN (m + 1) a c : Polynomial ℚ) * Polynomial.X ^ c) -
      Polynomial.X ^ 2 * Polynomial.C (treeN (m + 1) a c : ℚ) +
      (Polynomial.X - 1) * ((((a + 1 - c) * treeN (m + 1) a c : ℕ) : Polynomial ℚ) * Polynomial.X ^ c) := by
    intro a _ c _
    by_cases hvalid : 1 ≤ a ∧ 2 ≤ c ∧ c ≤ a + 1
    · rw [mul_smul_comm, mul_add, poly_geom_sum c hvalid.2.1]
      simp only [nsmul_eq_mul, map_natCast, Nat.cast_mul]
      ring
    · have hz : treeN (m + 1) a c = 0 := treeN_eq_zero_of_invalid (m + 1) a c (by omega)
      simp [hz]
  simp_rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun c hc => hterm a ha c hc))]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [polyP, polyH, treeY, Nat.cast_sum, map_sum]

lemma polyH_recurrence (m : ℕ) :
    (Polynomial.X - 1 : Polynomial ℚ) * polyH (m + 2) =
    Polynomial.X ^ 2 * polyH (m + 1) -
    Polynomial.X ^ 2 * Polynomial.C (treeY (m + 2) : ℚ) +
    polyP (m + 2) +
    (Polynomial.X - 2) * polyH (m + 1) := by
  have hpushH := sum_treeN_succ m (R := Polynomial ℚ)
    (fun a' c' => ((a' + 1 - c' : ℕ) : Polynomial ℚ) * Polynomial.X ^ c')
  have hH2 : polyH (m + 2) = ∑ a' ∈ Finset.range (m + 3), ∑ c' ∈ Finset.range (m + 4),
      treeN (m + 2) a' c' • (((a' + 1 - c' : ℕ) : Polynomial ℚ) * Polynomial.X ^ c') := by
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro c' _
    simp only [nsmul_eq_mul, Nat.cast_mul]; ring
  have hpushP := sum_treeN_succ m (R := Polynomial ℚ) (fun _ c' => Polynomial.X ^ c')
  have hP2 : polyP (m + 2) = ∑ a' ∈ Finset.range (m + 3), ∑ c' ∈ Finset.range (m + 4),
      treeN (m + 2) a' c' • (Polynomial.X : Polynomial ℚ) ^ c' := by
    simp only [polyP, nsmul_eq_mul]
  rw [hH2, hpushH, hP2, hpushP, treeY_succ]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ a ∈ Finset.range (m + 2), ∀ c ∈ Finset.range (m + 3),
      (Polynomial.X - 1 : Polynomial ℚ) *
        (treeN (m + 1) a c •
          ((∑ j ∈ Finset.Icc 2 (c + 1), ((a + 1 + 1 - j : ℕ) : Polynomial ℚ) * Polynomial.X ^ j) +
           (a + 1 - c) • (((c + 1 - c : ℕ) : Polynomial ℚ) * Polynomial.X ^ c))) =
      Polynomial.X ^ 2 * ((((a + 1 - c) * treeN (m + 1) a c : ℕ) : Polynomial ℚ) * Polynomial.X ^ c) -
      Polynomial.X ^ 2 * Polynomial.C (((a + 1) * treeN (m + 1) a c : ℕ) : ℚ) +
      treeN (m + 1) a c • ((∑ j ∈ Finset.Icc 2 (c + 1), Polynomial.X ^ j) +
        (a + 1 - c) • Polynomial.X ^ c) +
      (Polynomial.X - 2) * ((((a + 1 - c) * treeN (m + 1) a c : ℕ) : Polynomial ℚ) * Polynomial.X ^ c) := by
    intro a _ c _
    by_cases hvalid : 1 ≤ a ∧ 2 ≤ c ∧ c ≤ a + 1
    · rw [mul_smul_comm, mul_add]
      have hw := poly_weighted_sum a c hvalid.2.1 hvalid.2.2
      have h1 : (a + 1 + 1) = a + 2 := rfl
      have hc1 : c + 1 - c = 1 := by omega
      rw [h1, hw, hc1]
      simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_one, one_mul, map_mul, map_natCast]
      ring
    · have hz : treeN (m + 1) a c = 0 := treeN_eq_zero_of_invalid (m + 1) a c (by omega)
      simp [hz]
  simp_rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun c hc => hterm a ha c hc))]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [polyH, Nat.cast_sum, map_sum, Finset.mul_sum]

/-- The generating tree counts `treeY (n + 1)` match `coeff n A`. -/
theorem treeY_eq_coeff_A {A : PowerSeries ℚ}
    (hA : 1 - X * A = (1 - X) * (1 - X ^ 2 * A ^ 2) ^ 2) (n : ℕ) :
    (treeY (n + 1) : ℚ) = PowerSeries.coeff n A := by
  obtain ⟨hu0_0, hu0_1, hA_rel, hker⟩ := buildU0_props hA
  set u0 : PowerSeries ℚ := buildU0 A
  set Yt : PowerSeries ℚ := PowerSeries.mk (fun m => (treeY m : ℚ))
  set P0 : PowerSeries ℚ := evalPS polyP u0
  set H0 : PowerSeries ℚ := evalPS polyH u0
  -- Identity 1 in PowerSeries ℚ:
  -- (u0 - 1) * P0 = (u0 - 1) * X * u0^2 + X * u0^2 * P0 - X * u0^2 * Yt + X * (u0 - 1) * H0
  have hEq1 : (u0 - 1) * P0 =
      (u0 - 1) * (X * u0 ^ 2) + X * u0 ^ 2 * P0 - X * u0 ^ 2 * Yt + X * (u0 - 1) * H0 := by
    have hpoly : ∀ m,
        (Polynomial.X - 1 : Polynomial ℚ) * polyP m =
        (if m = 1 then (Polynomial.X - 1) * Polynomial.X ^ 2 else 0) +
        (if m = 0 then 0 else Polynomial.X ^ 2 * polyP (m - 1)) -
        (if m = 0 then 0 else Polynomial.X ^ 2 * Polynomial.C (treeY (m - 1) : ℚ)) +
        (if m = 0 then 0 else (Polynomial.X - 1) * polyH (m - 1)) := by
      intro m
      match m with
      | 0 => simp [polyP_zero]
      | 1 => simp [polyP_one, polyP_zero, polyH_zero, treeY_zero]
      | k + 2 =>
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          show k + 2 ≠ 1 by omega, show k + 2 - 1 = k + 1 by omega]
        rw [zero_add]
        exact polyP_recurrence k
    have hev := congr_arg (fun F => evalPS F u0) (funext hpoly)
    rw [evalPS_mul_const_poly] at hev
    simp only [evalPS_add, evalPS_sub] at hev
    have h1 : evalPS (fun m => if m = 1 then (Polynomial.X - 1 : Polynomial ℚ) * Polynomial.X ^ 2 else 0) u0 =
        (u0 - 1) * (X * u0 ^ 2) := by
      ext k
      rw [coeff_evalPS]
      have hterm : ∀ m ∈ Finset.range (k + 1),
          PowerSeries.coeff (k - m)
            (Polynomial.aeval u0 (if m = 1 then (Polynomial.X - 1 : Polynomial ℚ) * Polynomial.X ^ 2 else 0)) =
          if m = 1 then PowerSeries.coeff (k - 1) ((u0 - 1) * u0 ^ 2) else 0 := by
        intro m _
        split_ifs with hm
        · subst hm; simp
        · simp
      rw [Finset.sum_congr rfl hterm]
      cases k with
      | zero => simp [PowerSeries.coeff_mul]
      | succ j =>
        have hmem : (1 : ℕ) ∈ Finset.range (j + 2) := by simp
        rw [Finset.sum_ite_eq' _ _ _, if_pos hmem]
        have hrw : (u0 - 1) * (X * u0 ^ 2) = X * ((u0 - 1) * u0 ^ 2) := by ring
        rw [hrw, coeff_succ_X_mul]
        simp
    have h2 : evalPS (fun m => if m = 0 then 0 else (Polynomial.X : Polynomial ℚ) ^ 2 * polyP (m - 1)) u0 =
        X * (u0 ^ 2 * P0) := by
      rw [evalPS_shift (fun m => (Polynomial.X : Polynomial ℚ) ^ 2 * polyP m) u0,
        evalPS_mul_const_poly]
      simp [P0]
    have h3 : evalPS (fun m => if m = 0 then 0 else (Polynomial.X : Polynomial ℚ) ^ 2 * Polynomial.C (treeY (m - 1) : ℚ)) u0 =
        X * (u0 ^ 2 * Yt) := by
      rw [evalPS_shift (fun m => (Polynomial.X : Polynomial ℚ) ^ 2 * Polynomial.C (treeY m : ℚ)) u0,
        evalPS_mul_const_poly, evalPS_C]
      simp [Yt]
    have h4 : evalPS (fun m => if m = 0 then 0 else (Polynomial.X - 1 : Polynomial ℚ) * polyH (m - 1)) u0 =
        X * ((u0 - 1) * H0) := by
      rw [evalPS_shift (fun m => (Polynomial.X - 1 : Polynomial ℚ) * polyH m) u0,
        evalPS_mul_const_poly]
      simp [H0]
    rw [h1, h2, h3, h4] at hev
    simp only [map_sub, Polynomial.aeval_X, map_one] at hev
    linear_combination hev
  -- Identity 2 in PowerSeries ℚ:
  -- (u0 - 1) * H0 = X * u0^2 * H0 - u0^2 * Yt + P0 + X * (u0 - 2) * H0
  have hEq2 : (u0 - 1) * H0 =
      X * u0 ^ 2 * H0 - u0 ^ 2 * Yt + P0 + X * (u0 - 2) * H0 := by
    have hpoly : ∀ m,
        (Polynomial.X - 1 : Polynomial ℚ) * polyH m =
        (if m = 0 then 0 else Polynomial.X ^ 2 * polyH (m - 1)) -
        Polynomial.X ^ 2 * Polynomial.C (treeY m : ℚ) +
        polyP m +
        (if m = 0 then 0 else (Polynomial.X - 2) * polyH (m - 1)) := by
      intro m
      match m with
      | 0 => simp [polyH_zero, polyP_zero, treeY_zero]
      | 1 => simp [polyH_one, polyH_zero, polyP_one, treeY_one]
      | k + 2 =>
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          show k + 2 - 1 = k + 1 by omega]
        exact polyH_recurrence k
    have hev := congr_arg (fun F => evalPS F u0) (funext hpoly)
    rw [evalPS_mul_const_poly] at hev
    simp only [evalPS_add, evalPS_sub] at hev
    have h1 : evalPS (fun m => if m = 0 then 0 else (Polynomial.X : Polynomial ℚ) ^ 2 * polyH (m - 1)) u0 =
        X * (u0 ^ 2 * H0) := by
      rw [evalPS_shift (fun m => (Polynomial.X : Polynomial ℚ) ^ 2 * polyH m) u0,
        evalPS_mul_const_poly]
      simp [H0]
    have h2 : evalPS (fun m => (Polynomial.X : Polynomial ℚ) ^ 2 * Polynomial.C (treeY m : ℚ)) u0 =
        u0 ^ 2 * Yt := by
      rw [evalPS_mul_const_poly, evalPS_C]
      simp [Yt]
    have h3 : evalPS (fun m => if m = 0 then 0 else (Polynomial.X - 2 : Polynomial ℚ) * polyH (m - 1)) u0 =
        X * ((u0 - 2) * H0) := by
      rw [evalPS_shift (fun m => (Polynomial.X - 2 : Polynomial ℚ) * polyH m) u0,
        evalPS_mul_const_poly]
      simp [H0, map_ofNat]
    rw [h1, h2, h3] at hev
    simp only [map_sub, Polynomial.aeval_X, map_one] at hev
    linear_combination hev
  -- Combine hEq1, hEq2, and hker to get u0^2 * (u0 - 1) * (X - Yt * (1 - X * (u0 + 1))) = 0
  have hcomb : u0 ^ 2 * (u0 - 1) * (X - Yt * (1 - X * (u0 + 1))) = 0 := by
    linear_combination -hEq1 - (u0 - 1 - X * u0 ^ 2) * hEq2 + (u0 - 1) * H0 * hker
  have hu0_ne : (u0 : PowerSeries ℚ) ≠ 0 := by
    intro h; rw [h, map_zero] at hu0_0; norm_num at hu0_0
  have hu0m1_ne : (u0 - 1 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have hc := congr_arg (PowerSeries.coeff 1) h
    simp at hc
    exact hu0_1 hc
  have hfac : X - Yt * (1 - X * (u0 + 1)) = 0 := by
    rcases mul_eq_zero.mp hcomb with h1 | h2
    · exfalso
      rcases mul_eq_zero.mp h1 with h1a | h1b
      · exact pow_ne_zero 2 hu0_ne h1a
      · exact hu0m1_ne h1b
    · exact h2
  have hYt_eq : Yt = X * A := by
    have h1 : Yt * (1 - X * (u0 + 1)) = X := by linear_combination -hfac
    calc Yt = Yt * (A * (1 - X * (u0 + 1))) := by rw [hA_rel, mul_one]
      _ = (Yt * (1 - X * (u0 + 1))) * A := by ring
      _ = X * A := by rw [h1]
  have hc := congr_arg (PowerSeries.coeff (n + 1)) hYt_eq
  simpa [Yt, coeff_succ_X_mul] using hc

end GeneratingTree

/-! ## Section 3: Rightmost-append generating tree for S1 and S3 -/

section AppendTree

/-- Append a new rightmost value `v : Fin (m + 1)` to a permutation `σ : Equiv.Perm (Fin m)`,
shifting existing values `≥ v` up by `1`. -/
def appendPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) (v : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases v (fun i : Fin m => v.succAbove (σ i))
  invFun := v.succAboveCases (Fin.last m) (fun j : Fin m => (σ.symm j).castSucc)
  left_inv i := by
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv y := by
    refine v.succAboveCases ?_ ?_ y
    · simp
    · intro j; simp

lemma appendPerm_castSucc {m : ℕ} (σ : Equiv.Perm (Fin m)) (v : Fin (m + 1)) (i : Fin m) :
    appendPerm σ v i.castSucc = v.succAbove (σ i) := by
  simp [appendPerm]

lemma appendPerm_last {m : ℕ} (σ : Equiv.Perm (Fin m)) (v : Fin (m + 1)) :
    appendPerm σ v (Fin.last m) = v := by
  simp [appendPerm]

lemma appendPerm_lt_castSucc_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) (v : Fin (m + 1))
    (i j : Fin m) :
    appendPerm σ v i.castSucc < appendPerm σ v j.castSucc ↔ σ i < σ j := by
  rw [appendPerm_castSucc, appendPerm_castSucc]
  exact Fin.strictMono_succAbove v |>.lt_iff_lt

lemma appendPerm_castSucc_lt_last_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) (v : Fin (m + 1))
    (i : Fin m) :
    appendPerm σ v i.castSucc < appendPerm σ v (Fin.last m) ↔ (σ i).val < v.val := by
  rw [appendPerm_castSucc, appendPerm_last]
  exact Fin.succAbove_lt_iff_castSucc_lt (p := v) (i := σ i)

lemma appendPerm_last_lt_castSucc_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) (v : Fin (m + 1))
    (i : Fin m) :
    appendPerm σ v (Fin.last m) < appendPerm σ v i.castSucc ↔ v.val ≤ (σ i).val := by
  rw [appendPerm_castSucc, appendPerm_last]
  exact Fin.lt_succAbove_iff_le_castSucc (p := v) (i := σ i)

lemma appendPerm_injective (m : ℕ) :
    Function.Injective (fun p : Equiv.Perm (Fin m) × Fin (m + 1) => appendPerm p.1 p.2) := by
  intro ⟨σ₁, v₁⟩ ⟨σ₂, v₂⟩ h
  have hv : v₁ = v₂ := by
    have := Equiv.congr_fun h (Fin.last m)
    simpa [appendPerm_last] using this
  subst hv
  refine Prod.ext ?_ rfl
  ext i
  have := Equiv.congr_fun h i.castSucc
  rw [appendPerm_castSucc, appendPerm_castSucc] at this
  exact congr_arg Fin.val ((Fin.succAbove_right_injective (p := v₁)) this)

noncomputable def appendPermEquiv (m : ℕ) :
    Equiv.Perm (Fin m) × Fin (m + 1) ≃ Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨appendPerm_injective m, by
      simp [Fintype.card_perm, Nat.factorial_succ, mul_comm]⟩)

lemma contains_of_appendPerm {m k : ℕ} {σ : Equiv.Perm (Fin m)} {v : Fin (m + 1)}
    {π : Fin k → ℕ} (h : Contains σ π) : Contains (appendPerm σ v) π := by
  rcases h with ⟨f, hf, hord⟩
  refine ⟨fun i => (f i).castSucc, fun i j hij => Fin.castSucc_lt_castSucc_iff.mpr (hf hij), ?_⟩
  intro i j
  rw [appendPerm_lt_castSucc_iff]
  exact hord i j

/-! ### Explicit pattern-containment equivalences -/

lemma contains_2134_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Contains σ ![2, 1, 3, 4] ↔
    ∃ i j k l : Fin m, i < j ∧ j < k ∧ k < l ∧ σ j < σ i ∧ σ i < σ k ∧ σ k < σ l := by
  constructor
  · rintro ⟨f, hf, hord⟩
    refine ⟨f 0, f 1, f 2, f 3, hf (by decide), hf (by decide), hf (by decide), ?_, ?_, ?_⟩
    · exact (hord 1 0).mpr (by decide)
    · exact (hord 0 2).mpr (by decide)
    · exact (hord 2 3).mpr (by decide)
  · rintro ⟨i, j, k, l, hij, hjk, hkl, h1, h2, h3⟩
    have hij' : i.val < j.val := hij
    have hjk' : j.val < k.val := hjk
    have hkl' : k.val < l.val := hkl
    have h1' : (σ j).val < (σ i).val := h1
    have h2' : (σ i).val < (σ k).val := h2
    have h3' : (σ k).val < (σ l).val := h3
    refine ⟨![i, j, k, l], ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp [-Fin.val_fin_lt, Fin.lt_def] at hab ⊢ <;> omega
    · intro a b
      fin_cases a <;> fin_cases b <;> simp [-Fin.val_fin_lt, Fin.lt_def] <;> omega

lemma contains_2143_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Contains σ ![2, 1, 4, 3] ↔
    ∃ i j k l : Fin m, i < j ∧ j < k ∧ k < l ∧ σ j < σ i ∧ σ i < σ l ∧ σ l < σ k := by
  constructor
  · rintro ⟨f, hf, hord⟩
    refine ⟨f 0, f 1, f 2, f 3, hf (by decide), hf (by decide), hf (by decide), ?_, ?_, ?_⟩
    · exact (hord 1 0).mpr (by decide)
    · exact (hord 0 3).mpr (by decide)
    · exact (hord 3 2).mpr (by decide)
  · rintro ⟨i, j, k, l, hij, hjk, hkl, h1, h2, h3⟩
    have hij' : i.val < j.val := hij
    have hjk' : j.val < k.val := hjk
    have hkl' : k.val < l.val := hkl
    have h1' : (σ j).val < (σ i).val := h1
    have h2' : (σ i).val < (σ l).val := h2
    have h3' : (σ l).val < (σ k).val := h3
    refine ⟨![i, j, k, l], ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp [-Fin.val_fin_lt, Fin.lt_def] at hab ⊢ <;> omega
    · intro a b
      fin_cases a <;> fin_cases b <;> simp [-Fin.val_fin_lt, Fin.lt_def] <;> omega

lemma contains_3124_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Contains σ ![3, 1, 2, 4] ↔
    ∃ i j k l : Fin m, i < j ∧ j < k ∧ k < l ∧ σ j < σ k ∧ σ k < σ i ∧ σ i < σ l := by
  constructor
  · rintro ⟨f, hf, hord⟩
    refine ⟨f 0, f 1, f 2, f 3, hf (by decide), hf (by decide), hf (by decide), ?_, ?_, ?_⟩
    · exact (hord 1 2).mpr (by decide)
    · exact (hord 2 0).mpr (by decide)
    · exact (hord 0 3).mpr (by decide)
  · rintro ⟨i, j, k, l, hij, hjk, hkl, h1, h2, h3⟩
    have hij' : i.val < j.val := hij
    have hjk' : j.val < k.val := hjk
    have hkl' : k.val < l.val := hkl
    have h1' : (σ j).val < (σ k).val := h1
    have h2' : (σ k).val < (σ i).val := h2
    have h3' : (σ i).val < (σ l).val := h3
    refine ⟨![i, j, k, l], ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp [-Fin.val_fin_lt, Fin.lt_def] at hab ⊢ <;> omega
    · intro a b
      fin_cases a <;> fin_cases b <;> simp [-Fin.val_fin_lt, Fin.lt_def] <;> omega

lemma contains_42153_or_24153_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (Contains σ ![4, 2, 1, 5, 3] ∨ Contains σ ![2, 4, 1, 5, 3]) ↔
    ∃ i₁ i₂ j k l : Fin m, i₁ < j ∧ i₂ < j ∧ j < k ∧ k < l ∧
      σ j < σ i₁ ∧ σ i₁ < σ l ∧ σ l < σ i₂ ∧ σ i₂ < σ k := by
  constructor
  · rintro (⟨f, hf, hord⟩ | ⟨f, hf, hord⟩)
    · refine ⟨f 1, f 0, f 2, f 3, f 4, hf (by decide), hf (by decide), hf (by decide), hf (by decide),
        (hord 2 1).mpr (by decide), (hord 1 4).mpr (by decide),
        (hord 4 0).mpr (by decide), (hord 0 3).mpr (by decide)⟩
    · refine ⟨f 0, f 1, f 2, f 3, f 4, hf (by decide), hf (by decide), hf (by decide), hf (by decide),
        (hord 2 0).mpr (by decide), (hord 0 4).mpr (by decide),
        (hord 4 1).mpr (by decide), (hord 1 3).mpr (by decide)⟩
  · rintro ⟨i₁, i₂, j, k, l, hi₁j, hi₂j, hjk, hkl, h1, h2, h3, h4⟩
    have hi₁j' : i₁.val < j.val := hi₁j
    have hi₂j' : i₂.val < j.val := hi₂j
    have hjk' : j.val < k.val := hjk
    have hkl' : k.val < l.val := hkl
    have h1' : (σ j).val < (σ i₁).val := h1
    have h2' : (σ i₁).val < (σ l).val := h2
    have h3' : (σ l).val < (σ i₂).val := h3
    have h4' : (σ i₂).val < (σ k).val := h4
    have hne : i₁ ≠ i₂ := by
      intro heq; subst heq; exact absurd (lt_trans h2 h3) (lt_irrefl _)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : i₁.val < i₂.val := hlt
      right
      refine ⟨![i₁, i₂, j, k, l], ?_, ?_⟩
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp [-Fin.val_fin_lt, Fin.lt_def] at hab ⊢ <;> omega
      · intro a b
        fin_cases a <;> fin_cases b <;> simp [-Fin.val_fin_lt, Fin.lt_def] <;> omega
    · have hgt' : i₂.val < i₁.val := hgt
      left
      refine ⟨![i₂, i₁, j, k, l], ?_, ?_⟩
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp [-Fin.val_fin_lt, Fin.lt_def] at hab ⊢ <;> omega
      · intro a b
        fin_cases a <;> fin_cases b <;> simp [-Fin.val_fin_lt, Fin.lt_def] <;> omega

lemma contains_42135_or_24135_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (Contains σ ![4, 2, 1, 3, 5] ∨ Contains σ ![2, 4, 1, 3, 5]) ↔
    ∃ i₁ i₂ j k l : Fin m, i₁ < j ∧ i₂ < j ∧ j < k ∧ k < l ∧
      σ j < σ i₁ ∧ σ i₁ < σ k ∧ σ k < σ i₂ ∧ σ i₂ < σ l := by
  constructor
  · rintro (⟨f, hf, hord⟩ | ⟨f, hf, hord⟩)
    · refine ⟨f 1, f 0, f 2, f 3, f 4, hf (by decide), hf (by decide), hf (by decide), hf (by decide),
        (hord 2 1).mpr (by decide), (hord 1 3).mpr (by decide),
        (hord 3 0).mpr (by decide), (hord 0 4).mpr (by decide)⟩
    · refine ⟨f 0, f 1, f 2, f 3, f 4, hf (by decide), hf (by decide), hf (by decide), hf (by decide),
        (hord 2 0).mpr (by decide), (hord 0 3).mpr (by decide),
        (hord 3 1).mpr (by decide), (hord 1 4).mpr (by decide)⟩
  · rintro ⟨i₁, i₂, j, k, l, hi₁j, hi₂j, hjk, hkl, h1, h2, h3, h4⟩
    have hi₁j' : i₁.val < j.val := hi₁j
    have hi₂j' : i₂.val < j.val := hi₂j
    have hjk' : j.val < k.val := hjk
    have hkl' : k.val < l.val := hkl
    have h1' : (σ j).val < (σ i₁).val := h1
    have h2' : (σ i₁).val < (σ k).val := h2
    have h3' : (σ k).val < (σ i₂).val := h3
    have h4' : (σ i₂).val < (σ l).val := h4
    have hne : i₁ ≠ i₂ := by
      intro heq; subst heq; exact absurd (lt_trans h2 h3) (lt_irrefl _)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : i₁.val < i₂.val := hlt
      right
      refine ⟨![i₁, i₂, j, k, l], ?_, ?_⟩
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp [-Fin.val_fin_lt, Fin.lt_def] at hab ⊢ <;> omega
      · intro a b
        fin_cases a <;> fin_cases b <;> simp [-Fin.val_fin_lt, Fin.lt_def] <;> omega
    · have hgt' : i₂.val < i₁.val := hgt
      left
      refine ⟨![i₂, i₁, j, k, l], ?_, ?_⟩
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp [-Fin.val_fin_lt, Fin.lt_def] at hab ⊢ <;> omega
      · intro a b
        fin_cases a <;> fin_cases b <;> simp [-Fin.val_fin_lt, Fin.lt_def] <;> omega

/-! ### Parameters `aParam` and `cParam` and their append transition -/

open Classical in
def has213 {m : ℕ} (σ : Equiv.Perm (Fin m)) : Prop :=
  ∃ i j k : Fin m, i < j ∧ j < k ∧ σ j < σ i ∧ σ i < σ k

open Classical in
noncomputable def aParam {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ :=
  if h : has213 σ then
    Nat.find (show ∃ x, ∃ i j k : Fin m, i < j ∧ j < k ∧ σ j < σ i ∧ σ i < σ k ∧ (σ i).val + 1 = x by
      rcases h with ⟨i, j, k, h1, h2, h3, h4⟩; exact ⟨(σ i).val + 1, i, j, k, h1, h2, h3, h4, rfl⟩)
  else m

open Classical in
noncomputable def cParam {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ :=
  Nat.find (show ∃ x, (∃ i j : Fin m, i < j ∧ σ j < σ i ∧ (σ i).val + 1 = x) ∨ x = m + 1 from
    ⟨m + 1, Or.inr rfl⟩)

lemma aParam_le_m {m : ℕ} (σ : Equiv.Perm (Fin m)) : aParam σ ≤ m := by
  unfold aParam
  split_ifs with h
  · obtain ⟨i, j, k, _, _, _, h4, hx⟩ := Nat.find_spec (show ∃ x, ∃ i j k : Fin m,
      i < j ∧ j < k ∧ σ j < σ i ∧ σ i < σ k ∧ (σ i).val + 1 = x by
      rcases h with ⟨i, j, k, h1, h2, h3, h4⟩; exact ⟨(σ i).val + 1, i, j, k, h1, h2, h3, h4, rfl⟩)
    omega
  · exact le_refl m

lemma aParam_pos {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin m)) : 1 ≤ aParam σ := by
  unfold aParam
  split_ifs with h
  · obtain ⟨i, j, k, _, _, _, _, hx⟩ := Nat.find_spec (show ∃ x, ∃ i j k : Fin m,
      i < j ∧ j < k ∧ σ j < σ i ∧ σ i < σ k ∧ (σ i).val + 1 = x by
      rcases h with ⟨i, j, k, h1, h2, h3, h4⟩; exact ⟨(σ i).val + 1, i, j, k, h1, h2, h3, h4, rfl⟩)
    omega
  · exact hm

lemma aParam_le_of_213 {m : ℕ} {σ : Equiv.Perm (Fin m)} {i j k : Fin m}
    (hij : i < j) (hjk : j < k) (hji : σ j < σ i) (hik : σ i < σ k) :
    aParam σ ≤ (σ i).val + 1 := by
  have h : has213 σ := ⟨i, j, k, hij, hjk, hji, hik⟩
  unfold aParam
  rw [dif_pos h]
  exact Nat.find_min' _ ⟨i, j, k, hij, hjk, hji, hik, rfl⟩

open Classical in
lemma aParam_witness {m : ℕ} {σ : Equiv.Perm (Fin m)} (h : has213 σ) :
    ∃ i j k : Fin m, i < j ∧ j < k ∧ σ j < σ i ∧ σ i < σ k ∧ (σ i).val + 1 = aParam σ := by
  unfold aParam
  rw [dif_pos h]
  exact Nat.find_spec (show ∃ x, ∃ i j k : Fin m, i < j ∧ j < k ∧ σ j < σ i ∧ σ i < σ k ∧ (σ i).val + 1 = x by
    rcases h with ⟨i, j, k, h1, h2, h3, h4⟩; exact ⟨(σ i).val + 1, i, j, k, h1, h2, h3, h4, rfl⟩)

lemma cParam_le_of_21 {m : ℕ} {σ : Equiv.Perm (Fin m)} {i j : Fin m}
    (hij : i < j) (hji : σ j < σ i) : cParam σ ≤ (σ i).val + 1 := by
  unfold cParam
  exact Nat.find_min' _ (Or.inl ⟨i, j, hij, hji, rfl⟩)

lemma cParam_le_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) : cParam σ ≤ m + 1 := by
  unfold cParam
  exact Nat.find_min' _ (Or.inr rfl)

lemma cParam_ge_two {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin m)) : 2 ≤ cParam σ := by
  unfold cParam
  rcases Nat.find_spec (show ∃ x, (∃ i j : Fin m, i < j ∧ σ j < σ i ∧ (σ i).val + 1 = x) ∨ x = m + 1
    from ⟨m + 1, Or.inr rfl⟩) with ⟨i, j, _, hji, hx⟩ | hx
  · have : 0 < (σ i).val := Nat.zero_lt_of_lt hji
    omega
  · omega

lemma cParam_le_aParam_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) : cParam σ ≤ aParam σ + 1 := by
  by_cases h : has213 σ
  · obtain ⟨i, j, k, hij, _, hji, _, hx⟩ := aParam_witness h
    have hc := cParam_le_of_21 hij hji
    omega
  · have ha : aParam σ = m := by unfold aParam; rw [dif_neg h]
    rw [ha]
    exact cParam_le_succ σ

lemma cParam_witness {m : ℕ} {σ : Equiv.Perm (Fin m)} (hlt : cParam σ ≤ m) :
    ∃ i j : Fin m, i < j ∧ σ j < σ i ∧ (σ i).val + 1 = cParam σ := by
  unfold cParam at hlt ⊢
  rcases Nat.find_spec (show ∃ x, (∃ i j : Fin m, i < j ∧ σ j < σ i ∧ (σ i).val + 1 = x) ∨ x = m + 1
    from ⟨m + 1, Or.inr rfl⟩) with h | heq
  · exact h
  · omega

lemma le_succAbove_val {m : ℕ} (v : Fin (m + 1)) (x : Fin m) :
    x.val ≤ (v.succAbove x).val := by
  by_cases h : x.castSucc < v
  · rw [Fin.succAbove_of_castSucc_lt v x h]; simp
  · rw [Fin.succAbove_of_le_castSucc v x (not_lt.mp h)]; simp

lemma aParam_cParam_append_le {m : ℕ} (σ : Equiv.Perm (Fin m)) (v : Fin (m + 1))
    (hv : v.val + 1 ≤ cParam σ) :
    aParam (appendPerm σ v) = aParam σ + 1 ∧ cParam (appendPerm σ v) = v.val + 2 := by
  -- First, appending v ≤ cParam σ creates NO new 213 ending at Fin.last m.
  have hno_new_213 : ∀ i j : Fin m, i < j → σ j < σ i → v.val ≤ (σ i).val := by
    intro i j hij hji
    have hc := cParam_le_of_21 hij hji
    omega
  have ha_eq : aParam (appendPerm σ v) = aParam σ + 1 := by
    by_cases h213 : has213 σ
    · have h213' : has213 (appendPerm σ v) := by
        rcases h213 with ⟨i, j, k, hij, hjk, hji, hik⟩
        refine ⟨i.castSucc, j.castSucc, k.castSucc,
          Fin.castSucc_lt_castSucc_iff.mpr hij, Fin.castSucc_lt_castSucc_iff.mpr hjk, ?_, ?_⟩
        · exact (appendPerm_lt_castSucc_iff σ v j i).mpr hji
        · exact (appendPerm_lt_castSucc_iff σ v i k).mpr hik
      apply le_antisymm
      · obtain ⟨i, j, k, hij, hjk, hji, hik, hx⟩ := aParam_witness h213
        have hle := aParam_le_of_213 (σ := appendPerm σ v)
          (Fin.castSucc_lt_castSucc_iff.mpr hij) (Fin.castSucc_lt_castSucc_iff.mpr hjk)
          ((appendPerm_lt_castSucc_iff σ v j i).mpr hji)
          ((appendPerm_lt_castSucc_iff σ v i k).mpr hik)
        rw [appendPerm_castSucc] at hle
        have hge : v.val ≤ (σ i).val := hno_new_213 i j hij hji
        have hval : (v.succAbove (σ i)).val = (σ i).val + 1 := by
          rw [Fin.succAbove_of_le_castSucc v (σ i) (by simpa [Fin.le_iff_val_le_val] using hge)]
          simp
        rw [hval] at hle
        omega
      · obtain ⟨i', j', k', hij', hjk', hji', hik', hx'⟩ := aParam_witness h213'
        have hi_lt : i'.val < m := by omega
        have hj_lt : j'.val < m := by omega
        set i : Fin m := ⟨i'.val, hi_lt⟩
        set j : Fin m := ⟨j'.val, hj_lt⟩
        have hi_eq : i' = i.castSucc := Fin.ext rfl
        have hj_eq : j' = j.castSucc := Fin.ext rfl
        simp only [hi_eq, hj_eq] at hij' hjk' hji' hik' hx'
        have hij : i < j := Fin.castSucc_lt_castSucc_iff.mp hij'
        have hji : σ j < σ i := (appendPerm_lt_castSucc_iff σ v j i).mp hji'
        have hge : v.val ≤ (σ i).val := hno_new_213 i j hij hji
        -- k' cannot be Fin.last m since then (σ i).val < v.val, contradicting hge!
        have hk_lt : k'.val < m := by
          by_contra hnot
          have hk_eq : k' = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
          rw [hk_eq, appendPerm_castSucc_lt_last_iff] at hik'
          omega
        set k : Fin m := ⟨k'.val, hk_lt⟩
        have hk_eq : k' = k.castSucc := Fin.ext rfl
        simp only [hk_eq] at hjk' hik'
        have hjk : j < k := Fin.castSucc_lt_castSucc_iff.mp hjk'
        have hik : σ i < σ k := (appendPerm_lt_castSucc_iff σ v i k).mp hik'
        have hle := aParam_le_of_213 hij hjk hji hik
        rw [appendPerm_castSucc] at hx'
        have hval : (v.succAbove (σ i)).val = (σ i).val + 1 := by
          rw [Fin.succAbove_of_le_castSucc v (σ i) (by simpa [Fin.le_iff_val_le_val] using hge)]
          simp
        rw [hval] at hx'
        omega
    · have hno213' : ¬ has213 (appendPerm σ v) := by
        rintro ⟨i', j', k', hij', hjk', hji', hik'⟩
        have hi_lt : i'.val < m := by omega
        have hj_lt : j'.val < m := by omega
        set i : Fin m := ⟨i'.val, hi_lt⟩
        set j : Fin m := ⟨j'.val, hj_lt⟩
        have hi_eq : i' = i.castSucc := Fin.ext rfl
        have hj_eq : j' = j.castSucc := Fin.ext rfl
        simp only [hi_eq, hj_eq] at hij' hjk' hji' hik'
        have hij : i < j := Fin.castSucc_lt_castSucc_iff.mp hij'
        have hji : σ j < σ i := (appendPerm_lt_castSucc_iff σ v j i).mp hji'
        have hge : v.val ≤ (σ i).val := hno_new_213 i j hij hji
        have hk_lt : k'.val < m := by
          by_contra hnot
          have hk_eq : k' = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
          rw [hk_eq, appendPerm_castSucc_lt_last_iff] at hik'
          omega
        set k : Fin m := ⟨k'.val, hk_lt⟩
        have hk_eq : k' = k.castSucc := Fin.ext rfl
        simp only [hk_eq] at hjk' hik'
        exact h213 ⟨i, j, k, hij, Fin.castSucc_lt_castSucc_iff.mp hjk', hji,
          (appendPerm_lt_castSucc_iff σ v i k).mp hik'⟩
      unfold aParam
      rw [dif_neg hno213', dif_neg h213]
  have hc_eq : cParam (appendPerm σ v) = v.val + 2 := by
    apply le_antisymm
    · by_cases hvm : v.val < m
      · set u : Fin m := ⟨v.val, hvm⟩
        set i : Fin m := σ.symm u
        have hσi : σ i = u := σ.apply_symm_apply u
        have hlt : appendPerm σ v (Fin.last m) < appendPerm σ v i.castSucc := by
          rw [appendPerm_last_lt_castSucc_iff, hσi]
        have hle := cParam_le_of_21 (Fin.castSucc_lt_last i) hlt
        rw [appendPerm_castSucc, hσi] at hle
        have hval : (v.succAbove u).val = v.val + 1 := by
          rw [Fin.succAbove_of_le_castSucc v u (by simp [u])]
          simp [u]
        rw [hval] at hle
        exact hle
      · have hveq : v.val = m := by omega
        have hle := cParam_le_succ (appendPerm σ v)
        omega
    · by_contra hlt
      push Not at hlt
      have hle_m1 : cParam (appendPerm σ v) ≤ m + 1 := by omega
      obtain ⟨i', j', hij', hji', hx'⟩ := cParam_witness hle_m1
      have hi_lt : i'.val < m := by omega
      set i : Fin m := ⟨i'.val, hi_lt⟩
      have hi_eq : i' = i.castSucc := Fin.ext rfl
      simp only [hi_eq] at hij' hji' hx'
      by_cases hj_lt : j'.val < m
      · set j : Fin m := ⟨j'.val, hj_lt⟩
        have hj_eq : j' = j.castSucc := Fin.ext rfl
        simp only [hj_eq] at hij' hji'
        have hij : i < j := Fin.castSucc_lt_castSucc_iff.mp hij'
        have hji : σ j < σ i := (appendPerm_lt_castSucc_iff σ v j i).mp hji'
        have hge : v.val ≤ (σ i).val := hno_new_213 i j hij hji
        rw [appendPerm_castSucc] at hx'
        have hval : (v.succAbove (σ i)).val = (σ i).val + 1 := by
          rw [Fin.succAbove_of_le_castSucc v (σ i) (by simpa [Fin.le_iff_val_le_val] using hge)]
          simp
        rw [hval] at hx'
        omega
      · have hj_eq : j' = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        rw [hj_eq, appendPerm_last_lt_castSucc_iff] at hji'
        rw [appendPerm_castSucc] at hx'
        have hval : (v.succAbove (σ i)).val = (σ i).val + 1 := by
          rw [Fin.succAbove_of_le_castSucc v (σ i) (by simpa [Fin.le_iff_val_le_val] using hji')]
          simp
        rw [hval] at hx'
        omega
  exact ⟨ha_eq, hc_eq⟩

lemma aParam_cParam_append_gt {m : ℕ} (σ : Equiv.Perm (Fin m)) (v : Fin (m + 1))
    (hv : cParam σ < v.val + 1) :
    aParam (appendPerm σ v) = cParam σ ∧ cParam (appendPerm σ v) = cParam σ := by
  have hc_le : cParam σ ≤ m := by omega
  obtain ⟨i₀, j₀, hi₀j₀, hσj₀i₀, hσi₀⟩ := cParam_witness hc_le
  have hσi₀_lt : (σ i₀).val < v.val := by omega
  have hval_i₀ : (v.succAbove (σ i₀)).val = (σ i₀).val := by
    rw [Fin.succAbove_of_castSucc_lt v (σ i₀) (by simpa [Fin.lt_def] using hσi₀_lt)]
    simp
  have h213_new : has213 (appendPerm σ v) := by
    refine ⟨i₀.castSucc, j₀.castSucc, Fin.last m,
      Fin.castSucc_lt_castSucc_iff.mpr hi₀j₀, Fin.castSucc_lt_last j₀,
      (appendPerm_lt_castSucc_iff σ v j₀ i₀).mpr hσj₀i₀,
      (appendPerm_castSucc_lt_last_iff σ v i₀).mpr hσi₀_lt⟩
  have ha_le : aParam (appendPerm σ v) ≤ cParam σ := by
    have hle := aParam_le_of_213 (σ := appendPerm σ v)
      (Fin.castSucc_lt_castSucc_iff.mpr hi₀j₀) (Fin.castSucc_lt_last j₀)
      ((appendPerm_lt_castSucc_iff σ v j₀ i₀).mpr hσj₀i₀)
      ((appendPerm_castSucc_lt_last_iff σ v i₀).mpr hσi₀_lt)
    rw [appendPerm_castSucc, hval_i₀] at hle
    omega
  have hc_ge : cParam σ ≤ cParam (appendPerm σ v) := by
    by_contra hlt
    push Not at hlt
    have hle_m1 : cParam (appendPerm σ v) ≤ m + 1 := by omega
    obtain ⟨i', j', hij', hji', hx'⟩ := cParam_witness hle_m1
    have hi_lt : i'.val < m := by omega
    set i : Fin m := ⟨i'.val, hi_lt⟩
    have hi_eq : i' = i.castSucc := Fin.ext rfl
    simp only [hi_eq] at hij' hji' hx'
    by_cases hj_lt : j'.val < m
    · set j : Fin m := ⟨j'.val, hj_lt⟩
      have hj_eq : j' = j.castSucc := Fin.ext rfl
      simp only [hj_eq] at hij' hji'
      have hc := cParam_le_of_21 (Fin.castSucc_lt_castSucc_iff.mp hij')
        ((appendPerm_lt_castSucc_iff σ v j i).mp hji')
      rw [appendPerm_castSucc] at hx'
      have hge_val : (σ i).val ≤ (v.succAbove (σ i)).val := le_succAbove_val v (σ i)
      omega
    · have hj_eq : j' = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      rw [hj_eq, appendPerm_last_lt_castSucc_iff] at hji'
      rw [appendPerm_castSucc] at hx'
      have hge_val : (σ i).val ≤ (v.succAbove (σ i)).val := le_succAbove_val v (σ i)
      omega
  have hc_le_a : cParam (appendPerm σ v) ≤ aParam (appendPerm σ v) := by
    obtain ⟨i', j', _, hij', _, hji', _, hx'⟩ := aParam_witness h213_new
    have hc := cParam_le_of_21 hij' hji'
    omega
  exact ⟨by omega, by omega⟩

/-! ### Abstract generating-tree enumeration theorem -/

open Classical in
theorem card_av_eq_treeN (Av : ∀ {m : ℕ}, Equiv.Perm (Fin m) → Prop)
    (h1 : ∀ σ : Equiv.Perm (Fin 1), Av σ)
    (hhered : ∀ {m : ℕ} (σ : Equiv.Perm (Fin m)) (v : Fin (m + 1)),
      Av (appendPerm σ v) → Av σ)
    (hact : ∀ {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin m)), Av σ →
      ∃ b : ℕ, aParam σ < b ∧ b ≤ m + 1 ∧
        ∀ v : Fin (m + 1), Av (appendPerm σ v) ↔ v.val + 1 ≤ aParam σ ∨ v.val + 1 = b) :
    ∀ m ≥ 1, ∀ a c,
      Fintype.card {σ : Equiv.Perm (Fin m) // Av σ ∧ aParam σ = a ∧ cParam σ = c} = treeN m a c := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro a c
    have ha1 : ∀ σ : Equiv.Perm (Fin 1), aParam σ = 1 := by
      intro σ; unfold aParam
      rw [dif_neg]
      rintro ⟨i, j, k, hij, hjk, _, _⟩; omega
    have hc1 : ∀ σ : Equiv.Perm (Fin 1), cParam σ = 2 := by
      intro σ
      apply le_antisymm (cParam_le_succ σ) (cParam_ge_two (le_refl 1) σ)
    simp only [treeN]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      have hcard : Fintype.card {σ : Equiv.Perm (Fin 1) // Av σ ∧ aParam σ = 1 ∧ cParam σ = 2} =
          Fintype.card (Equiv.Perm (Fin 1)) := by
        refine Fintype.card_congr ⟨fun x => x.1, fun σ => ⟨σ, h1 σ, ha1 σ, hc1 σ⟩,
          fun _ => rfl, fun _ => rfl⟩
      rw [hcard, Fintype.card_perm]
      simp
    · rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨σ, _, ha, hc⟩ => h ⟨ha.symm.trans (ha1 σ), hc.symm.trans (hc1 σ)⟩⟩
  | succ m hm ih =>
    intro a' c'
    -- Partition {τ ∈ Perm (Fin (m+1)) // Av τ ∧ aParam τ = a' ∧ cParam τ = c'} via appendPermEquiv m!
    have hbij : Fintype.card {τ : Equiv.Perm (Fin (m + 1)) // Av τ ∧ aParam τ = a' ∧ cParam τ = c'} =
        Fintype.card {p : Equiv.Perm (Fin m) × Fin (m + 1) //
          Av (appendPerm p.1 p.2) ∧ aParam (appendPerm p.1 p.2) = a' ∧ cParam (appendPerm p.1 p.2) = c'} := by
      refine Fintype.card_congr (Equiv.subtypeEquiv (appendPermEquiv m).symm ?_)
      intro τ
      have heq : appendPerm ((appendPermEquiv m).symm τ).1 ((appendPermEquiv m).symm τ).2 = τ :=
        (appendPermEquiv m).apply_symm_apply τ
      simp [heq]
    rw [hbij]
    -- Group by (aParam p.1, cParam p.1):
    have hsum : Fintype.card {p : Equiv.Perm (Fin m) × Fin (m + 1) //
          Av (appendPerm p.1 p.2) ∧ aParam (appendPerm p.1 p.2) = a' ∧ cParam (appendPerm p.1 p.2) = c'} =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => Av σ),
          (Finset.univ.filter (fun v : Fin (m + 1) =>
            Av (appendPerm σ v) ∧ aParam (appendPerm σ v) = a' ∧ cParam (appendPerm σ v) = c')).card := by
      rw [Fintype.card_subtype]
      trans ((Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => Av σ)).biUnion
        (fun σ => (Finset.univ.filter (fun v : Fin (m + 1) =>
          Av (appendPerm σ v) ∧ aParam (appendPerm σ v) = a' ∧ cParam (appendPerm σ v) = c')).map
          ⟨fun v => (σ, v), fun _ _ h => (Prod.mk.inj h).2⟩)).card
      · refine congr_arg Finset.card ?_
        ext ⟨σ, v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · intro h
          exact ⟨σ, hhered σ v h.1, v, h, rfl⟩
        · rintro ⟨σ', _, v', h, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact h
      · rw [Finset.card_biUnion]
        · apply Finset.sum_congr rfl; intro σ _; rw [Finset.card_map]
        · intro σ₁ _ σ₂ _ hne
          simp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro ⟨σ, v⟩ h₁ h₂
          simp only [Finset.mem_map] at h₁ h₂
          rcases h₁ with ⟨_, _, h1eq⟩
          rcases h₂ with ⟨_, _, h2eq⟩
          exact hne ((Prod.mk.inj h1eq).1.trans (Prod.mk.inj h2eq).1.symm)
    -- Wait: let us compute the inner card for each σ with Av σ!
    have hinner : ∀ σ : Equiv.Perm (Fin m), Av σ →
        (Finset.univ.filter (fun v : Fin (m + 1) =>
          Av (appendPerm σ v) ∧ aParam (appendPerm σ v) = a' ∧ cParam (appendPerm σ v) = c')).card =
        (if aParam σ + 1 = a' ∧ 2 ≤ c' ∧ c' ≤ cParam σ + 1 then 1 else 0) +
        (if cParam σ = a' ∧ cParam σ = c' then aParam σ + 1 - cParam σ else 0) := by
      intro σ hσ
      obtain ⟨b, hab, hbm, hvb⟩ := hact hm σ hσ
      have hca : cParam σ ≤ aParam σ + 1 := cParam_le_aParam_succ σ
      have hc2 : 2 ≤ cParam σ := cParam_ge_two hm σ
      -- Split active v into v.val + 1 ≤ cParam σ and cParam σ < v.val + 1
      have hdisj : Disjoint
          (Finset.univ.filter (fun v : Fin (m + 1) =>
            Av (appendPerm σ v) ∧ aParam (appendPerm σ v) = a' ∧ cParam (appendPerm σ v) = c' ∧
            v.val + 1 ≤ cParam σ))
          (Finset.univ.filter (fun v : Fin (m + 1) =>
            Av (appendPerm σ v) ∧ aParam (appendPerm σ v) = a' ∧ cParam (appendPerm σ v) = c' ∧
            cParam σ < v.val + 1)) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        simp only [Finset.mem_filter] at h1 h2
        omega
      have hunion : Finset.univ.filter (fun v : Fin (m + 1) =>
            Av (appendPerm σ v) ∧ aParam (appendPerm σ v) = a' ∧ cParam (appendPerm σ v) = c') =
          Finset.univ.filter (fun v : Fin (m + 1) =>
            Av (appendPerm σ v) ∧ aParam (appendPerm σ v) = a' ∧ cParam (appendPerm σ v) = c' ∧
            v.val + 1 ≤ cParam σ) ∪
          Finset.univ.filter (fun v : Fin (m + 1) =>
            Av (appendPerm σ v) ∧ aParam (appendPerm σ v) = a' ∧ cParam (appendPerm σ v) = c' ∧
            cParam σ < v.val + 1) := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          by_cases hle : v.val + 1 ≤ cParam σ
          · exact Or.inl ⟨h.1, h.2.1, h.2.2, hle⟩
          · exact Or.inr ⟨h.1, h.2.1, h.2.2, by omega⟩
        · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      congr 1
      · -- First part: v.val + 1 ≤ cParam σ -> aParam = aParam σ + 1, cParam = v.val + 2
        have hfilt : Finset.univ.filter (fun v : Fin (m + 1) =>
              Av (appendPerm σ v) ∧ aParam (appendPerm σ v) = a' ∧ cParam (appendPerm σ v) = c' ∧
              v.val + 1 ≤ cParam σ) =
            Finset.univ.filter (fun v : Fin (m + 1) =>
              aParam σ + 1 = a' ∧ v.val + 2 = c' ∧ v.val + 1 ≤ cParam σ) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, ha, hc, hle⟩
            obtain ⟨ha', hc'⟩ := aParam_cParam_append_le σ v hle
            exact ⟨ha'.symm.trans ha, hc'.symm.trans hc, hle⟩
          · rintro ⟨ha, hc, hle⟩
            have hact_v : Av (appendPerm σ v) := by
              rw [hvb]
              by_cases hlt : v.val + 1 ≤ aParam σ
              · exact Or.inl hlt
              · -- Then cParam σ = aParam σ + 1 and v.val + 1 = aParam σ + 1 = m + 1 = b!
                have ha_eq : aParam σ = m := by
                  have hle_m := aParam_le_m σ
                  have hc_le := cParam_le_succ σ
                  by_contra hne
                  -- Wait: if aParam σ < m, then σ has 213, so cParam σ ≤ aParam σ!
                  have h213 : has213 σ := by
                    by_contra hno
                    have : aParam σ = m := by unfold aParam; rw [dif_neg hno]
                    exact hne this
                  obtain ⟨i, j, k, hij, _, hji, _, hx⟩ := aParam_witness h213
                  have := cParam_le_of_21 hij hji
                  omega
                have hbeq : b = m + 1 := by omega
                exact Or.inr (by omega)
            obtain ⟨ha', hc'⟩ := aParam_cParam_append_le σ v hle
            exact ⟨hact_v, ha'.trans ha, hc'.trans hc, hle⟩
        rw [hfilt]
        split_ifs with hcond
        · obtain ⟨ha, hc2', hcc⟩ := hcond
          have hv_lt : c' - 2 < m + 1 := by
            have := cParam_le_succ σ; omega
          refine Finset.card_eq_one.mpr ⟨⟨c' - 2, hv_lt⟩, ?_⟩
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          omega
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _
          intro ⟨ha, hc, hle⟩
          exact hcond ⟨ha, by omega, by omega⟩
      · -- Second part: cParam σ < v.val + 1 -> aParam = cParam σ, cParam = cParam σ
        have hfilt : Finset.univ.filter (fun v : Fin (m + 1) =>
              Av (appendPerm σ v) ∧ aParam (appendPerm σ v) = a' ∧ cParam (appendPerm σ v) = c' ∧
              cParam σ < v.val + 1) =
            Finset.univ.filter (fun v : Fin (m + 1) =>
              cParam σ = a' ∧ cParam σ = c' ∧ cParam σ < v.val + 1 ∧
              (v.val + 1 ≤ aParam σ ∨ v.val + 1 = b)) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hav, ha, hc, hgt⟩
            obtain ⟨ha', hc'⟩ := aParam_cParam_append_gt σ v hgt
            exact ⟨ha'.symm.trans ha, hc'.symm.trans hc, hgt, (hvb v).mp hav⟩
          · rintro ⟨ha, hc, hgt, hactv⟩
            obtain ⟨ha', hc'⟩ := aParam_cParam_append_gt σ v hgt
            exact ⟨(hvb v).mpr hactv, ha'.trans ha, hc'.trans hc, hgt⟩
        rw [hfilt]
        split_ifs with hcond
        · obtain ⟨ha, hc⟩ := hcond
          -- Count v : Fin (m + 1) with cParam σ < v.val + 1 ∧ (v.val + 1 ≤ aParam σ ∨ v.val + 1 = b)
          by_cases hlt : cParam σ ≤ aParam σ
          · have hcard_eq : (Finset.univ.filter (fun v : Fin (m + 1) =>
                cParam σ = a' ∧ cParam σ = c' ∧ cParam σ < v.val + 1 ∧
                (v.val + 1 ≤ aParam σ ∨ v.val + 1 = b))).card =
                (Finset.Icc (cParam σ + 1) (aParam σ) ∪ {b}).card := by
              refine Finset.card_bij (fun v _ => v.val + 1) ?_ ?_ ?_
              · intro v hv
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
                simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
                omega
              · intro v₁ _ v₂ _ h; ext; omega
              · intro x hx
                simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hx
                have hx_pos : 1 ≤ x := by omega
                have hx_le : x ≤ m + 1 := by
                  have := aParam_le_m σ; omega
                refine ⟨⟨x - 1, by omega⟩, ?_, by change x - 1 + 1 = x; omega⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨ha, hc, by change cParam σ < x - 1 + 1; omega, ?_⟩
                rcases hx with ⟨h1, h2⟩ | hx_eq
                · left; change x - 1 + 1 ≤ aParam σ; omega
                · right; change x - 1 + 1 = b; omega
            rw [hcard_eq, Finset.card_union_of_disjoint]
            · simp only [Nat.card_Icc, Finset.card_singleton]; omega
            · rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
          · -- cParam σ = aParam σ + 1, so aParam σ + 1 - cParam σ = 0, and also b = m + 1 = cParam σ?
            -- Wait: if cParam σ = aParam σ + 1, then aParam σ = m (since no 213), so cParam σ = m + 1,
            -- so cParam σ < v.val + 1 is impossible!
            have ha_eq : aParam σ = m := by
              by_contra hne
              have h213 : has213 σ := by
                by_contra hno
                have : aParam σ = m := by unfold aParam; rw [dif_neg hno]
                exact hne this
              obtain ⟨i, j, k, hij, _, hji, _, hx⟩ := aParam_witness h213
              have := cParam_le_of_21 hij hji
              omega
            have hsub : aParam σ + 1 - cParam σ = 0 := by omega
            rw [hsub, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro v _; intro ⟨_, _, hgt, _⟩
            have hc_eq : cParam σ = m + 1 := by omega
            have := v.isLt; omega
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _; intro ⟨ha, hc, _, _⟩; exact hcond ⟨ha, hc⟩
    -- Now combine hsum and hinner and group by (aParam σ, cParam σ)!
    -- Wait: let us finish hsum cleanly using Fintype.card_sigma / Finset.sum_fiberwise
    have hsum' : Fintype.card {p : Equiv.Perm (Fin m) × Fin (m + 1) //
          Av (appendPerm p.1 p.2) ∧ aParam (appendPerm p.1 p.2) = a' ∧ cParam (appendPerm p.1 p.2) = c'} =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => Av σ),
          ((if aParam σ + 1 = a' ∧ 2 ≤ c' ∧ c' ≤ cParam σ + 1 then 1 else 0) +
           (if cParam σ = a' ∧ cParam σ = c' then aParam σ + 1 - cParam σ else 0)) := by
      rw [hsum]
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [Finset.mem_filter] at hσ
      exact hinner σ hσ.2
    rw [hsum', Finset.sum_add_distrib]
    -- Rewrite treeN (m + 1) a' c' using m ≥ 1 (so m = k + 1, m + 1 = k + 2):
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [show k + 1 + 1 = k + 2 from rfl, treeN]
    congr 1
    · -- First sum: count σ with Av σ ∧ aParam σ + 1 = a' ∧ 2 ≤ c' ∧ c' ≤ cParam σ + 1
      split_ifs with hge
      · have hpart : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) => Av σ),
            (if aParam σ + 1 = a' ∧ 2 ≤ c' ∧ c' ≤ cParam σ + 1 then 1 else 0) =
            ∑ c ∈ Finset.Icc (max 2 (c' - 1)) a',
              Fintype.card {σ : Equiv.Perm (Fin (k + 1)) // Av σ ∧ aParam σ = a' - 1 ∧ cParam σ = c} := by
          simp_rw [Fintype.card_subtype]
          rw [← Finset.card_biUnion]
          · rw [Finset.sum_boole, Nat.cast_id]
            refine congr_arg Finset.card ?_
            ext σ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
            constructor
            · rintro ⟨hσ, ha, _, hcc⟩
              refine ⟨cParam σ, ⟨?_, ?_⟩, hσ, by omega, rfl⟩
              · have := cParam_ge_two (by omega : 1 ≤ k + 1) σ; omega
              · have := cParam_le_aParam_succ σ; omega
            · rintro ⟨c, ⟨h1, h2⟩, hσ, ha, rfl⟩
              exact ⟨hσ, by omega, hge.2, by omega⟩
          · intro c₁ _ c₂ _ hne
            simp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro σ h₁ h₂
            simp only [Finset.mem_filter] at h₁ h₂
            exact hne (h₁.2.2.2.symm.trans h₂.2.2.2)
        rw [hpart]
        apply Finset.sum_congr rfl
        intro c _
        exact ih (a' - 1) c
      · apply Finset.sum_eq_zero
        intro σ hσ
        rw [Finset.mem_filter] at hσ
        have ha1 := aParam_pos (by omega : 1 ≤ k + 1) σ
        split_ifs with hc
        · omega
        · rfl
    · -- Second sum: count (aParam σ + 1 - cParam σ) over σ with Av σ ∧ cParam σ = a' ∧ cParam σ = c'
      split_ifs with heq
      · subst heq
        have hpart : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) => Av σ),
            (if cParam σ = a' ∧ cParam σ = a' then aParam σ + 1 - cParam σ else 0) =
            ∑ a ∈ Finset.Icc a' (k + 1),
              (a + 1 - a') * Fintype.card {σ : Equiv.Perm (Fin (k + 1)) // Av σ ∧ aParam σ = a ∧ cParam σ = a'} := by
          trans ∑ a ∈ Finset.Icc a' (k + 1),
              ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) => Av σ ∧ aParam σ = a ∧ cParam σ = a'),
                (if cParam σ = a' ∧ cParam σ = a' then aParam σ + 1 - cParam σ else 0)
          · rw [← Finset.sum_biUnion]
            · symm
              apply Finset.sum_subset
              · intro σ hσ
                simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
                  true_and] at hσ ⊢
                rcases hσ with ⟨_, _, hσ', _, _⟩; exact hσ'
              · intro σ hσ hnot
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
                simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
                  true_and, not_exists, not_and] at hnot
                split_ifs with hc
                · have ha_le := aParam_le_m σ
                  by_cases hle : a' ≤ aParam σ
                  · exfalso; exact hnot (aParam σ) ⟨hle, ha_le⟩ hσ rfl hc.1
                  · omega
                · rfl
            · intro a₁ _ a₂ _ hne
              simp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro σ h₁ h₂
              simp only [Finset.mem_filter] at h₁ h₂
              exact hne (h₁.2.2.1.symm.trans h₂.2.2.1)
          · apply Finset.sum_congr rfl
            intro a _
            have hconst : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) => Av σ ∧ aParam σ = a ∧ cParam σ = a'),
                (if cParam σ = a' ∧ cParam σ = a' then aParam σ + 1 - cParam σ else 0) =
                ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) => Av σ ∧ aParam σ = a ∧ cParam σ = a'),
                  (a + 1 - a') := by
              apply Finset.sum_congr rfl
              intro σ hσ
              simp only [Finset.mem_filter] at hσ
              simp [hσ.2.2.1, hσ.2.2.2]
            rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, Fintype.card_subtype]
        rw [hpart]
        apply Finset.sum_congr rfl
        intro a _
        rw [ih a a']
      · apply Finset.sum_eq_zero
        intro σ _
        split_ifs with hc
        · exact absurd (hc.1.symm.trans hc.2) heq
        · rfl

open Classical in
theorem card_av_eq_treeY (Av : ∀ {m : ℕ}, Equiv.Perm (Fin m) → Prop)
    (h1 : ∀ σ : Equiv.Perm (Fin 1), Av σ)
    (hhered : ∀ {m : ℕ} (σ : Equiv.Perm (Fin m)) (v : Fin (m + 1)),
      Av (appendPerm σ v) → Av σ)
    (hact : ∀ {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin m)), Av σ →
      ∃ b : ℕ, aParam σ < b ∧ b ≤ m + 1 ∧
        ∀ v : Fin (m + 1), Av (appendPerm σ v) ↔ v.val + 1 ≤ aParam σ ∨ v.val + 1 = b)
    (n : ℕ) :
    Fintype.card {σ : Equiv.Perm (Fin (n + 1)) // Av σ} = treeY (n + 1) := by
  unfold treeY
  have hN := card_av_eq_treeN Av h1 hhered hact (n + 1) (by omega)
  simp_rw [← hN, Fintype.card_subtype]
  trans (Finset.biUnion (Finset.range (n + 2)) fun a =>
    Finset.biUnion (Finset.range (n + 3)) fun c =>
      Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => Av σ ∧ aParam σ = a ∧ cParam σ = c)).card
  · refine congr_arg Finset.card ?_
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro hσ
      refine ⟨aParam σ, by have := aParam_le_m σ; omega,
        cParam σ, by have := cParam_le_succ σ; omega, hσ, rfl, rfl⟩
    · rintro ⟨_, _, _, _, hσ, _, _⟩; exact hσ
  · rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro a _
      rw [Finset.card_biUnion]
      intro c₁ _ c₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ h₁ h₂
      simp only [Finset.mem_filter] at h₁ h₂
      exact hne (h₁.2.2.2.symm.trans h₂.2.2.2)
    · intro a₁ _ a₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ h₁ h₂
      simp only [Finset.mem_biUnion, Finset.mem_filter] at h₁ h₂
      rcases h₁ with ⟨_, _, _, _, ha₁, _⟩
      rcases h₂ with ⟨_, _, _, _, ha₂, _⟩
      exact hne (ha₁.symm.trans ha₂)

end AppendTree

/-! ## Section 4: Instantiation for S1 `(2134, 42153, 24153)` and S3 `(2143, 42135, 24135)` -/

section Case1And3

def AvS1 {m : ℕ} (σ : Equiv.Perm (Fin m)) : Prop :=
  ¬ Contains σ ![2, 1, 3, 4] ∧ ¬ Contains σ ![4, 2, 1, 5, 3] ∧ ¬ Contains σ ![2, 4, 1, 5, 3]

def AvS3 {m : ℕ} (σ : Equiv.Perm (Fin m)) : Prop :=
  ¬ Contains σ ![2, 1, 4, 3] ∧ ¬ Contains σ ![4, 2, 1, 3, 5] ∧ ¬ Contains σ ![2, 4, 1, 3, 5]

open Classical in
noncomputable def m3Param {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ :=
  Nat.find (show ∃ x, (∃ i j k : Fin m, i < j ∧ j < k ∧ σ j < σ i ∧ σ i < σ k ∧ (σ k).val + 1 = x) ∨ x = m + 1
    from ⟨m + 1, Or.inr rfl⟩)

lemma m3Param_le_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) : m3Param σ ≤ m + 1 :=
  Nat.find_min' _ (Or.inr rfl)

lemma m3Param_le_of_213 {m : ℕ} {σ : Equiv.Perm (Fin m)} {i j k : Fin m}
    (hij : i < j) (hjk : j < k) (hji : σ j < σ i) (hik : σ i < σ k) :
    m3Param σ ≤ (σ k).val + 1 :=
  Nat.find_min' _ (Or.inl ⟨i, j, k, hij, hjk, hji, hik, rfl⟩)

lemma m3Param_witness {m : ℕ} {σ : Equiv.Perm (Fin m)} (hlt : m3Param σ ≤ m) :
    ∃ i j k : Fin m, i < j ∧ j < k ∧ σ j < σ i ∧ σ i < σ k ∧ (σ k).val + 1 = m3Param σ := by
  unfold m3Param at hlt ⊢
  rcases Nat.find_spec (show ∃ x, (∃ i j k : Fin m, i < j ∧ j < k ∧ σ j < σ i ∧ σ i < σ k ∧ (σ k).val + 1 = x) ∨ x = m + 1
    from ⟨m + 1, Or.inr rfl⟩) with h | heq
  · exact h
  · omega

lemma aParam_lt_m3Param {m : ℕ} (σ : Equiv.Perm (Fin m)) : aParam σ < m3Param σ := by
  by_cases h : has213 σ
  · have hle : m3Param σ ≤ m := by
      rcases h with ⟨i, j, k, hij, hjk, hji, hik⟩
      have := m3Param_le_of_213 hij hjk hji hik
      omega
    obtain ⟨i, j, k, hij, hjk, hji, hik, hx⟩ := m3Param_witness hle
    have ha := aParam_le_of_213 hij hjk hji hik
    omega
  · have ha : aParam σ = m := by unfold aParam; rw [dif_neg h]
    have hm3 : m3Param σ = m + 1 := by
      by_contra hne
      have hle : m3Param σ ≤ m := by have := m3Param_le_succ σ; omega
      obtain ⟨i, j, k, hij, hjk, hji, hik, _⟩ := m3Param_witness hle
      exact h ⟨i, j, k, hij, hjk, hji, hik⟩
    omega

lemma avS1_active_iff {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin m)) (hσ : AvS1 σ) :
    ∃ b : ℕ, aParam σ < b ∧ b ≤ m + 1 ∧
      ∀ v : Fin (m + 1), AvS1 (appendPerm σ v) ↔ v.val + 1 ≤ aParam σ ∨ v.val + 1 = b := by
  refine ⟨m3Param σ, aParam_lt_m3Param σ, m3Param_le_succ σ, ?_⟩
  intro v
  have h2134 : Contains (appendPerm σ v) ![2, 1, 3, 4] ↔ m3Param σ < v.val + 1 := by
    rw [contains_2134_iff]
    constructor
    · rintro ⟨i', j', k', l', hij', hjk', hkl', h1, h2, h3⟩
      have hi_lt : i'.val < m := by omega
      have hj_lt : j'.val < m := by omega
      have hk_lt : k'.val < m := by omega
      set i : Fin m := ⟨i'.val, hi_lt⟩
      set j : Fin m := ⟨j'.val, hj_lt⟩
      set k : Fin m := ⟨k'.val, hk_lt⟩
      have hi_eq : i' = i.castSucc := Fin.ext rfl
      have hj_eq : j' = j.castSucc := Fin.ext rfl
      have hk_eq : k' = k.castSucc := Fin.ext rfl
      simp only [hi_eq, hj_eq, hk_eq] at hij' hjk' hkl' h1 h2 h3
      have hij : i < j := Fin.castSucc_lt_castSucc_iff.mp hij'
      have hjk : j < k := Fin.castSucc_lt_castSucc_iff.mp hjk'
      have hji : σ j < σ i := (appendPerm_lt_castSucc_iff σ v j i).mp h1
      have hik : σ i < σ k := (appendPerm_lt_castSucc_iff σ v i k).mp h2
      by_cases hl_lt : l'.val < m
      · set l : Fin m := ⟨l'.val, hl_lt⟩
        have hl_eq : l' = l.castSucc := Fin.ext rfl
        simp only [hl_eq] at hkl' h3
        exact absurd ((contains_2134_iff σ).mpr ⟨i, j, k, l, hij, hjk,
          Fin.castSucc_lt_castSucc_iff.mp hkl', hji, hik,
          (appendPerm_lt_castSucc_iff σ v k l).mp h3⟩) hσ.1
      · have hl_eq : l' = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        rw [hl_eq, appendPerm_castSucc_lt_last_iff] at h3
        have hm3 := m3Param_le_of_213 hij hjk hji hik
        omega
    · intro hgt
      have hle : m3Param σ ≤ m := by omega
      obtain ⟨i, j, k, hij, hjk, hji, hik, hx⟩ := m3Param_witness hle
      refine ⟨i.castSucc, j.castSucc, k.castSucc, Fin.last m,
        Fin.castSucc_lt_castSucc_iff.mpr hij, Fin.castSucc_lt_castSucc_iff.mpr hjk,
        Fin.castSucc_lt_last k,
        (appendPerm_lt_castSucc_iff σ v j i).mpr hji,
        (appendPerm_lt_castSucc_iff σ v i k).mpr hik,
        (appendPerm_castSucc_lt_last_iff σ v k).mpr (by omega)⟩
  constructor
  · intro hav
    have hle_m3 : v.val + 1 ≤ m3Param σ := by
      by_contra hgt; push Not at hgt; exact hav.1 (h2134.mpr hgt)
    by_cases hle_a : v.val + 1 ≤ aParam σ
    · exact Or.inl hle_a
    · by_cases heq_m3 : v.val + 1 = m3Param σ
      · exact Or.inr heq_m3
      · exfalso
        have hlt_m3 : v.val + 1 < m3Param σ := by omega
        have hgt_a : aParam σ < v.val + 1 := by omega
        have hm3_le : m3Param σ ≤ m + 1 := m3Param_le_succ σ
        have h213 : has213 σ := by
          by_contra hno
          have ha : aParam σ = m := by unfold aParam; rw [dif_neg hno]
          omega
        obtain ⟨i, j, k, hij, hjk, hji, hik, hxi⟩ := aParam_witness h213
        have hv_lt_m : v.val < m := by omega
        set u : Fin m := ⟨v.val, hv_lt_m⟩
        set r : Fin m := σ.symm u
        have hσr : σ r = u := σ.apply_symm_apply u
        have hσr_val : (σ r).val = v.val := congr_arg Fin.val hσr
        have hσi_lt_r : σ i < σ r := by simp [-Fin.val_fin_lt, Fin.lt_def, hσr_val]; omega
        have hσk_gt_r : σ r < σ k := by
          have hm3 := m3Param_le_of_213 hij hjk hji hik
          simp [-Fin.val_fin_lt, Fin.lt_def, hσr_val]; omega
        by_cases hrj : r < j
        · -- r, i < j < k < last m gives 42153 or 24153!
          have h5 : Contains (appendPerm σ v) ![4, 2, 1, 5, 3] ∨
              Contains (appendPerm σ v) ![2, 4, 1, 5, 3] := by
            rw [contains_42153_or_24153_iff]
            refine ⟨i.castSucc, r.castSucc, j.castSucc, k.castSucc, Fin.last m,
              Fin.castSucc_lt_castSucc_iff.mpr hij, Fin.castSucc_lt_castSucc_iff.mpr hrj,
              Fin.castSucc_lt_castSucc_iff.mpr hjk, Fin.castSucc_lt_last k,
              (appendPerm_lt_castSucc_iff σ v j i).mpr hji,
              (appendPerm_castSucc_lt_last_iff σ v i).mpr (by omega),
              (appendPerm_last_lt_castSucc_iff σ v r).mpr (by omega),
              (appendPerm_lt_castSucc_iff σ v r k).mpr hσk_gt_r⟩
          rcases h5 with h42 | h24
          · exact hav.2.1 h42
          · exact hav.2.2 h24
        · have hjr : j < r := by
            have hne : r ≠ j := by
              intro heq; subst heq; exact absurd (lt_trans hji hσi_lt_r) (lt_irrefl _)
            exact lt_of_le_of_ne (not_lt.mp hrj) hne.symm
          have hm3 := m3Param_le_of_213 hij hjr hji hσi_lt_r
          omega
  · intro hact
    have hno2134 : ¬ Contains (appendPerm σ v) ![2, 1, 3, 4] := by
      rw [h2134]; have := aParam_lt_m3Param σ; omega
    have hno5 : ¬ (Contains (appendPerm σ v) ![4, 2, 1, 5, 3] ∨
        Contains (appendPerm σ v) ![2, 4, 1, 5, 3]) := by
      rw [contains_42153_or_24153_iff]
      rintro ⟨i₁', i₂', j', k', l', hi₁j', hi₂j', hjk', hkl', h1, h2, h3, h4⟩
      have hi₁_lt : i₁'.val < m := by omega
      have hi₂_lt : i₂'.val < m := by omega
      have hj_lt : j'.val < m := by omega
      have hk_lt : k'.val < m := by omega
      set i₁ : Fin m := ⟨i₁'.val, hi₁_lt⟩
      set i₂ : Fin m := ⟨i₂'.val, hi₂_lt⟩
      set j : Fin m := ⟨j'.val, hj_lt⟩
      set k : Fin m := ⟨k'.val, hk_lt⟩
      have hi₁_eq : i₁' = i₁.castSucc := Fin.ext rfl
      have hi₂_eq : i₂' = i₂.castSucc := Fin.ext rfl
      have hj_eq : j' = j.castSucc := Fin.ext rfl
      have hk_eq : k' = k.castSucc := Fin.ext rfl
      simp only [hi₁_eq, hi₂_eq, hj_eq, hk_eq] at hi₁j' hi₂j' hjk' hkl' h1 h2 h3 h4
      have hi₁j : i₁ < j := Fin.castSucc_lt_castSucc_iff.mp hi₁j'
      have hi₂j : i₂ < j := Fin.castSucc_lt_castSucc_iff.mp hi₂j'
      have hjk : j < k := Fin.castSucc_lt_castSucc_iff.mp hjk'
      have hji₁ : σ j < σ i₁ := (appendPerm_lt_castSucc_iff σ v j i₁).mp h1
      have hi₂k : σ i₂ < σ k := (appendPerm_lt_castSucc_iff σ v i₂ k).mp h4
      by_cases hl_lt : l'.val < m
      · set l : Fin m := ⟨l'.val, hl_lt⟩
        have hl_eq : l' = l.castSucc := Fin.ext rfl
        simp only [hl_eq] at hkl' h2 h3
        have h5σ : Contains σ ![4, 2, 1, 5, 3] ∨ Contains σ ![2, 4, 1, 5, 3] :=
          (contains_42153_or_24153_iff σ).mpr ⟨i₁, i₂, j, k, l, hi₁j, hi₂j, hjk,
            Fin.castSucc_lt_castSucc_iff.mp hkl', hji₁,
            (appendPerm_lt_castSucc_iff σ v i₁ l).mp h2,
            (appendPerm_lt_castSucc_iff σ v l i₂).mp h3, hi₂k⟩
        rcases h5σ with h42 | h24
        · exact hσ.2.1 h42
        · exact hσ.2.2 h24
      · have hl_eq : l' = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        rw [hl_eq, appendPerm_castSucc_lt_last_iff] at h2
        rw [hl_eq, appendPerm_last_lt_castSucc_iff] at h3
        have hi₁k : σ i₁ < σ k := lt_trans (by simp [-Fin.val_fin_lt, Fin.lt_def]; omega) hi₂k
        rcases hact with hle_a | heq_m3
        · have ha := aParam_le_of_213 hi₁j hjk hji₁ hi₁k
          omega
        · have hm3_le : m3Param σ ≤ m := by omega
          obtain ⟨i₀, j₀, k₀, hi₀j₀, hj₀k₀, hσj₀i₀, hσi₀k₀, hxk₀⟩ := m3Param_witness hm3_le
          by_cases hk₀_lt_k : k₀ < k
          · have hσk₀_lt_k : σ k₀ < σ k := by
              simp only [Fin.lt_def]
              have : (σ i₂).val < (σ k).val := hi₂k
              omega
            exact hσ.1 ((contains_2134_iff σ).mpr ⟨i₀, j₀, k₀, k, hi₀j₀, hj₀k₀, hk₀_lt_k,
              hσj₀i₀, hσi₀k₀, hσk₀_lt_k⟩)
          · have hk_lt_k₀ : k < k₀ := by
              have hne : k₀ ≠ k := by
                intro heq
                have : (σ i₂).val < (σ k).val := hi₂k
                subst heq
                omega
              exact lt_of_le_of_ne (not_lt.mp hk₀_lt_k) hne.symm
            have hσk₀_lt_i₂ : σ k₀ < σ i₂ := by
              have hne : σ k₀ ≠ σ i₂ := by
                intro heq
                have hki : k₀ = i₂ := σ.injective heq
                have hlt_i2 : i₂ < k₀ := lt_trans hi₂j (lt_trans hjk hk_lt_k₀)
                rw [hki] at hlt_i2
                exact lt_irrefl _ hlt_i2
              simp only [Fin.lt_def]
              have hne_val : (σ k₀).val ≠ (σ i₂).val := fun h => hne (Fin.ext h)
              omega
            have hσi₁_lt_k₀ : σ i₁ < σ k₀ := by simp [-Fin.val_fin_lt, Fin.lt_def]; omega
            have h5σ : Contains σ ![4, 2, 1, 5, 3] ∨ Contains σ ![2, 4, 1, 5, 3] :=
              (contains_42153_or_24153_iff σ).mpr ⟨i₁, i₂, j, k, k₀, hi₁j, hi₂j, hjk, hk_lt_k₀,
                hji₁, hσi₁_lt_k₀, hσk₀_lt_i₂, hi₂k⟩
            rcases h5σ with h42 | h24
            · exact hσ.2.1 h42
            · exact hσ.2.2 h24
    exact ⟨hno2134, fun h => hno5 (Or.inl h), fun h => hno5 (Or.inr h)⟩

open Classical in
theorem avoid_S1_eq_coeff_A {A : PowerSeries ℚ}
    (hA : 1 - X * A = (1 - X) * (1 - X ^ 2 * A ^ 2) ^ 2) (n : ℕ) :
    (avoid (n + 1) ![2, 1, 3, 4] ![4, 2, 1, 5, 3] ![2, 4, 1, 5, 3] : ℚ) =
      PowerSeries.coeff n A := by
  have hcard : avoid (n + 1) ![2, 1, 3, 4] ![4, 2, 1, 5, 3] ![2, 4, 1, 5, 3] = treeY (n + 1) := by
    unfold avoid
    have h1 : ∀ σ : Equiv.Perm (Fin 1), AvS1 σ := by
      intro σ
      refine ⟨?_, ?_, ?_⟩
      · rw [contains_2134_iff]; rintro ⟨i, j, _, _, hij, _, _, _, _, _⟩; omega
      · intro h
        have := (contains_42153_or_24153_iff σ).mp (Or.inl h)
        rcases this with ⟨i₁, _, j, _, _, hi₁j, _, _, _, _, _, _, _⟩; omega
      · intro h
        have := (contains_42153_or_24153_iff σ).mp (Or.inr h)
        rcases this with ⟨i₁, _, j, _, _, hi₁j, _, _, _, _, _, _, _⟩; omega
    have h2 : ∀ {m : ℕ} (σ : Equiv.Perm (Fin m)) (v : Fin (m + 1)), AvS1 (appendPerm σ v) → AvS1 σ := by
      intro m σ v h
      exact ⟨fun c => h.1 (contains_of_appendPerm c),
        fun c => h.2.1 (contains_of_appendPerm c),
        fun c => h.2.2 (contains_of_appendPerm c)⟩
    have hY := card_av_eq_treeY AvS1 h1 h2 (fun hm σ hσ => avS1_active_iff hm σ hσ) n
    rw [← hY]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl))
  rw [hcard]
  exact treeY_eq_coeff_A hA n

/-! ### Case 3: `(2143, 42135, 24135)` -/

open Classical in
noncomputable def m4Param {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ :=
  Nat.find (show ∃ x,
      (∃ i₁ i₂ j k : Fin m, i₁ < j ∧ i₂ < j ∧ j < k ∧
        σ j < σ i₁ ∧ σ i₁ < σ k ∧ σ k < σ i₂ ∧ (σ i₂).val + 1 = x) ∨ x = m + 1
    from ⟨m + 1, Or.inr rfl⟩)

lemma m4Param_le_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) : m4Param σ ≤ m + 1 :=
  Nat.find_min' _ (Or.inr rfl)

lemma m4Param_le_of_4213 {m : ℕ} {σ : Equiv.Perm (Fin m)} {i₁ i₂ j k : Fin m}
    (hi₁j : i₁ < j) (hi₂j : i₂ < j) (hjk : j < k)
    (h1 : σ j < σ i₁) (h2 : σ i₁ < σ k) (h3 : σ k < σ i₂) :
    m4Param σ ≤ (σ i₂).val + 1 :=
  Nat.find_min' _ (Or.inl ⟨i₁, i₂, j, k, hi₁j, hi₂j, hjk, h1, h2, h3, rfl⟩)

lemma m4Param_witness {m : ℕ} {σ : Equiv.Perm (Fin m)} (hlt : m4Param σ ≤ m) :
    ∃ i₁ i₂ j k : Fin m, i₁ < j ∧ i₂ < j ∧ j < k ∧
      σ j < σ i₁ ∧ σ i₁ < σ k ∧ σ k < σ i₂ ∧ (σ i₂).val + 1 = m4Param σ := by
  unfold m4Param at hlt ⊢
  rcases Nat.find_spec (show ∃ x,
      (∃ i₁ i₂ j k : Fin m, i₁ < j ∧ i₂ < j ∧ j < k ∧
        σ j < σ i₁ ∧ σ i₁ < σ k ∧ σ k < σ i₂ ∧ (σ i₂).val + 1 = x) ∨ x = m + 1
    from ⟨m + 1, Or.inr rfl⟩) with h | heq
  · exact h
  · omega

lemma aParam_lt_m4Param {m : ℕ} (σ : Equiv.Perm (Fin m)) : aParam σ < m4Param σ := by
  by_cases hle : m4Param σ ≤ m
  · obtain ⟨i₁, i₂, j, k, hi₁j, _, hjk, h1, h2, h3, hx⟩ := m4Param_witness hle
    have ha := aParam_le_of_213 hi₁j hjk h1 h2
    omega
  · have hm4 : m4Param σ = m + 1 := by have := m4Param_le_succ σ; omega
    have ha := aParam_le_m σ
    omega

lemma avS3_active_iff {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin m)) (hσ : AvS3 σ) :
    ∃ b : ℕ, aParam σ < b ∧ b ≤ m + 1 ∧
      ∀ v : Fin (m + 1), AvS3 (appendPerm σ v) ↔ v.val + 1 ≤ aParam σ ∨ v.val + 1 = b := by
  refine ⟨m4Param σ, aParam_lt_m4Param σ, m4Param_le_succ σ, ?_⟩
  intro v
  have h5_iff : (Contains (appendPerm σ v) ![4, 2, 1, 3, 5] ∨
      Contains (appendPerm σ v) ![2, 4, 1, 3, 5]) ↔ m4Param σ < v.val + 1 := by
    rw [contains_42135_or_24135_iff]
    constructor
    · rintro ⟨i₁', i₂', j', k', l', hi₁j', hi₂j', hjk', hkl', h1, h2, h3, h4⟩
      have hi₁_lt : i₁'.val < m := by omega
      have hi₂_lt : i₂'.val < m := by omega
      have hj_lt : j'.val < m := by omega
      have hk_lt : k'.val < m := by omega
      set i₁ : Fin m := ⟨i₁'.val, hi₁_lt⟩
      set i₂ : Fin m := ⟨i₂'.val, hi₂_lt⟩
      set j : Fin m := ⟨j'.val, hj_lt⟩
      set k : Fin m := ⟨k'.val, hk_lt⟩
      have hi₁_eq : i₁' = i₁.castSucc := Fin.ext rfl
      have hi₂_eq : i₂' = i₂.castSucc := Fin.ext rfl
      have hj_eq : j' = j.castSucc := Fin.ext rfl
      have hk_eq : k' = k.castSucc := Fin.ext rfl
      simp only [hi₁_eq, hi₂_eq, hj_eq, hk_eq] at hi₁j' hi₂j' hjk' hkl' h1 h2 h3 h4
      have hi₁j : i₁ < j := Fin.castSucc_lt_castSucc_iff.mp hi₁j'
      have hi₂j : i₂ < j := Fin.castSucc_lt_castSucc_iff.mp hi₂j'
      have hjk : j < k := Fin.castSucc_lt_castSucc_iff.mp hjk'
      have hji₁ : σ j < σ i₁ := (appendPerm_lt_castSucc_iff σ v j i₁).mp h1
      have hi₁k : σ i₁ < σ k := (appendPerm_lt_castSucc_iff σ v i₁ k).mp h2
      have hki₂ : σ k < σ i₂ := (appendPerm_lt_castSucc_iff σ v k i₂).mp h3
      by_cases hl_lt : l'.val < m
      · set l : Fin m := ⟨l'.val, hl_lt⟩
        have hl_eq : l' = l.castSucc := Fin.ext rfl
        simp only [hl_eq] at hkl' h4
        have h5σ : Contains σ ![4, 2, 1, 3, 5] ∨ Contains σ ![2, 4, 1, 3, 5] :=
          (contains_42135_or_24135_iff σ).mpr ⟨i₁, i₂, j, k, l, hi₁j, hi₂j, hjk,
            Fin.castSucc_lt_castSucc_iff.mp hkl', hji₁, hi₁k, hki₂,
            (appendPerm_lt_castSucc_iff σ v i₂ l).mp h4⟩
        rcases h5σ with h42 | h24
        · exact absurd h42 hσ.2.1
        · exact absurd h24 hσ.2.2
      · have hl_eq : l' = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        rw [hl_eq, appendPerm_castSucc_lt_last_iff] at h4
        have hm4 := m4Param_le_of_4213 hi₁j hi₂j hjk hji₁ hi₁k hki₂
        omega
    · intro hgt
      have hle : m4Param σ ≤ m := by omega
      obtain ⟨i₁, i₂, j, k, hi₁j, hi₂j, hjk, h1, h2, h3, hx⟩ := m4Param_witness hle
      refine ⟨i₁.castSucc, i₂.castSucc, j.castSucc, k.castSucc, Fin.last m,
        Fin.castSucc_lt_castSucc_iff.mpr hi₁j, Fin.castSucc_lt_castSucc_iff.mpr hi₂j,
        Fin.castSucc_lt_castSucc_iff.mpr hjk, Fin.castSucc_lt_last k,
        (appendPerm_lt_castSucc_iff σ v j i₁).mpr h1,
        (appendPerm_lt_castSucc_iff σ v i₁ k).mpr h2,
        (appendPerm_lt_castSucc_iff σ v k i₂).mpr h3,
        (appendPerm_castSucc_lt_last_iff σ v i₂).mpr (by omega)⟩
  constructor
  · intro hav
    have hle_m4 : v.val + 1 ≤ m4Param σ := by
      by_contra hgt; push Not at hgt
      rcases h5_iff.mpr hgt with h42 | h24
      · exact hav.2.1 h42
      · exact hav.2.2 h24
    by_cases hle_a : v.val + 1 ≤ aParam σ
    · exact Or.inl hle_a
    · by_cases heq_m4 : v.val + 1 = m4Param σ
      · exact Or.inr heq_m4
      · exfalso
        have hlt_m4 : v.val + 1 < m4Param σ := by omega
        have hgt_a : aParam σ < v.val + 1 := by omega
        have hm4_le : m4Param σ ≤ m + 1 := m4Param_le_succ σ
        have h213 : has213 σ := by
          by_contra hno
          have ha : aParam σ = m := by unfold aParam; rw [dif_neg hno]
          omega
        obtain ⟨i, j, k, hij, hjk, hji, hik, hxi⟩ := aParam_witness h213
        have hv_lt_m : v.val < m := by omega
        set u : Fin m := ⟨v.val, hv_lt_m⟩
        set r : Fin m := σ.symm u
        have hσr : σ r = u := σ.apply_symm_apply u
        have hσr_val : (σ r).val = v.val := congr_arg Fin.val hσr
        by_cases hrj : r < j
        · by_cases hkv : (σ k).val < v.val
          · have hkr : σ k < σ r := by simp [-Fin.val_fin_lt, Fin.lt_def, hσr_val]; omega
            have hm4 := m4Param_le_of_4213 hij hrj hjk hji hik hkr
            omega
          · exact hav.1 ((contains_2143_iff (appendPerm σ v)).mpr
              ⟨i.castSucc, j.castSucc, k.castSucc, Fin.last m,
                Fin.castSucc_lt_castSucc_iff.mpr hij, Fin.castSucc_lt_castSucc_iff.mpr hjk,
                Fin.castSucc_lt_last k,
                (appendPerm_lt_castSucc_iff σ v j i).mpr hji,
                (appendPerm_castSucc_lt_last_iff σ v i).mpr (by omega),
                (appendPerm_last_lt_castSucc_iff σ v k).mpr (by omega)⟩)
        · have hjr : j < r := by
            have hne : r ≠ j := by
              intro heq
              have : (σ j).val < (σ i).val := hji
              subst heq
              omega
            exact lt_of_le_of_ne (not_lt.mp hrj) hne.symm
          exact hav.1 ((contains_2143_iff (appendPerm σ v)).mpr
            ⟨i.castSucc, j.castSucc, r.castSucc, Fin.last m,
              Fin.castSucc_lt_castSucc_iff.mpr hij, Fin.castSucc_lt_castSucc_iff.mpr hjr,
              Fin.castSucc_lt_last r,
              (appendPerm_lt_castSucc_iff σ v j i).mpr hji,
              (appendPerm_castSucc_lt_last_iff σ v i).mpr (by omega),
              (appendPerm_last_lt_castSucc_iff σ v r).mpr (by omega)⟩)
  · intro hact
    have hno5 : ¬ (Contains (appendPerm σ v) ![4, 2, 1, 3, 5] ∨
        Contains (appendPerm σ v) ![2, 4, 1, 3, 5]) := by
      rw [h5_iff]; have := aParam_lt_m4Param σ; omega
    have hno2143 : ¬ Contains (appendPerm σ v) ![2, 1, 4, 3] := by
      rw [contains_2143_iff]
      rintro ⟨i', j', k', l', hij', hjk', hkl', h1, h2, h3⟩
      have hi_lt : i'.val < m := by omega
      have hj_lt : j'.val < m := by omega
      have hk_lt : k'.val < m := by omega
      set i : Fin m := ⟨i'.val, hi_lt⟩
      set j : Fin m := ⟨j'.val, hj_lt⟩
      set k : Fin m := ⟨k'.val, hk_lt⟩
      have hi_eq : i' = i.castSucc := Fin.ext rfl
      have hj_eq : j' = j.castSucc := Fin.ext rfl
      have hk_eq : k' = k.castSucc := Fin.ext rfl
      simp only [hi_eq, hj_eq, hk_eq] at hij' hjk' hkl' h1 h2 h3
      have hij : i < j := Fin.castSucc_lt_castSucc_iff.mp hij'
      have hjk : j < k := Fin.castSucc_lt_castSucc_iff.mp hjk'
      have hji : σ j < σ i := (appendPerm_lt_castSucc_iff σ v j i).mp h1
      by_cases hl_lt : l'.val < m
      · set l : Fin m := ⟨l'.val, hl_lt⟩
        have hl_eq : l' = l.castSucc := Fin.ext rfl
        simp only [hl_eq] at hkl' h2 h3
        exact hσ.1 ((contains_2143_iff σ).mpr ⟨i, j, k, l, hij, hjk,
          Fin.castSucc_lt_castSucc_iff.mp hkl', hji,
          (appendPerm_lt_castSucc_iff σ v i l).mp h2,
          (appendPerm_lt_castSucc_iff σ v l k).mp h3⟩)
      · have hl_eq : l' = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        rw [hl_eq, appendPerm_castSucc_lt_last_iff] at h2
        rw [hl_eq, appendPerm_last_lt_castSucc_iff] at h3
        have hik : σ i < σ k := by simp [-Fin.val_fin_lt, Fin.lt_def]; omega
        rcases hact with hle_a | heq_m4
        · have ha := aParam_le_of_213 hij hjk hji hik
          omega
        · have hm4_le : m4Param σ ≤ m := by omega
          obtain ⟨i₁, i₂, j₀, k₀, hi₁j₀, hi₂j₀, hj₀k₀, hσj₀i₁, hσi₁k₀, hσk₀i₂, hxi₂⟩ :=
            m4Param_witness hm4_le
          by_cases hk_gt_k₀ : k₀ < k
          · have hσi₂_lt_k : σ i₂ < σ k := by
              have hne : σ i₂ ≠ σ k := by
                intro heq; have := σ.injective heq; subst this; omega
              simp only [Fin.lt_def]
              have hne_val : (σ i₂).val ≠ (σ k).val := fun h => hne (Fin.ext h)
              omega
            have h5σ : Contains σ ![4, 2, 1, 3, 5] ∨ Contains σ ![2, 4, 1, 3, 5] :=
              (contains_42135_or_24135_iff σ).mpr ⟨i₁, i₂, j₀, k₀, k, hi₁j₀, hi₂j₀, hj₀k₀,
                hk_gt_k₀, hσj₀i₁, hσi₁k₀, hσk₀i₂, hσi₂_lt_k⟩
            rcases h5σ with h42 | h24
            · exact hσ.2.1 h42
            · exact hσ.2.2 h24
          · have hk_lt_k₀ : k < k₀ := by
              have hne : k ≠ k₀ := by
                intro heq
                have : (σ k₀).val < (σ i₂).val := hσk₀i₂
                subst heq
                omega
              exact lt_of_le_of_ne (not_lt.mp hk_gt_k₀) hne
            by_cases hi_lt_k₀ : σ i < σ k₀
            · have hσk₀_lt_k : σ k₀ < σ k := by
                have : (σ k₀).val < (σ i₂).val := hσk₀i₂
                simp [-Fin.val_fin_lt, Fin.lt_def]; omega
              exact hσ.1 ((contains_2143_iff σ).mpr ⟨i, j, k, k₀, hij, hjk, hk_lt_k₀,
                hji, hi_lt_k₀, hσk₀_lt_k⟩)
            · have hk₀_lt_i : σ k₀ < σ i := by
                have hne : σ k₀ ≠ σ i := by
                  intro heq
                  have heqi : k₀ = i := σ.injective heq
                  subst heqi; omega
                exact lt_of_le_of_ne (not_lt.mp hi_lt_k₀) hne
              by_cases hij₀ : i < j₀
              · have hm4 := m4Param_le_of_4213 hi₁j₀ hij₀ hj₀k₀ hσj₀i₁ hσi₁k₀ hk₀_lt_i
                omega
              · have hj₀_lt_k : j₀ < k := lt_of_le_of_lt (not_lt.mp hij₀) (lt_trans hij hjk)
                have hσk₀_lt_k : σ k₀ < σ k := by
                  have : (σ k₀).val < (σ i₂).val := hσk₀i₂
                  simp [-Fin.val_fin_lt, Fin.lt_def]; omega
                exact hσ.1 ((contains_2143_iff σ).mpr ⟨i₁, j₀, k, k₀, hi₁j₀, hj₀_lt_k, hk_lt_k₀,
                  hσj₀i₁, hσi₁k₀, hσk₀_lt_k⟩)
    exact ⟨hno2143, fun h => hno5 (Or.inl h), fun h => hno5 (Or.inr h)⟩

open Classical in
theorem avoid_S3_eq_coeff_A {A : PowerSeries ℚ}
    (hA : 1 - X * A = (1 - X) * (1 - X ^ 2 * A ^ 2) ^ 2) (n : ℕ) :
    (avoid (n + 1) ![2, 1, 4, 3] ![4, 2, 1, 3, 5] ![2, 4, 1, 3, 5] : ℚ) =
      PowerSeries.coeff n A := by
  have hcard : avoid (n + 1) ![2, 1, 4, 3] ![4, 2, 1, 3, 5] ![2, 4, 1, 3, 5] = treeY (n + 1) := by
    unfold avoid
    have h1 : ∀ σ : Equiv.Perm (Fin 1), AvS3 σ := by
      intro σ
      refine ⟨?_, ?_, ?_⟩
      · rw [contains_2143_iff]; rintro ⟨i, j, _, _, hij, _, _, _, _, _⟩; omega
      · intro h
        have := (contains_42135_or_24135_iff σ).mp (Or.inl h)
        rcases this with ⟨i₁, _, j, _, _, hi₁j, _, _, _, _, _, _, _⟩; omega
      · intro h
        have := (contains_42135_or_24135_iff σ).mp (Or.inr h)
        rcases this with ⟨i₁, _, j, _, _, hi₁j, _, _, _, _, _, _, _⟩; omega
    have h2 : ∀ {m : ℕ} (σ : Equiv.Perm (Fin m)) (v : Fin (m + 1)), AvS3 (appendPerm σ v) → AvS3 σ := by
      intro m σ v h
      exact ⟨fun c => h.1 (contains_of_appendPerm c),
        fun c => h.2.1 (contains_of_appendPerm c),
        fun c => h.2.2 (contains_of_appendPerm c)⟩
    have hY := card_av_eq_treeY AvS3 h1 h2 (fun hm σ hσ => avS3_active_iff hm σ hσ) n
    rw [← hY]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl))
  rw [hcard]
  exact treeY_eq_coeff_A hA n

end Case1And3

/-! ## Section 5: Case 2 `(3124, 42153, 24153)` via skew-sum and `1`-decomposition -/

section Case2

open Classical

def AvS2 {m : ℕ} (σ : Equiv.Perm (Fin m)) : Prop :=
  ¬ Contains σ ![3, 1, 2, 4] ∧ ¬ Contains σ ![4, 2, 1, 5, 3] ∧ ¬ Contains σ ![2, 4, 1, 5, 3]

/-- A proper skew cut at `k` (`0 < k < m`) means the first `k` positions map into the top `k` values. -/
def IsSkewCut {m : ℕ} (σ : Equiv.Perm (Fin m)) (k : ℕ) : Prop :=
  0 < k ∧ k < m ∧ ∀ i : Fin m, i.val < k → m - k ≤ (σ i).val

def IsSkewDec {m : ℕ} (σ : Equiv.Perm (Fin m)) : Prop :=
  ∃ k, IsSkewCut σ k

/-- At a skew cut `k`, positions `≥ k` map into values `< m - k`. -/
lemma isSkewCut_ge {m : ℕ} {σ : Equiv.Perm (Fin m)} {k : ℕ} (h : IsSkewCut σ k) :
    ∀ i : Fin m, k ≤ i.val → (σ i).val < m - k := by
  intro i hi
  -- The image of {j : j < k} under σ has card k and lies inside {y : m - k ≤ y}, which has card k!
  let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => j.val < k)
  let T : Finset (Fin m) := Finset.univ.filter (fun y : Fin m => m - k ≤ y.val)
  have hsub : S.image σ ⊆ T := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h.2.2 j hj
  have hcardS : S.card = k := by
    have hbij : S.card = (Finset.range k).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr hj
      · intro j₁ _ j₂ _ heq; exact Fin.ext heq
      · intro x hx
        rw [Finset.mem_range] at hx
        exact ⟨⟨x, by omega⟩, by simp [S, hx], rfl⟩
    rw [hbij, Finset.card_range]
  have hcardT : T.card = k := by
    have hbij : T.card = (Finset.range k).card := by
      refine Finset.card_bij (fun y _ => y.val - (m - k)) ?_ ?_ ?_
      · intro y hy; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rw [Finset.mem_range]; omega
      · intro y₁ hy₁ y₂ hy₂ heq
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
        ext; omega
      · intro x hx
        rw [Finset.mem_range] at hx
        refine ⟨⟨m - k + x, by omega⟩, ?_, by simp⟩
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hbij, Finset.card_range]
  have heq : S.image σ = T := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injective _ σ.injective, hcardS, hcardT]
  by_contra hge
  push Not at hge
  have hmem : σ i ∈ S.image σ := by rw [heq]; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact hge
  rcases Finset.mem_image.mp hmem with ⟨j, hj, hj_eq⟩
  have hji : j = i := σ.injective hj_eq
  subst hji
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  omega

/-- Skew sum of two permutations `α : Perm (Fin k)` and `β : Perm (Fin l)`. -/
noncomputable def skewSum {k l : ℕ} (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin l)) :
    Equiv.Perm (Fin (k + l)) :=
  Equiv.ofBijective
    (fun i : Fin (k + l) =>
      if h : i.val < k then ⟨(α ⟨i.val, h⟩).val + l, by omega⟩
      else ⟨(β ⟨i.val - k, by omega⟩).val, by omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro i₁ i₂ heq
      have hval := congr_arg Fin.val heq
      dsimp only at hval
      split_ifs at hval with h1 h2 h2
      · simp only at hval
        have hα := α.injective (Fin.ext (by omega : (α ⟨i₁.val, h1⟩).val = (α ⟨i₂.val, h2⟩).val))
        exact Fin.ext (by have := congr_arg Fin.val hα; dsimp at this; exact this)
      · simp only at hval; exfalso; have := (β ⟨i₂.val - k, by omega⟩).isLt; omega
      · simp only at hval; exfalso; have := (β ⟨i₁.val - k, by omega⟩).isLt; omega
      · simp only at hval
        have hβ := β.injective (Fin.ext (by omega : (β ⟨i₁.val - k, by omega⟩).val = (β ⟨i₂.val - k, by omega⟩).val))
        have := congr_arg Fin.val hβ; dsimp at this; ext; omega, rfl⟩)

lemma skewSum_lt {k l : ℕ} (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin l))
    (i : Fin (k + l)) (hi : i.val < k) :
    (skewSum α β i).val = (α ⟨i.val, hi⟩).val + l := by
  simp [skewSum, Equiv.ofBijective_apply, dif_pos hi]

lemma skewSum_ge {k l : ℕ} (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin l))
    (i : Fin (k + l)) (hi : k ≤ i.val) :
    (skewSum α β i).val = (β ⟨i.val - k, by omega⟩).val := by
  have hnot : ¬ i.val < k := by omega
  simp [skewSum, Equiv.ofBijective_apply, dif_neg hnot]

lemma avS2_skewSum_iff {k l : ℕ} (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin l)) :
    AvS2 (skewSum α β) ↔ AvS2 α ∧ AvS2 β := by
  have hleft : ∀ {r : ℕ} (π : Fin r → ℕ), Contains α π → Contains (skewSum α β) π := by
    intro r π ⟨f, hf, hord⟩
    refine ⟨fun x => ⟨(f x).val, by omega⟩, fun a b hab => by rw [Fin.lt_def]; exact hf hab, ?_⟩
    intro a b
    have ha : (f a).val < k := (f a).isLt
    have hb : (f b).val < k := (f b).isLt
    rw [Fin.lt_def, skewSum_lt α β ⟨(f a).val, by omega⟩ ha,
      skewSum_lt α β ⟨(f b).val, by omega⟩ hb]
    have : (α (f a)).val + l < (α (f b)).val + l ↔ α (f a) < α (f b) := by
      rw [Fin.lt_def]; omega
    exact this.trans (hord a b)
  have hright : ∀ {r : ℕ} (π : Fin r → ℕ), Contains β π → Contains (skewSum α β) π := by
    intro r π ⟨f, hf, hord⟩
    refine ⟨fun x => ⟨(f x).val + k, by omega⟩,
      fun a b hab => by rw [Fin.lt_def]; simp; exact hf hab, ?_⟩
    intro a b
    have ha : k ≤ (f a).val + k := by omega
    have hb : k ≤ (f b).val + k := by omega
    rw [Fin.lt_def, skewSum_ge α β ⟨(f a).val + k, by omega⟩ ha,
      skewSum_ge α β ⟨(f b).val + k, by omega⟩ hb]
    have hfa : (⟨(f a).val + k - k, by omega⟩ : Fin l) = f a := Fin.ext (by simp)
    have hfb : (⟨(f b).val + k - k, by omega⟩ : Fin l) = f b := Fin.ext (by simp)
    rw [hfa, hfb, ← Fin.lt_def]
    exact hord a b
  constructor
  · intro h
    exact ⟨⟨fun c => h.1 (hleft _ c), fun c => h.2.1 (hleft _ c), fun c => h.2.2 (hleft _ c)⟩,
      ⟨fun c => h.1 (hright _ c), fun c => h.2.1 (hright _ c), fun c => h.2.2 (hright _ c)⟩⟩
  · rintro ⟨hα, hβ⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [contains_3124_iff]
      rintro ⟨i, j, p, q, hij, hjp, hpq, h1, h2, h3⟩
      -- Since skewSum i < skewSum q, we cannot have i < k and q ≥ k!
      by_cases hqk : q.val < k
      · have hik : i.val < k := by omega
        have hjk : j.val < k := by omega
        have hpk : p.val < k := by omega
        rw [Fin.lt_def, skewSum_lt α β j hjk, skewSum_lt α β p hpk] at h1
        rw [Fin.lt_def, skewSum_lt α β p hpk, skewSum_lt α β i hik] at h2
        rw [Fin.lt_def, skewSum_lt α β i hik, skewSum_lt α β q hqk] at h3
        exact hα.1 ((contains_3124_iff α).mpr ⟨⟨i.val, hik⟩, ⟨j.val, hjk⟩, ⟨p.val, hpk⟩, ⟨q.val, hqk⟩,
          hij, hjp, hpq, by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega⟩)
      · have hi_ge : k ≤ i.val := by
          by_contra hlt; push Not at hlt
          rw [Fin.lt_def, skewSum_lt α β i hlt, skewSum_ge α β q (not_lt.mp hqk)] at h3
          have := (β ⟨q.val - k, by omega⟩).isLt
          omega
        have hj_ge : k ≤ j.val := by omega
        have hp_ge : k ≤ p.val := by omega
        have hq_ge : k ≤ q.val := by omega
        rw [Fin.lt_def, skewSum_ge α β j hj_ge, skewSum_ge α β p hp_ge] at h1
        rw [Fin.lt_def, skewSum_ge α β p hp_ge, skewSum_ge α β i hi_ge] at h2
        rw [Fin.lt_def, skewSum_ge α β i hi_ge, skewSum_ge α β q hq_ge] at h3
        exact hβ.1 ((contains_3124_iff β).mpr
          ⟨⟨i.val - k, by omega⟩, ⟨j.val - k, by omega⟩, ⟨p.val - k, by omega⟩, ⟨q.val - k, by omega⟩,
            by rw [Fin.lt_def]; simp; omega, by rw [Fin.lt_def]; simp; omega, by rw [Fin.lt_def]; simp; omega,
            by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega⟩)
    · intro h42
      have h5 := (contains_42153_or_24153_iff (skewSum α β)).mp (Or.inl h42)
      rcases h5 with ⟨i₁, i₂, j, p, q, hi₁j, hi₂j, hjp, hpq, h1, h2, h3, h4⟩
      by_cases hpk : p.val < k
      · have hi₁k : i₁.val < k := by omega
        have hi₂k : i₂.val < k := by omega
        have hjk : j.val < k := by omega
        -- Since skewSum i₁ < skewSum q, q must also be < k!
        have hqk : q.val < k := by
          by_contra hge
          rw [Fin.lt_def, skewSum_lt α β i₁ hi₁k, skewSum_ge α β q (not_lt.mp hge)] at h2
          have := (β ⟨q.val - k, by omega⟩).isLt; omega
        rw [Fin.lt_def, skewSum_lt α β j hjk, skewSum_lt α β i₁ hi₁k] at h1
        rw [Fin.lt_def, skewSum_lt α β i₁ hi₁k, skewSum_lt α β q hqk] at h2
        rw [Fin.lt_def, skewSum_lt α β q hqk, skewSum_lt α β i₂ hi₂k] at h3
        rw [Fin.lt_def, skewSum_lt α β i₂ hi₂k, skewSum_lt α β p hpk] at h4
        have h5α : Contains α ![4, 2, 1, 5, 3] ∨ Contains α ![2, 4, 1, 5, 3] :=
          (contains_42153_or_24153_iff α).mpr
            ⟨⟨i₁.val, hi₁k⟩, ⟨i₂.val, hi₂k⟩, ⟨j.val, hjk⟩, ⟨p.val, hpk⟩, ⟨q.val, hqk⟩,
              hi₁j, hi₂j, hjp, hpq, by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega,
              by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega⟩
        rcases h5α with ha | hb
        · exact hα.2.1 ha
        · exact hα.2.2 hb
      · have hi₁_ge : k ≤ i₁.val := by
          by_contra hlt; push Not at hlt
          have hltp : skewSum α β i₁ < skewSum α β p := lt_trans h2 (lt_trans h3 h4)
          rw [Fin.lt_def, skewSum_lt α β i₁ hlt, skewSum_ge α β p (not_lt.mp hpk)] at hltp
          have := (β ⟨p.val - k, by omega⟩).isLt; omega
        have hi₂_ge : k ≤ i₂.val := by
          by_contra hlt; push Not at hlt
          rw [Fin.lt_def, skewSum_lt α β i₂ hlt, skewSum_ge α β p (not_lt.mp hpk)] at h4
          have := (β ⟨p.val - k, by omega⟩).isLt; omega
        have hj_ge : k ≤ j.val := by omega
        have hp_ge : k ≤ p.val := by omega
        have hq_ge : k ≤ q.val := by omega
        rw [Fin.lt_def, skewSum_ge α β j hj_ge, skewSum_ge α β i₁ hi₁_ge] at h1
        rw [Fin.lt_def, skewSum_ge α β i₁ hi₁_ge, skewSum_ge α β q hq_ge] at h2
        rw [Fin.lt_def, skewSum_ge α β q hq_ge, skewSum_ge α β i₂ hi₂_ge] at h3
        rw [Fin.lt_def, skewSum_ge α β i₂ hi₂_ge, skewSum_ge α β p hp_ge] at h4
        have h5β : Contains β ![4, 2, 1, 5, 3] ∨ Contains β ![2, 4, 1, 5, 3] :=
          (contains_42153_or_24153_iff β).mpr
            ⟨⟨i₁.val - k, by omega⟩, ⟨i₂.val - k, by omega⟩, ⟨j.val - k, by omega⟩,
              ⟨p.val - k, by omega⟩, ⟨q.val - k, by omega⟩,
              by rw [Fin.lt_def]; simp; omega, by rw [Fin.lt_def]; simp; omega,
              by rw [Fin.lt_def]; simp; omega, by rw [Fin.lt_def]; simp; omega,
              by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega,
              by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega⟩
        rcases h5β with ha | hb
        · exact hβ.2.1 ha
        · exact hβ.2.2 hb
    · intro h24
      have h5 := (contains_42153_or_24153_iff (skewSum α β)).mp (Or.inr h24)
      rcases h5 with ⟨i₁, i₂, j, p, q, hi₁j, hi₂j, hjp, hpq, h1, h2, h3, h4⟩
      by_cases hpk : p.val < k
      · have hi₁k : i₁.val < k := by omega
        have hi₂k : i₂.val < k := by omega
        have hjk : j.val < k := by omega
        have hqk : q.val < k := by
          by_contra hge
          rw [Fin.lt_def, skewSum_lt α β i₁ hi₁k, skewSum_ge α β q (not_lt.mp hge)] at h2
          have := (β ⟨q.val - k, by omega⟩).isLt; omega
        rw [Fin.lt_def, skewSum_lt α β j hjk, skewSum_lt α β i₁ hi₁k] at h1
        rw [Fin.lt_def, skewSum_lt α β i₁ hi₁k, skewSum_lt α β q hqk] at h2
        rw [Fin.lt_def, skewSum_lt α β q hqk, skewSum_lt α β i₂ hi₂k] at h3
        rw [Fin.lt_def, skewSum_lt α β i₂ hi₂k, skewSum_lt α β p hpk] at h4
        have h5α : Contains α ![4, 2, 1, 5, 3] ∨ Contains α ![2, 4, 1, 5, 3] :=
          (contains_42153_or_24153_iff α).mpr
            ⟨⟨i₁.val, hi₁k⟩, ⟨i₂.val, hi₂k⟩, ⟨j.val, hjk⟩, ⟨p.val, hpk⟩, ⟨q.val, hqk⟩,
              hi₁j, hi₂j, hjp, hpq, by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega,
              by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega⟩
        rcases h5α with ha | hb
        · exact hα.2.1 ha
        · exact hα.2.2 hb
      · have hi₁_ge : k ≤ i₁.val := by
          by_contra hlt; push Not at hlt
          have hltp : skewSum α β i₁ < skewSum α β p := lt_trans h2 (lt_trans h3 h4)
          rw [Fin.lt_def, skewSum_lt α β i₁ hlt, skewSum_ge α β p (not_lt.mp hpk)] at hltp
          have := (β ⟨p.val - k, by omega⟩).isLt; omega
        have hi₂_ge : k ≤ i₂.val := by
          by_contra hlt; push Not at hlt
          rw [Fin.lt_def, skewSum_lt α β i₂ hlt, skewSum_ge α β p (not_lt.mp hpk)] at h4
          have := (β ⟨p.val - k, by omega⟩).isLt; omega
        have hj_ge : k ≤ j.val := by omega
        have hp_ge : k ≤ p.val := by omega
        have hq_ge : k ≤ q.val := by omega
        rw [Fin.lt_def, skewSum_ge α β j hj_ge, skewSum_ge α β i₁ hi₁_ge] at h1
        rw [Fin.lt_def, skewSum_ge α β i₁ hi₁_ge, skewSum_ge α β q hq_ge] at h2
        rw [Fin.lt_def, skewSum_ge α β q hq_ge, skewSum_ge α β i₂ hi₂_ge] at h3
        rw [Fin.lt_def, skewSum_ge α β i₂ hi₂_ge, skewSum_ge α β p hp_ge] at h4
        have h5β : Contains β ![4, 2, 1, 5, 3] ∨ Contains β ![2, 4, 1, 5, 3] :=
          (contains_42153_or_24153_iff β).mpr
            ⟨⟨i₁.val - k, by omega⟩, ⟨i₂.val - k, by omega⟩, ⟨j.val - k, by omega⟩,
              ⟨p.val - k, by omega⟩, ⟨q.val - k, by omega⟩,
              by rw [Fin.lt_def]; simp; omega, by rw [Fin.lt_def]; simp; omega,
              by rw [Fin.lt_def]; simp; omega, by rw [Fin.lt_def]; simp; omega,
              by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega,
              by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega⟩
        rcases h5β with ha | hb
        · exact hβ.2.1 ha
        · exact hβ.2.2 hb

/-- Size of the first skew-indecomposable component of `σ : Perm (Fin m)` (for `m ≥ 1`). -/
noncomputable def firstCompSize {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ :=
  Nat.find (show ∃ k, IsSkewCut σ k ∨ k = m from ⟨m, Or.inr rfl⟩)

lemma firstCompSize_le {m : ℕ} (σ : Equiv.Perm (Fin m)) : firstCompSize σ ≤ m :=
  Nat.find_min' _ (Or.inr rfl)

lemma firstCompSize_pos {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin m)) : 1 ≤ firstCompSize σ := by
  unfold firstCompSize
  rcases Nat.find_spec (show ∃ k, IsSkewCut σ k ∨ k = m from ⟨m, Or.inr rfl⟩) with h | heq
  · exact h.1
  · omega

lemma firstCompSize_spec {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    IsSkewCut σ (firstCompSize σ) ∨ firstCompSize σ = m :=
  Nat.find_spec (show ∃ k, IsSkewCut σ k ∨ k = m from ⟨m, Or.inr rfl⟩)

lemma firstCompSize_eq_m_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    firstCompSize σ = m ↔ ¬ IsSkewDec σ := by
  constructor
  · intro heq ⟨k, hk⟩
    have hle : firstCompSize σ ≤ k := Nat.find_min' _ (Or.inl hk)
    have := hk.2.1
    omega
  · intro hnot
    rcases firstCompSize_spec σ with hcut | heq
    · exact absurd ⟨firstCompSize σ, hcut⟩ hnot
    · exact heq

lemma firstCompSize_min {m : ℕ} (σ : Equiv.Perm (Fin m)) {k : ℕ} (hk : IsSkewCut σ k) :
    firstCompSize σ ≤ k :=
  Nat.find_min' _ (Or.inl hk)

lemma firstCompSize_skewSum {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (α : Equiv.Perm (Fin k)) (hα : ¬ IsSkewDec α) (β : Equiv.Perm (Fin l)) :
    firstCompSize (skewSum α β) = k := by
  have hcut : IsSkewCut (skewSum α β) k := by
    refine ⟨by omega, by omega, ?_⟩
    intro i hi
    rw [skewSum_lt α β i hi]
    omega
  apply le_antisymm (firstCompSize_min _ hcut)
  by_contra hlt
  push Not at hlt
  have hs_pos := firstCompSize_pos (by omega : 1 ≤ k + l) (skewSum α β)
  rcases firstCompSize_spec (skewSum α β) with hs_cut | heq
  · apply hα
    refine ⟨firstCompSize (skewSum α β), hs_pos, hlt, ?_⟩
    intro i hi
    have h1 := hs_cut.2.2 ⟨i.val, by omega⟩ hi
    rw [skewSum_lt α β ⟨i.val, by omega⟩ i.isLt] at h1
    have hfin : (⟨i.val, i.isLt⟩ : Fin k) = i := rfl
    rw [hfin] at h1
    omega
  · omega

/-- Counts `f₂ m` (all S2-avoiding perms of length `m`, with `f₂ 0 = 0`) and
`I₂ m` (skew-indecomposable S2-avoiding perms of length `m`, with `I₂ 0 = 0`). -/
noncomputable def f2 (m : ℕ) : ℕ :=
  if m = 0 then 0 else Fintype.card {σ : Equiv.Perm (Fin m) // AvS2 σ}

noncomputable def I2 (m : ℕ) : ℕ :=
  if m = 0 then 0 else Fintype.card {σ : Equiv.Perm (Fin m) // AvS2 σ ∧ ¬ IsSkewDec σ}

lemma f2_zero : f2 0 = 0 := rfl
lemma I2_zero : I2 0 = 0 := rfl

lemma f2_one : f2 1 = 1 := by
  simp only [f2, one_ne_zero, ↓reduceIte]
  have h1 : ∀ σ : Equiv.Perm (Fin 1), AvS2 σ := by
    intro σ
    refine ⟨?_, ?_, ?_⟩
    · rw [contains_3124_iff]; rintro ⟨i, j, _, _, hij, _, _, _, _, _⟩; omega
    · intro h
      rcases (contains_42153_or_24153_iff σ).mp (Or.inl h) with ⟨i₁, _, j, _, _, hi₁j, _, _, _, _, _, _, _⟩
      omega
    · intro h
      rcases (contains_42153_or_24153_iff σ).mp (Or.inr h) with ⟨i₁, _, j, _, _, hi₁j, _, _, _, _, _, _, _⟩
      omega
  have hc : Fintype.card {σ : Equiv.Perm (Fin 1) // AvS2 σ} = Fintype.card (Equiv.Perm (Fin 1)) :=
    Fintype.card_congr ⟨fun x => x.1, fun σ => ⟨σ, h1 σ⟩, fun _ => rfl, fun _ => rfl⟩
  rw [hc, Fintype.card_perm]; simp

lemma I2_one : I2 1 = 1 := by
  simp only [I2, one_ne_zero, ↓reduceIte]
  have h1 : ∀ σ : Equiv.Perm (Fin 1), AvS2 σ ∧ ¬ IsSkewDec σ := by
    intro σ
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [contains_3124_iff]; rintro ⟨i, j, _, _, hij, _, _, _, _, _⟩; omega
    · intro h
      rcases (contains_42153_or_24153_iff σ).mp (Or.inl h) with ⟨i₁, _, j, _, _, hi₁j, _, _, _, _, _, _, _⟩
      omega
    · intro h
      rcases (contains_42153_or_24153_iff σ).mp (Or.inr h) with ⟨i₁, _, j, _, _, hi₁j, _, _, _, _, _, _, _⟩
      omega
    · rintro ⟨k, h1, h2, _⟩; omega
  have hc : Fintype.card {σ : Equiv.Perm (Fin 1) // AvS2 σ ∧ ¬ IsSkewDec σ} =
      Fintype.card (Equiv.Perm (Fin 1)) :=
    Fintype.card_congr ⟨fun x => x.1, fun σ => ⟨σ, h1 σ⟩, fun _ => rfl, fun _ => rfl⟩
  rw [hc, Fintype.card_perm]; simp

/-- Helper: reindex `Perm (Fin m)` along an equality `m = m'`. -/
def permCast {m m' : ℕ} (h : m = m') (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m') :=
  h ▸ σ

lemma permCast_val {m m' : ℕ} (h : m = m') (σ : Equiv.Perm (Fin m)) (i : Fin m') :
    (permCast h σ i).val = (σ ⟨i.val, by omega⟩).val := by
  subst h; rfl

lemma avS2_permCast_iff {m m' : ℕ} (h : m = m') (σ : Equiv.Perm (Fin m)) :
    AvS2 (permCast h σ) ↔ AvS2 σ := by
  subst h; rfl

lemma isSkewDec_permCast_iff {m m' : ℕ} (h : m = m') (σ : Equiv.Perm (Fin m)) :
    IsSkewDec (permCast h σ) ↔ IsSkewDec σ := by
  subst h; rfl

/-- Skew-sum decomposition recurrence: `f2 m = I2 m + ∑ k ∈ Ico 1 m, I2 k * f2 (m - k)`. -/
lemma f2_skew_recurrence (m : ℕ) (hm : 1 ≤ m) :
    f2 m = I2 m + ∑ k ∈ Finset.Ico 1 m, I2 k * f2 (m - k) := by
  simp only [f2, I2, show m ≠ 0 by omega, ↓reduceIte]
  have hpart : Fintype.card {σ : Equiv.Perm (Fin m) // AvS2 σ} =
      Fintype.card {σ : Equiv.Perm (Fin m) // AvS2 σ ∧ ¬ IsSkewDec σ} +
      Fintype.card {σ : Equiv.Perm (Fin m) // AvS2 σ ∧ IsSkewDec σ} := by
    simp only [Fintype.card_subtype]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext σ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]; intro σ h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact h1.2.2 h2.2.2
  rw [hpart]
  congr 1
  have hsum : ∑ k ∈ Finset.Ico 1 m,
      (if k = 0 then 0 else Fintype.card {α : Equiv.Perm (Fin k) // AvS2 α ∧ ¬ IsSkewDec α}) *
      (if m - k = 0 then 0 else Fintype.card {β : Equiv.Perm (Fin (m - k)) // AvS2 β}) =
      Fintype.card (Σ k : {k : ℕ // k ∈ Finset.Ico 1 m},
        {α : Equiv.Perm (Fin k.1) // AvS2 α ∧ ¬ IsSkewDec α} ×
        {β : Equiv.Perm (Fin (m - k.1)) // AvS2 β}) := by
    rw [Fintype.card_sigma, ← Finset.sum_attach (Finset.Ico 1 m)]
    refine Finset.sum_congr rfl ?_
    intro ⟨k, hk⟩ _
    rw [Finset.mem_Ico] at hk
    simp [show k ≠ 0 by omega, show m - k ≠ 0 by omega, Fintype.card_prod]
  rw [hsum]
  symm
  refine Fintype.card_of_bijective (f := fun x =>
    ⟨permCast (by have := x.1.2; rw [Finset.mem_Ico] at this; omega) (skewSum x.2.1.1 x.2.2.1),
      by
        have hk := x.1.2; rw [Finset.mem_Ico] at hk
        rw [avS2_permCast_iff, isSkewDec_permCast_iff, avS2_skewSum_iff]
        refine ⟨⟨x.2.1.2.1, x.2.2.2⟩, x.1.1, by omega, by omega, ?_⟩
        intro i hi; rw [skewSum_lt _ _ i hi]; omega⟩) ⟨?_, ?_⟩
  · intro ⟨⟨k₁, hk₁⟩, ⟨α₁, hα₁⟩, ⟨β₁, hβ₁⟩⟩ ⟨⟨k₂, hk₂⟩, ⟨α₂, hα₂⟩, ⟨β₂, hβ₂⟩⟩ heq
    dsimp only at α₁ β₁ hα₁ hβ₁ α₂ β₂ hα₂ hβ₂ heq
    have hk₁' := Finset.mem_Ico.mp hk₁
    have hk₂' := Finset.mem_Ico.mp hk₂
    have hperm : permCast (by omega : k₁ + (m - k₁) = m) (skewSum α₁ β₁) =
        permCast (by omega : k₂ + (m - k₂) = m) (skewSum α₂ β₂) := congr_arg Subtype.val heq
    have hfc1 : firstCompSize (permCast (by omega : k₁ + (m - k₁) = m) (skewSum α₁ β₁)) = k₁ := by
      have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (τ : Equiv.Perm (Fin n₁)),
          firstCompSize (permCast h τ) = firstCompSize τ := by intro _ _ h _; subst h; rfl
      rw [hcast, firstCompSize_skewSum hk₁'.1 (by omega) α₁ hα₁.2 β₁]
    have hfc2 : firstCompSize (permCast (by omega : k₂ + (m - k₂) = m) (skewSum α₂ β₂)) = k₂ := by
      have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (τ : Equiv.Perm (Fin n₁)),
          firstCompSize (permCast h τ) = firstCompSize τ := by intro _ _ h _; subst h; rfl
      rw [hcast, firstCompSize_skewSum hk₂'.1 (by omega) α₂ hα₂.2 β₂]
    have hk_eq : k₁ = k₂ := by rw [← hfc1, hperm, hfc2]
    subst hk_eq
    have hskew_eq : skewSum α₁ β₁ = skewSum α₂ β₂ := by
      ext i
      have hi : i.val < m := by have := i.isLt; omega
      have := congr_arg (fun τ : Equiv.Perm (Fin m) => (τ ⟨i.val, hi⟩).val) hperm
      simpa [permCast_val] using this
    have hα_eq : α₁ = α₂ := by
      ext i
      have hi : i.val < k₁ + (m - k₁) := by have := i.isLt; omega
      have := congr_arg (fun τ : Equiv.Perm (Fin (k₁ + (m - k₁))) => (τ ⟨i.val, hi⟩).val) hskew_eq
      rw [skewSum_lt _ _ _ i.isLt, skewSum_lt _ _ _ i.isLt] at this
      have hfin : (⟨i.val, i.isLt⟩ : Fin k₁) = i := rfl
      rw [hfin] at this
      omega
    have hβ_eq : β₁ = β₂ := by
      ext i
      have hi : i.val + k₁ < k₁ + (m - k₁) := by have := i.isLt; omega
      have := congr_arg (fun τ : Equiv.Perm (Fin (k₁ + (m - k₁))) => (τ ⟨i.val + k₁, hi⟩).val) hskew_eq
      rw [skewSum_ge _ _ _ (by simp), skewSum_ge _ _ _ (by simp)] at this
      simpa using this
    subst hα_eq; subst hβ_eq; rfl
  · intro ⟨σ, hσ, hdec⟩
    set k := firstCompSize σ
    have hk_pos : 1 ≤ k := firstCompSize_pos hm σ
    have hk_lt : k < m := by
      have hle := firstCompSize_le σ
      have hne : k ≠ m := mt (firstCompSize_eq_m_iff σ).mp (not_not.mpr hdec)
      omega
    have hcut : IsSkewCut σ k := by
      rcases firstCompSize_spec σ with h | heq
      · exact h
      · omega
    have hge := isSkewCut_ge hcut
    let α : Equiv.Perm (Fin k) :=
      Equiv.ofBijective (fun i : Fin k => ⟨(σ ⟨i.val, by omega⟩).val - (m - k), by
        have := hcut.2.2 ⟨i.val, by omega⟩ i.isLt; omega⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
        intro i₁ i₂ heq
        have h1 := hcut.2.2 ⟨i₁.val, by omega⟩ i₁.isLt
        have h2 := hcut.2.2 ⟨i₂.val, by omega⟩ i₂.isLt
        have hval : (σ ⟨i₁.val, by omega⟩).val = (σ ⟨i₂.val, by omega⟩).val := by
          have := congr_arg Fin.val heq; dsimp at this; omega
        have := σ.injective (Fin.ext hval)
        exact Fin.ext (by have := congr_arg Fin.val this; dsimp at this; exact this), rfl⟩)
    let β : Equiv.Perm (Fin (m - k)) :=
      Equiv.ofBijective (fun i : Fin (m - k) => ⟨(σ ⟨i.val + k, by omega⟩).val,
        hge ⟨i.val + k, by omega⟩ (by simp)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
        intro i₁ i₂ heq
        have hval : (σ ⟨i₁.val + k, by omega⟩).val = (σ ⟨i₂.val + k, by omega⟩).val := by
          have := congr_arg Fin.val heq; dsimp at this; exact this
        have := σ.injective (Fin.ext hval)
        exact Fin.ext (by have := congr_arg Fin.val this; dsimp at this; omega), rfl⟩)
    have hrec : permCast (by omega : k + (m - k) = m) (skewSum α β) = σ := by
      ext i
      rw [permCast_val]
      by_cases hi : i.val < k
      · rw [skewSum_lt α β _ hi]
        have h1 := hcut.2.2 i hi
        dsimp [α]; omega
      · rw [skewSum_ge α β _ (not_lt.mp hi)]
        dsimp [β]
        congr 2; ext; simp; omega
    have hαβ_av : AvS2 α ∧ AvS2 β := by
      rw [← avS2_skewSum_iff, ← avS2_permCast_iff (by omega : k + (m - k) = m), hrec]
      exact hσ
    have hα_indec : ¬ IsSkewDec α := by
      rintro ⟨j, hj1, hj2, hj3⟩
      have hjcut : IsSkewCut σ j := by
        refine ⟨hj1, by omega, ?_⟩
        intro i hi
        have h1 := hj3 ⟨i.val, by omega⟩ hi
        have h2 := hcut.2.2 i (by omega)
        dsimp [α] at h1; omega
      have := firstCompSize_min σ hjcut
      omega
    refine ⟨⟨⟨k, Finset.mem_Ico.mpr ⟨hk_pos, hk_lt⟩⟩, ⟨α, hαβ_av.1, hα_indec⟩, ⟨β, hαβ_av.2⟩⟩, ?_⟩
    exact Subtype.ext hrec

/-! ### Prepending `0` and prepending `m` in S2 -/

def prependZero {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (τ i).succ)
  invFun := Fin.cases 0 (fun y => (τ.symm y).succ)
  left_inv i := by refine Fin.cases ?_ ?_ i <;> simp
  right_inv y := by refine Fin.cases ?_ ?_ y <;> simp

lemma avS2_prependZero_iff {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    AvS2 (prependZero τ) ↔ AvS2 τ := by
  have h1 : ∀ {r : ℕ} (π : Fin r → ℕ), Contains τ π → Contains (prependZero τ) π := by
    intro r π ⟨f, hf, hord⟩
    refine ⟨fun x => (f x).succ, fun a b hab => Fin.succ_lt_succ_iff.mpr (hf hab), ?_⟩
    intro a b; simp [prependZero, hord a b]
  constructor
  · intro h
    exact ⟨fun c => h.1 (h1 _ c), fun c => h.2.1 (h1 _ c), fun c => h.2.2 (h1 _ c)⟩
  · intro hτ
    refine ⟨?_, ?_, ?_⟩
    · rw [contains_3124_iff]
      rintro ⟨i, j, k, l, hij, hjk, hkl, h1', h2', h3'⟩
      have hi0 : i ≠ 0 := by
        intro heq; subst heq; simp [prependZero] at h2'
      obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (show j ≠ 0 by intro h; subst h; exact absurd hij (Fin.not_lt_zero _))
      obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr (show k ≠ 0 by intro h; subst h; exact absurd (lt_trans hij hjk) (Fin.not_lt_zero _))
      obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.mpr (show l ≠ 0 by intro h; subst h; exact absurd (lt_trans (lt_trans hij hjk) hkl) (Fin.not_lt_zero _))
      simp only [prependZero, Fin.cases_succ, Fin.succ_lt_succ_iff, Equiv.coe_fn_mk] at hij hjk hkl h1' h2' h3'
      exact hτ.1 ((contains_3124_iff τ).mpr ⟨i', j', k', l', hij, hjk, hkl, h1', h2', h3'⟩)
    · intro h42
      rcases (contains_42153_or_24153_iff (prependZero τ)).mp (Or.inl h42) with
        ⟨i₁, i₂, j, k, l, hi₁j, hi₂j, hjk, hkl, h1', h2', h3', h4'⟩
      have hi₁0 : i₁ ≠ 0 := by intro heq; subst heq; simp [prependZero] at h1'
      have hi₂0 : i₂ ≠ 0 := by intro heq; subst heq; simp [prependZero] at h3'
      obtain ⟨i₁', rfl⟩ := Fin.exists_succ_eq.mpr hi₁0
      obtain ⟨i₂', rfl⟩ := Fin.exists_succ_eq.mpr hi₂0
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (show j ≠ 0 by intro h; subst h; exact absurd hi₁j (Fin.not_lt_zero _))
      obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr (show k ≠ 0 by intro h; subst h; exact absurd (lt_trans hi₁j hjk) (Fin.not_lt_zero _))
      obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.mpr (show l ≠ 0 by intro h; subst h; exact absurd (lt_trans (lt_trans hi₁j hjk) hkl) (Fin.not_lt_zero _))
      simp only [prependZero, Fin.cases_succ, Fin.succ_lt_succ_iff, Equiv.coe_fn_mk] at hi₁j hi₂j hjk hkl h1' h2' h3' h4'
      rcases (contains_42153_or_24153_iff τ).mpr ⟨i₁', i₂', j', k', l', hi₁j, hi₂j, hjk, hkl, h1', h2', h3', h4'⟩ with ha | hb
      · exact hτ.2.1 ha
      · exact hτ.2.2 hb
    · intro h24
      rcases (contains_42153_or_24153_iff (prependZero τ)).mp (Or.inr h24) with
        ⟨i₁, i₂, j, k, l, hi₁j, hi₂j, hjk, hkl, h1', h2', h3', h4'⟩
      have hi₁0 : i₁ ≠ 0 := by intro heq; subst heq; simp [prependZero] at h1'
      have hi₂0 : i₂ ≠ 0 := by intro heq; subst heq; simp [prependZero] at h3'
      obtain ⟨i₁', rfl⟩ := Fin.exists_succ_eq.mpr hi₁0
      obtain ⟨i₂', rfl⟩ := Fin.exists_succ_eq.mpr hi₂0
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (show j ≠ 0 by intro h; subst h; exact absurd hi₁j (Fin.not_lt_zero _))
      obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr (show k ≠ 0 by intro h; subst h; exact absurd (lt_trans hi₁j hjk) (Fin.not_lt_zero _))
      obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.mpr (show l ≠ 0 by intro h; subst h; exact absurd (lt_trans (lt_trans hi₁j hjk) hkl) (Fin.not_lt_zero _))
      simp only [prependZero, Fin.cases_succ, Fin.succ_lt_succ_iff, Equiv.coe_fn_mk] at hi₁j hi₂j hjk hkl h1' h2' h3' h4'
      rcases (contains_42153_or_24153_iff τ).mpr ⟨i₁', i₂', j', k', l', hi₁j, hi₂j, hjk, hkl, h1', h2', h3', h4'⟩ with ha | hb
      · exact hτ.2.1 ha
      · exact hτ.2.2 hb

lemma card_S2_start_zero (m : ℕ) (hm : 1 ≤ m) :
    Fintype.card {σ : Equiv.Perm (Fin (m + 1)) // AvS2 σ ∧ ¬ IsSkewDec σ ∧ σ 0 = 0} = f2 m := by
  simp only [f2, show m ≠ 0 by omega, ↓reduceIte]
  symm
  refine Fintype.card_of_bijective (f := fun x =>
    ⟨prependZero x.1, (avS2_prependZero_iff x.1).mpr x.2, by
      rintro ⟨k, hk1, hk2, hk3⟩
      have h0 := hk3 0 hk1
      simp [prependZero] at h0; omega, by simp [prependZero]⟩) ⟨?_, ?_⟩
  · intro ⟨τ₁, _⟩ ⟨τ₂, _⟩ heq
    apply Subtype.ext
    ext i
    have := Equiv.congr_fun (congr_arg Subtype.val heq) i.succ
    simp only [prependZero, Fin.cases_succ, Equiv.coe_fn_mk] at this
    exact congr_arg Fin.val (Fin.succ_injective _ this)
  · intro ⟨σ, hσ, _, h0⟩
    let τ : Equiv.Perm (Fin m) :=
      Equiv.ofBijective (fun i : Fin m =>
        (σ i.succ).pred (by intro heq; have := σ.injective (heq.trans h0.symm); exact Fin.succ_ne_zero i this))
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
        intro i₁ i₂ heq
        have h1 : σ i₁.succ = σ i₂.succ := by
          have := congr_arg Fin.succ heq
          simpa using this
        exact Fin.succ_injective _ (σ.injective h1), rfl⟩)
    have hrec : prependZero τ = σ := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [prependZero, h0]
      · intro j; simp [prependZero, τ]
    refine ⟨⟨τ, (avS2_prependZero_iff τ).mp (hrec.symm ▸ hσ)⟩, Subtype.ext hrec⟩

lemma card_S2_not_start_max (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card {β : Equiv.Perm (Fin n) // AvS2 β ∧ β ⟨0, by omega⟩ ≠ ⟨n - 1, by omega⟩} =
    f2 n - f2 (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hm : 1 ≤ m := by omega
  simp only [Nat.add_sub_cancel, f2, show m + 1 ≠ 0 by omega, show m ≠ 0 by omega, ↓reduceIte]
  have hpart : Fintype.card {β : Equiv.Perm (Fin (m + 1)) // AvS2 β} =
      Fintype.card {β : Equiv.Perm (Fin (m + 1)) // AvS2 β ∧ β ⟨0, by omega⟩ ≠ ⟨m, by omega⟩} +
      Fintype.card {β : Equiv.Perm (Fin (m + 1)) // AvS2 β ∧ β ⟨0, by omega⟩ = ⟨m, by omega⟩} := by
    simp only [Fintype.card_subtype]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext β; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · rw [Finset.disjoint_left]; intro β h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact h1.2.2 h2.2.2
  have hmax : Fintype.card {β : Equiv.Perm (Fin (m + 1)) // AvS2 β ∧ β ⟨0, by omega⟩ = ⟨m, by omega⟩} =
      Fintype.card {τ : Equiv.Perm (Fin m) // AvS2 τ} := by
    symm
    refine Fintype.card_of_bijective (f := fun x =>
      ⟨permCast (by omega : 1 + m = m + 1) (skewSum (Equiv.refl (Fin 1)) x.1), by
        rw [avS2_permCast_iff, avS2_skewSum_iff]
        refine ⟨⟨?_, x.2⟩, ?_⟩
        · refine ⟨?_, ?_, ?_⟩
          · rw [contains_3124_iff]; rintro ⟨i, j, _, _, hij, _, _, _, _, _⟩; omega
          · intro h; rcases (contains_42153_or_24153_iff _).mp (Or.inl h) with ⟨i₁, _, j, _, _, hi₁j, _, _, _, _, _, _, _⟩; omega
          · intro h; rcases (contains_42153_or_24153_iff _).mp (Or.inr h) with ⟨i₁, _, j, _, _, hi₁j, _, _, _, _, _, _, _⟩; omega
        · ext; rw [permCast_val, skewSum_lt _ _ _ (by simp)]; simp⟩) ⟨?_, ?_⟩
    · intro ⟨τ₁, _⟩ ⟨τ₂, _⟩ heq
      apply Subtype.ext; ext i
      have h1 := congr_arg (fun β : Equiv.Perm (Fin (m + 1)) => (β ⟨i.val + 1, by omega⟩).val)
        (congr_arg Subtype.val heq)
      simp only [permCast_val] at h1
      rw [skewSum_ge _ _ _ (by simp), skewSum_ge _ _ _ (by simp)] at h1
      simpa using h1
    · intro ⟨β, hβ, h0⟩
      have hcut : IsSkewCut β 1 := by
        refine ⟨by omega, by omega, ?_⟩
        intro i hi
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi0, h0]; simp
      have hge := isSkewCut_ge hcut
      let τ : Equiv.Perm (Fin m) :=
        Equiv.ofBijective (fun i : Fin m => ⟨(β ⟨i.val + 1, by omega⟩).val, by
          have := hge ⟨i.val + 1, by omega⟩ (by simp); omega⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
          intro i₁ i₂ heq
          have hval : (β ⟨i₁.val + 1, by omega⟩).val = (β ⟨i₂.val + 1, by omega⟩).val := by
            have := congr_arg Fin.val heq; dsimp at this; exact this
          have := β.injective (Fin.ext hval)
          exact Fin.ext (by have := congr_arg Fin.val this; dsimp at this; omega), rfl⟩)
      have hrec : permCast (by omega : 1 + m = m + 1) (skewSum (Equiv.refl (Fin 1)) τ) = β := by
        ext i; rw [permCast_val]
        by_cases hi : i.val < 1
        · rw [skewSum_lt _ _ _ hi]
          have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          have h0v : (β i).val = m := by rw [hi0, h0]
          simp [h0v]
        · rw [skewSum_ge _ _ _ (not_lt.mp hi)]
          simp only [τ, Equiv.ofBijective_apply]
          have hfin : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp; omega)
          rw [hfin]
      have hτ : AvS2 τ := ((avS2_skewSum_iff _ _).mp ((avS2_permCast_iff _ _).mp (hrec.symm ▸ hβ))).2
      exact ⟨⟨τ, hτ⟩, Subtype.ext hrec⟩
  rw [hpart, hmax]; convert (Nat.add_sub_cancel _ _).symm; omega

/-! ### The `1`-decomposition bijection for skew-indecomposable permutations in S2 -/

/-- Inflate the last element `rStar` of the first skew-indecomposable component of `β`
by inserting `0` before it and replacing `rStar` with `α` of length `k`. -/
noncomputable def inflateS2 {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin n)) (hβ0 : β ⟨0, by omega⟩ ≠ ⟨n - 1, by omega⟩) :
    Equiv.Perm (Fin (k + n)) :=
  let s := firstCompSize β
  have hs_ge2 : 2 ≤ s := by
    have hs1 := firstCompSize_pos (by omega : 1 ≤ n) β
    by_contra hlt; push Not at hlt
    have hs_eq1 : s = 1 := by omega
    rcases firstCompSize_spec β with hcut | heq
    · have h0 := hcut.2.2 ⟨0, by omega⟩ (by simp; omega)
      have hval : (β ⟨0, by omega⟩).val = n - 1 := by omega
      exact hβ0 (Fin.ext hval)
    · omega
  have hs_le : s ≤ n := firstCompSize_le β
  let rStar : ℕ := (β ⟨s - 1, by omega⟩).val
  have hrStar_lt : rStar < n := (β ⟨s - 1, by omega⟩).isLt
  have hge_s : ∀ i : Fin n, i.val < s → n - s ≤ (β i).val := by
    intro i hi
    rcases firstCompSize_spec β with hcut | heq
    · exact hcut.2.2 i hi
    · have : s = n := heq; omega
  have hlt_s : ∀ i : Fin n, s ≤ i.val → (β i).val < n - s := by
    intro i hi
    rcases firstCompSize_spec β with hcut | heq
    · exact isSkewCut_ge hcut i hi
    · have : s = n := heq; have := i.isLt; omega
  have hrStar_gt : n - s < rStar := by
    have hge_r := hge_s ⟨s - 1, by omega⟩ (by dsimp; omega)
    by_contra hle; push Not at hle
    have heq_r : rStar = n - s := by omega
    have hcut_sm1 : IsSkewCut β (s - 1) := by
      refine ⟨by omega, by omega, ?_⟩
      intro i hi
      have h1 := hge_s i (by omega)
      have hne : β i ≠ β ⟨s - 1, by omega⟩ := fun h => by
        have := β.injective h; have := congr_arg Fin.val this; dsimp at this; omega
      have hne_val : (β i).val ≠ rStar := fun h => hne (Fin.ext h)
      omega
    have := firstCompSize_min β hcut_sm1
    omega
  Equiv.ofBijective
    (fun i : Fin (k + n) =>
      if h1 : i.val < s - 1 then
        let y := (β ⟨i.val, by omega⟩).val
        if y < rStar then ⟨y + 1, by omega⟩ else ⟨y + k, by omega⟩
      else if h2 : i.val = s - 1 then
        ⟨0, by omega⟩
      else if h3 : i.val < s + k then
        ⟨rStar + 1 + (α ⟨i.val - s, by omega⟩).val, by omega⟩
      else
        ⟨(β ⟨i.val - k, by omega⟩).val + 1, by omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro i₁ i₂ heq
      have hval := congr_arg Fin.val heq
      simp only at hval
      split_ifs at hval
      all_goals
        simp only [Fin.val_mk] at hval
        try (exfalso; have := (β ⟨i₁.val - k, by omega⟩).isLt; omega)
        try (exfalso; have := (β ⟨i₂.val - k, by omega⟩).isLt; omega)
        try (exfalso; have := hlt_s ⟨i₁.val - k, by omega⟩ (by dsimp; omega); omega)
        try (exfalso; have := hlt_s ⟨i₂.val - k, by omega⟩ (by dsimp; omega); omega)
        try (exfalso; have := (α ⟨i₁.val - s, by omega⟩).isLt; omega)
        try (exfalso; have := (α ⟨i₂.val - s, by omega⟩).isLt; omega)
        try (ext; omega)
        try (have hβ := β.injective (Fin.ext (by omega : (β ⟨i₁.val, by omega⟩).val = (β ⟨i₂.val, by omega⟩).val));
             exact Fin.ext (by have := congr_arg Fin.val hβ; dsimp at this; exact this))
        try (exfalso; have hne : β ⟨i₂.val, by omega⟩ ≠ β ⟨s - 1, by omega⟩ := fun h => by
               have := β.injective h; have := congr_arg Fin.val this; dsimp at this; omega
             have : (β ⟨i₂.val, by omega⟩).val ≠ rStar := fun h => hne (Fin.ext h); omega)
        try (exfalso; have hne : β ⟨i₁.val, by omega⟩ ≠ β ⟨s - 1, by omega⟩ := fun h => by
               have := β.injective h; have := congr_arg Fin.val this; dsimp at this; omega
             have : (β ⟨i₁.val, by omega⟩).val ≠ rStar := fun h => hne (Fin.ext h); omega)
        try (exfalso; have hβ := β.injective (Fin.ext (by omega : (β ⟨i₁.val, by omega⟩).val = (β ⟨i₂.val - k, by omega⟩).val));
             have := congr_arg Fin.val hβ; dsimp at this; omega)
        try (exfalso; have hβ := β.injective (Fin.ext (by omega : (β ⟨i₁.val - k, by omega⟩).val = (β ⟨i₂.val, by omega⟩).val));
             have := congr_arg Fin.val hβ; dsimp at this; omega)
        try (have hα := α.injective (Fin.ext (by omega : (α ⟨i₁.val - s, by omega⟩).val = (α ⟨i₂.val - s, by omega⟩).val));
             have := congr_arg Fin.val hα; dsimp at this; ext; omega)
        try (have hβ := β.injective (Fin.ext (by omega : (β ⟨i₁.val - k, by omega⟩).val = (β ⟨i₂.val - k, by omega⟩).val));
             have := congr_arg Fin.val hβ; dsimp at this; ext; omega), rfl⟩)

/-- Helper lemma: values of `inflateS2` in each of the 4 regions. -/
lemma inflateS2_spec {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin n)) (hβ0 : β ⟨0, by omega⟩ ≠ ⟨n - 1, by omega⟩) :
    let s := firstCompSize β
    let rStar := (β ⟨s - 1, by have := firstCompSize_le β; have := firstCompSize_pos (by omega : 1 ≤ n) β; omega⟩).val
    let σ := inflateS2 hk hn α β hβ0
    (2 ≤ s ∧ s ≤ n ∧ n - s < rStar ∧ rStar < n) ∧
    (∀ (i : Fin (k + n)) (hi : i.val < s - 1),
      (σ i).val = if (β ⟨i.val, by have : s ≤ n := firstCompSize_le β; omega⟩).val < rStar
        then (β ⟨i.val, by have : s ≤ n := firstCompSize_le β; omega⟩).val + 1
        else (β ⟨i.val, by have : s ≤ n := firstCompSize_le β; omega⟩).val + k) ∧
    (∀ i : Fin (k + n), i.val = s - 1 → (σ i).val = 0) ∧
    (∀ (i : Fin (k + n)) (h1 : s ≤ i.val) (h2 : i.val < s + k),
      (σ i).val = rStar + 1 + (α ⟨i.val - s, by omega⟩).val) ∧
    (∀ (i : Fin (k + n)) (h1 : s + k ≤ i.val),
      (σ i).val = (β ⟨i.val - k, by omega⟩).val + 1) := by
  have hs_le : firstCompSize β ≤ n := firstCompSize_le β
  have hs_ge2 : 2 ≤ firstCompSize β := by
    have hs1 := firstCompSize_pos (by omega : 1 ≤ n) β
    by_contra hlt; push Not at hlt
    rcases firstCompSize_spec β with hcut | heq
    · have h0 := hcut.2.2 ⟨0, by omega⟩ (by dsimp; omega)
      have hlt0 := (β ⟨0, by omega⟩).isLt
      exact hβ0 (Fin.ext (by dsimp; omega))
    · omega
  have hrStar_gt : n - firstCompSize β < (β ⟨firstCompSize β - 1, by omega⟩).val := by
    have hge_s : ∀ i : Fin n, i.val < firstCompSize β → n - firstCompSize β ≤ (β i).val := by
      intro i hi; rcases firstCompSize_spec β with hcut | heq
      · exact hcut.2.2 i hi
      · rw [heq]; omega
    have hge_r := hge_s ⟨firstCompSize β - 1, by omega⟩ (by dsimp; omega)
    by_contra hle; push Not at hle
    have hcut_sm1 : IsSkewCut β (firstCompSize β - 1) := by
      refine ⟨by omega, by omega, ?_⟩
      intro i hi
      have h1 := hge_s i (by omega)
      have hne : β i ≠ β ⟨firstCompSize β - 1, by omega⟩ := fun h => by
        have := β.injective h; have := congr_arg Fin.val this; dsimp at this; omega
      have hne_val : (β i).val ≠ (β ⟨firstCompSize β - 1, by omega⟩).val := fun h => hne (Fin.ext h)
      omega
    have := firstCompSize_min β hcut_sm1
    omega
  refine ⟨⟨hs_ge2, hs_le, hrStar_gt, (β ⟨firstCompSize β - 1, by omega⟩).isLt⟩, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [inflateS2, Equiv.ofBijective_apply, dif_pos hi]
    split_ifs <;> rfl
  · intro i hi
    have h1 : ¬ i.val < firstCompSize β - 1 := by omega
    simp only [inflateS2, Equiv.ofBijective_apply, dif_neg h1, dif_pos hi]
  · intro i hi1 hi2
    have h1 : ¬ i.val < firstCompSize β - 1 := by omega
    have h2 : i.val ≠ firstCompSize β - 1 := by omega
    simp only [inflateS2, Equiv.ofBijective_apply, dif_neg h1, dif_neg h2, dif_pos hi2]
  · intro i hi
    have h1 : ¬ i.val < firstCompSize β - 1 := by omega
    have h2 : i.val ≠ firstCompSize β - 1 := by omega
    have h3 : ¬ i.val < firstCompSize β + k := by omega
    simp only [inflateS2, Equiv.ofBijective_apply, dif_neg h1, dif_neg h2, dif_neg h3]

lemma inflateS2_order_beta {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin n)) (hβ0 : β ⟨0, by omega⟩ ≠ ⟨n - 1, by omega⟩)
    (i j : Fin (k + n))
    (hi0 : i.val ≠ firstCompSize β - 1) (hj0 : j.val ≠ firstCompSize β - 1)
    (hnot_both_R1 : ¬ (firstCompSize β ≤ i.val ∧ i.val < firstCompSize β + k ∧
                       firstCompSize β ≤ j.val ∧ j.val < firstCompSize β + k)) :
    let s := firstCompSize β
    let mapIdx : Fin (k + n) → Fin n := fun x =>
      if hx1 : x.val < s - 1 then ⟨x.val, by have := firstCompSize_le β; omega⟩
      else if hx2 : x.val < s + k then ⟨s - 1, by have := firstCompSize_le β; have := firstCompSize_pos (by omega : 1 ≤ n) β; omega⟩
      else ⟨x.val - k, by omega⟩
    (inflateS2 hk hn α β hβ0 i < inflateS2 hk hn α β hβ0 j ↔ β (mapIdx i) < β (mapIdx j)) := by
  obtain ⟨⟨hs_ge2, hs_le, hrStar_gt, hrStar_lt⟩, hL, h0, hR1, hR2⟩ := inflateS2_spec hk hn α β hβ0
  set s := firstCompSize β with hs_def
  simp only [← hs_def] at hrStar_gt hrStar_lt hL hR1
  set rStar := (β ⟨s - 1, by omega⟩).val
  have hlt_s : ∀ x : Fin n, s ≤ x.val → (β x).val < n - s := by
    intro x hx; rcases firstCompSize_spec β with hcut | heq
    · exact isSkewCut_ge hcut x hx
    · have : s = n := heq; have := x.isLt; omega
  dsimp only
  simp only [← hs_def]
  rw [Fin.lt_def, Fin.lt_def]
  -- Case split on which region i and j belong to (L, R1, R2)
  by_cases hiL : i.val < s - 1
  · rw [dif_pos hiL, hL i hiL]
    have hne_i : (β ⟨i.val, by omega⟩).val ≠ rStar := by
      intro h; have := β.injective (Fin.ext h); have := congr_arg Fin.val this; dsimp at this; omega
    by_cases hjL : j.val < s - 1
    · rw [dif_pos hjL, hL j hjL]
      have hne_j : (β ⟨j.val, by omega⟩).val ≠ rStar := by
        intro h; have := β.injective (Fin.ext h); have := congr_arg Fin.val this; dsimp at this; omega
      split_ifs <;> omega
    · by_cases hjR1 : j.val < s + k
      · rw [dif_neg hjL, dif_pos hjR1, hR1 j (by omega) hjR1]
        have hαj := (α ⟨j.val - s, by omega⟩).isLt
        split_ifs <;> omega
      · rw [dif_neg hjL, dif_neg hjR1, hR2 j (by omega)]
        have hj_lt := hlt_s ⟨j.val - k, by omega⟩ (by dsimp; omega)
        split_ifs <;> omega
  · by_cases hiR1 : i.val < s + k
    · rw [dif_neg hiL, dif_pos hiR1, hR1 i (by omega) hiR1]
      have hαi := (α ⟨i.val - s, by omega⟩).isLt
      by_cases hjL : j.val < s - 1
      · rw [dif_pos hjL, hL j hjL]
        have hne_j : (β ⟨j.val, by omega⟩).val ≠ rStar := by
          intro h; have := β.injective (Fin.ext h); have := congr_arg Fin.val this; dsimp at this; omega
        split_ifs <;> omega
      · by_cases hjR1 : j.val < s + k
        · exfalso; exact hnot_both_R1 ⟨by omega, hiR1, by omega, hjR1⟩
        · rw [dif_neg hjL, dif_neg hjR1, hR2 j (by omega)]
          have hj_lt := hlt_s ⟨j.val - k, by omega⟩ (by dsimp; omega)
          omega
    · rw [dif_neg hiL, dif_neg hiR1, hR2 i (by omega)]
      have hi_lt := hlt_s ⟨i.val - k, by omega⟩ (by dsimp; omega)
      by_cases hjL : j.val < s - 1
      · rw [dif_pos hjL, hL j hjL]
        have hne_j : (β ⟨j.val, by omega⟩).val ≠ rStar := by
          intro h; have := β.injective (Fin.ext h); have := congr_arg Fin.val this; dsimp at this; omega
        split_ifs <;> omega
      · by_cases hjR1 : j.val < s + k
        · rw [dif_neg hjL, dif_pos hjR1, hR1 j (by omega) hjR1]
          have hαj := (α ⟨j.val - s, by omega⟩).isLt
          omega
        · rw [dif_neg hjL, dif_neg hjR1, hR2 j (by omega)]
          omega

lemma inflateS2_mem {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (α : Equiv.Perm (Fin k)) (hα : AvS2 α)
    (β : Equiv.Perm (Fin n)) (hβ : AvS2 β) (hβ0 : β ⟨0, by omega⟩ ≠ ⟨n - 1, by omega⟩) :
    let σ := inflateS2 hk hn α β hβ0
    AvS2 σ ∧ ¬ IsSkewDec σ ∧ σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by
  obtain ⟨⟨hs_ge2, hs_le, hrStar_gt, hrStar_lt⟩, hL, h0, hR1, hR2⟩ := inflateS2_spec hk hn α β hβ0
  set s := firstCompSize β with hs_def
  simp only [← hs_def] at hrStar_gt hrStar_lt hL hR1
  set rStar := (β ⟨s - 1, by omega⟩).val
  set σ := inflateS2 hk hn α β hβ0
  have hlt_s : ∀ x : Fin n, s ≤ x.val → (β x).val < n - s := by
    intro x hx; rcases firstCompSize_spec β with hcut | heq
    · exact isSkewCut_ge hcut x hx
    · have : s = n := heq; have := x.isLt; omega
  have hge_s : ∀ x : Fin n, x.val < s → n - s ≤ (β x).val := by
    intro x hx; rcases firstCompSize_spec β with hcut | heq
    · exact hcut.2.2 x hx
    · have : s = n := heq; omega
  -- 1. σ 0 ≠ 0
  have hσ0 : σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by
    intro heq
    have hval : (σ ⟨0, by omega⟩).val = 0 := congr_arg Fin.val heq
    rw [hL ⟨0, by omega⟩ (by simp; omega)] at hval
    split_ifs at hval <;> omega
  -- 2. ¬ IsSkewDec σ
  have hindec : ¬ IsSkewDec σ := by
    rintro ⟨c, hc1, hc2, hc3⟩
    -- c ≤ s - 1 (since σ (s - 1) = 0, so s - 1 cannot be < c!)
    have hc_le : c ≤ s - 1 := by
      by_contra hgt; push Not at hgt
      have h1 := hc3 ⟨s - 1, by omega⟩ (by simp; omega)
      rw [h0 ⟨s - 1, by omega⟩ rfl] at h1
      omega
    -- Then c is a proper skew cut of β!
    have hcut_β : IsSkewCut β c := by
      refine ⟨hc1, by omega, ?_⟩
      intro i hi
      have h1 := hc3 ⟨i.val, by omega⟩ hi
      rw [hL ⟨i.val, by omega⟩ (by simp; omega)] at h1
      simp only [Fin.val_mk, Fin.eta] at h1
      split_ifs at h1 with hlt
      · omega
      · omega
    have := firstCompSize_min β hcut_β
    omega
  -- 3. AvS2 σ
  -- Helper: mapIdx sends L ∪ R1 ∪ R2 to Fin n
  let mapIdx : Fin (k + n) → Fin n := fun x =>
    if hx1 : x.val < s - 1 then ⟨x.val, by omega⟩
    else if hx2 : x.val < s + k then ⟨s - 1, by omega⟩
    else ⟨x.val - k, by omega⟩
  have hmap_lt : ∀ x y : Fin (k + n), x < y →
      x.val ≠ s - 1 → y.val ≠ s - 1 →
      ¬ (s ≤ x.val ∧ x.val < s + k ∧ s ≤ y.val ∧ y.val < s + k) →
      mapIdx x < mapIdx y := by
    intro x y hxy hx0 hy0 hnot
    rw [Fin.lt_def] at hxy ⊢
    dsimp only [mapIdx]
    split_ifs <;> simp <;> omega
  have hno3124 : ¬ Contains σ ![3, 1, 2, 4] := by
    rw [contains_3124_iff]
    rintro ⟨i, j, p, q, hij, hjp, hpq, h1, h2, h3⟩
    by_cases hj0 : j.val = s - 1
    · -- j is the inserted 0! So i ∈ L, p, q ∈ R1 ∪ R2 with σ p < σ i < σ q.
      have hiL : i.val < s - 1 := by omega
      -- q cannot be in R2 (since R2 values ≤ n - s < n - s + 1 ≤ σ i!)
      have hqR1 : s ≤ q.val ∧ q.val < s + k := by
        refine ⟨by omega, ?_⟩
        by_contra hqR2
        rw [Fin.lt_def, hL i hiL, hR2 q (by omega)] at h3
        have hbi := hge_s ⟨i.val, by omega⟩ (by dsimp; omega)
        have hbq := hlt_s ⟨q.val - k, by omega⟩ (by dsimp; omega)
        split_ifs at h3 <;> omega
      -- Since j < p < q and q ∈ R1, p ∈ R1!
      have hpR1 : s ≤ p.val ∧ p.val < s + k := ⟨by omega, by omega⟩
      -- Then σ p < σ i < σ q with p, q ∈ R1 and i ∈ L -> impossible since R1 is contiguous!
      rw [Fin.lt_def, hR1 p hpR1.1 hpR1.2, hL i hiL] at h2
      rw [Fin.lt_def, hL i hiL, hR1 q hqR1.1 hqR1.2] at h3
      have hne : (β ⟨i.val, by omega⟩).val ≠ rStar := by
        intro h; have := β.injective (Fin.ext h); have := congr_arg Fin.val this; dsimp at this; omega
      have hαp := (α ⟨p.val - s, by omega⟩).isLt
      have hαq := (α ⟨q.val - s, by omega⟩).isLt
      split_ifs at h2 h3 <;> omega
    · -- None of i, j, p, q is s - 1! (i, p, q cannot be 0 since σ j < σ p < σ i < σ q!)
      have hi0 : i.val ≠ s - 1 := by
        intro h; rw [Fin.lt_def, h0 i h] at h2; omega
      have hp0 : p.val ≠ s - 1 := by
        intro h; rw [Fin.lt_def, h0 p h] at h1; omega
      have hq0 : q.val ≠ s - 1 := by
        intro h; rw [Fin.lt_def, h0 q h] at h3; omega
      -- Check how many of i, j, p, q lie in R1 = [s, s + k):
      -- If all 4 are in R1, α contains 3124!
      by_cases hall : s ≤ i.val ∧ q.val < s + k
      · rw [Fin.lt_def, hR1 j (by omega) (by omega), hR1 p (by omega) (by omega)] at h1
        rw [Fin.lt_def, hR1 p (by omega) (by omega), hR1 i (by omega) (by omega)] at h2
        rw [Fin.lt_def, hR1 i (by omega) (by omega), hR1 q (by omega) (by omega)] at h3
        exact hα.1 ((contains_3124_iff α).mpr
          ⟨⟨i.val - s, by omega⟩, ⟨j.val - s, by omega⟩, ⟨p.val - s, by omega⟩, ⟨q.val - s, by omega⟩,
            by rw [Fin.lt_def]; simp; omega, by rw [Fin.lt_def]; simp; omega, by rw [Fin.lt_def]; simp; omega,
            by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega⟩)
      · -- Check if at most 1 of {i, j, p, q} is in R1: if so, mapIdx gives 3124 in β!
        by_cases h2in : (s ≤ i.val ∧ i.val < s + k ∧ s ≤ j.val ∧ j.val < s + k) ∨
            (s ≤ j.val ∧ j.val < s + k ∧ s ≤ p.val ∧ p.val < s + k) ∨
            (s ≤ p.val ∧ p.val < s + k ∧ s ≤ q.val ∧ q.val < s + k)
        · -- Since R1 is a contiguous interval of values, and σ j < σ p < σ i < σ q:
          rcases h2in with ⟨hi1, hi2, hj1, hj2⟩ | ⟨hj1, hj2, hp1, hp2⟩ | ⟨hp1, hp2, hq1, hq2⟩
          · -- i, j ∈ R1: since not all 4 in R1, q ≥ s + k (R2), contradicting σ i < σ q (R1 > R2)!
            have hqR2 : s + k ≤ q.val := by omega
            rw [Fin.lt_def, hR1 i hi1 hi2, hR2 q hqR2] at h3
            have := hlt_s ⟨q.val - k, by omega⟩ (by dsimp; omega); omega
          · -- j, p ∈ R1: q cannot be in R2 (since σ p < σ q and R1 > R2!), so q ∈ R1!
            have hqR1 : q.val < s + k := by
              by_contra hqR2
              have hpq_lt : σ p < σ q := lt_trans h2 h3
              rw [Fin.lt_def, hR1 p hp1 hp2, hR2 q (by omega)] at hpq_lt
              have := hlt_s ⟨q.val - k, by omega⟩ (by dsimp; omega); omega
            -- Since not all 4 in R1, i < s - 1 (L), contradicting σ p < σ i < σ q with p, q ∈ R1!
            have hiL : i.val < s - 1 := by omega
            rw [Fin.lt_def, hR1 p hp1 hp2, hL i hiL] at h2
            rw [Fin.lt_def, hL i hiL, hR1 q (by omega) hqR1] at h3
            have hne : (β ⟨i.val, by omega⟩).val ≠ rStar := by
              intro h; have := β.injective (Fin.ext h); have := congr_arg Fin.val this; dsimp at this; omega
            have hαp := (α ⟨p.val - s, by omega⟩).isLt
            have hαq := (α ⟨q.val - s, by omega⟩).isLt
            split_ifs at h2 h3 <;> omega
          · -- p, q ∈ R1: since not all 4 in R1, i < s - 1 (L), contradicting σ p < σ i < σ q with p, q ∈ R1!
            have hiL : i.val < s - 1 := by omega
            rw [Fin.lt_def, hR1 p hp1 hp2, hL i hiL] at h2
            rw [Fin.lt_def, hL i hiL, hR1 q hq1 hq2] at h3
            have hne : (β ⟨i.val, by omega⟩).val ≠ rStar := by
              intro h; have := β.injective (Fin.ext h); have := congr_arg Fin.val this; dsimp at this; omega
            have hαp := (α ⟨p.val - s, by omega⟩).isLt
            have hαq := (α ⟨q.val - s, by omega⟩).isLt
            split_ifs at h2 h3 <;> omega
        · -- At most 1 of {i, j, p, q} is in R1 -> mapIdx gives 3124 in β!
          have hnot_ij : ¬ (s ≤ i.val ∧ i.val < s + k ∧ s ≤ j.val ∧ j.val < s + k) := fun h => h2in (Or.inl h)
          have hnot_jp : ¬ (s ≤ j.val ∧ j.val < s + k ∧ s ≤ p.val ∧ p.val < s + k) := fun h => h2in (Or.inr (Or.inl h))
          have hnot_pq : ¬ (s ≤ p.val ∧ p.val < s + k ∧ s ≤ q.val ∧ q.val < s + k) := fun h => h2in (Or.inr (Or.inr h))
          have hnot_ip : ¬ (s ≤ i.val ∧ i.val < s + k ∧ s ≤ p.val ∧ p.val < s + k) := by
            intro ⟨h1a, h2a, h3a, h4a⟩; exact hnot_ij ⟨h1a, h2a, by omega, by omega⟩
          have hnot_iq : ¬ (s ≤ i.val ∧ i.val < s + k ∧ s ≤ q.val ∧ q.val < s + k) := by
            intro ⟨h1a, h2a, h3a, h4a⟩; exact hnot_ij ⟨h1a, h2a, by omega, by omega⟩
          exact hβ.1 ((contains_3124_iff β).mpr
            ⟨mapIdx i, mapIdx j, mapIdx p, mapIdx q,
              hmap_lt i j hij hi0 hj0 hnot_ij,
              hmap_lt j p hjp hj0 hp0 hnot_jp,
              hmap_lt p q hpq hp0 hq0 hnot_pq,
              (inflateS2_order_beta hk hn α β hβ0 j p hj0 hp0 hnot_jp).mp h1,
              (inflateS2_order_beta hk hn α β hβ0 p i hp0 hi0 (fun ⟨a, b, c, d⟩ => hnot_ip ⟨c, d, a, b⟩)).mp h2,
              (inflateS2_order_beta hk hn α β hβ0 i q hi0 hq0 hnot_iq).mp h3⟩)
  have hno5 : ¬ (Contains σ ![4, 2, 1, 5, 3] ∨ Contains σ ![2, 4, 1, 5, 3]) := by
    rw [contains_42153_or_24153_iff]
    rintro ⟨i₁, i₂, j, p, q, hi₁j, hi₂j, hjp, hpq, h1, h2, h3, h4⟩
    by_cases hj0 : j.val = s - 1
    · -- j is the inserted 0! So i₁, i₂ ∈ L, p, q ∈ R1 ∪ R2 with σ i₁ < σ q < σ i₂ < σ p.
      have hi₁L : i₁.val < s - 1 := by omega
      have hi₂L : i₂.val < s - 1 := by omega
      -- p cannot be in R2 (since R2 < L and σ i₂ < σ p!)
      have hpR1 : s ≤ p.val ∧ p.val < s + k := by
        refine ⟨by omega, ?_⟩
        by_contra hpR2
        rw [Fin.lt_def, hL i₂ hi₂L, hR2 p (by omega)] at h4
        have hbi := hge_s ⟨i₂.val, by omega⟩ (by dsimp; omega)
        have hbp := hlt_s ⟨p.val - k, by omega⟩ (by dsimp; omega)
        split_ifs at h4 <;> omega
      -- q cannot be in R2 (since R2 < L and σ i₁ < σ q!)
      have hqR1 : s ≤ q.val ∧ q.val < s + k := by
        refine ⟨by omega, ?_⟩
        by_contra hqR2
        rw [Fin.lt_def, hL i₁ hi₁L, hR2 q (by omega)] at h2
        have hbi := hge_s ⟨i₁.val, by omega⟩ (by dsimp; omega)
        have hbq := hlt_s ⟨q.val - k, by omega⟩ (by dsimp; omega)
        split_ifs at h2 <;> omega
      -- Now σ q < σ i₂ < σ p with p, q ∈ R1 and i₂ ∈ L -> impossible since R1 is contiguous!
      rw [Fin.lt_def, hR1 q hqR1.1 hqR1.2, hL i₂ hi₂L] at h3
      rw [Fin.lt_def, hL i₂ hi₂L, hR1 p hpR1.1 hpR1.2] at h4
      have hne : (β ⟨i₂.val, by omega⟩).val ≠ rStar := by
        intro h; have := β.injective (Fin.ext h); have := congr_arg Fin.val this; dsimp at this; omega
      have hαp := (α ⟨p.val - s, by omega⟩).isLt
      have hαq := (α ⟨q.val - s, by omega⟩).isLt
      split_ifs at h3 h4 <;> omega
    · have hi₁0 : i₁.val ≠ s - 1 := by intro h; rw [Fin.lt_def, h0 i₁ h] at h1; omega
      have hi₂0 : i₂.val ≠ s - 1 := by intro h; rw [Fin.lt_def, h0 i₂ h] at h3; omega
      have hp0 : p.val ≠ s - 1 := by intro h; rw [Fin.lt_def, h0 p h] at h4; omega
      have hq0 : q.val ≠ s - 1 := by intro h; rw [Fin.lt_def, h0 q h] at h2; omega
      -- Check if all 5 are in R1:
      by_cases hall : s ≤ i₁.val ∧ s ≤ i₂.val ∧ q.val < s + k
      · rw [Fin.lt_def, hR1 j (by omega) (by omega), hR1 i₁ (by omega) (by omega)] at h1
        rw [Fin.lt_def, hR1 i₁ (by omega) (by omega), hR1 q (by omega) (by omega)] at h2
        rw [Fin.lt_def, hR1 q (by omega) (by omega), hR1 i₂ (by omega) (by omega)] at h3
        rw [Fin.lt_def, hR1 i₂ (by omega) (by omega), hR1 p (by omega) (by omega)] at h4
        have h5α : Contains α ![4, 2, 1, 5, 3] ∨ Contains α ![2, 4, 1, 5, 3] :=
          (contains_42153_or_24153_iff α).mpr
            ⟨⟨i₁.val - s, by omega⟩, ⟨i₂.val - s, by omega⟩, ⟨j.val - s, by omega⟩,
              ⟨p.val - s, by omega⟩, ⟨q.val - s, by omega⟩,
              by rw [Fin.lt_def]; simp; omega, by rw [Fin.lt_def]; simp; omega,
              by rw [Fin.lt_def]; simp; omega, by rw [Fin.lt_def]; simp; omega,
              by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega,
              by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega⟩
        rcases h5α with ha | hb
        · exact hα.2.1 ha
        · exact hα.2.2 hb
      · -- Check if ≥ 2 of {i₁, i₂, j, p, q} are in R1:
        -- Note: if any element x ∈ {i₁, i₂, j, p} is in R1, then p ∈ R1 (else p ∈ R2, so R1 > R2 contradicts σ x < σ p!)
        -- Wait: what if i₁, i₂, j are in R1 and p, q are in R2? Impossible since σ j < σ i₁ < σ q < σ i₂ < σ p!
        -- In fact, if ANY element of {i₁, i₂, j, p, q} is in R1, can q be in R2?
        -- If p ∈ R1 and q ∈ R2, then ONLY p can be in R1 (wait: if j ∈ R1 and p ∈ R1, then p ∈ R1 and q ∈ R2 ->
        -- then σ j < σ q contradicts R1 > R2!).
        -- So if ≥ 2 elements are in R1:
        -- Case A: q ∈ R1 (so p ∈ R1 too? No, what if j, p ∈ R1? Then q ∈ R1 since σ j < σ q! So p, q ∈ R1!).
        -- Wait: let us just check whether any two distinct elements among {i₁, i₂, j, p, q} are in R1!
        by_cases h2in :
            (s ≤ i₁.val ∧ i₁.val < s + k ∧ s ≤ j.val ∧ j.val < s + k) ∨
            (s ≤ i₂.val ∧ i₂.val < s + k ∧ s ≤ j.val ∧ j.val < s + k) ∨
            (s ≤ j.val ∧ j.val < s + k ∧ s ≤ p.val ∧ p.val < s + k) ∨
            (s ≤ p.val ∧ p.val < s + k ∧ s ≤ q.val ∧ q.val < s + k) ∨
            (s ≤ i₁.val ∧ i₁.val < s + k ∧ s ≤ i₂.val ∧ i₂.val < s + k)
        · -- Every subcase leads to either R1 > R2 contradiction or R1 contiguity contradiction!
          have hnoR2_of_R1 : ∀ x y : Fin (k + n),
              s ≤ x.val → x.val < s + k → s + k ≤ y.val → σ x < σ y → False := by
            intro x y hx1 hx2 hy hlt
            rw [Fin.lt_def, hR1 x hx1 hx2, hR2 y hy] at hlt
            have := hlt_s ⟨y.val - k, by omega⟩ (by dsimp; omega); omega
          have hnoL_between_R1 : ∀ x y z : Fin (k + n),
              s ≤ x.val → x.val < s + k → s ≤ z.val → z.val < s + k →
              y.val < s - 1 → σ x < σ y → σ y < σ z → False := by
            intro x y z hx1 hx2 hz1 hz2 hyL hxy hyz
            rw [Fin.lt_def, hR1 x hx1 hx2, hL y hyL] at hxy
            rw [Fin.lt_def, hL y hyL, hR1 z hz1 hz2] at hyz
            have hne : (β ⟨y.val, by omega⟩).val ≠ rStar := by
              intro h; have := β.injective (Fin.ext h); have := congr_arg Fin.val this; dsimp at this; omega
            have hαx := (α ⟨x.val - s, by omega⟩).isLt
            have hαz := (α ⟨z.val - s, by omega⟩).isLt
            split_ifs at hxy hyz <;> omega
          -- If p ∈ R1 and q ∈ R1:
          have hpq_case : s ≤ p.val → p.val < s + k → s ≤ q.val → q.val < s + k → False := by
            intro hp1 hp2 hq1 hq2
            by_cases hi₂L : i₂.val < s - 1
            · exact hnoL_between_R1 q i₂ p hq1 hq2 hp1 hp2 hi₂L h3 h4
            · have hi₂R1 : s ≤ i₂.val ∧ i₂.val < s + k := ⟨by omega, by omega⟩
              -- Now i₂, p, q ∈ R1. Since not all 5 in R1, i₁ < s - 1!
              have hi₁L : i₁.val < s - 1 := by omega
              by_cases hjL : j.val < s - 1
              · omega
              · have hjR1 : s ≤ j.val ∧ j.val < s + k := ⟨by omega, by omega⟩
                exact hnoL_between_R1 j i₁ q hjR1.1 hjR1.2 hq1 hq2 hi₁L h1 h2
          rcases h2in with ⟨h1a, h1b, h2a, h2b⟩ | ⟨h1a, h1b, h2a, h2b⟩ |
              ⟨h1a, h1b, h2a, h2b⟩ | ⟨h1a, h1b, h2a, h2b⟩ | ⟨h1a, h1b, h2a, h2b⟩
          · -- i₁, j ∈ R1 -> p, q must be < s + k (since σ i₁ < σ q and σ i₁ < σ p)
            have hp_lt : p.val < s + k := by
              by_contra h; exact hnoR2_of_R1 i₁ p h1a h1b (by omega) (lt_trans h2 (lt_trans h3 h4))
            have hq_lt : q.val < s + k := by
              by_contra h; exact hnoR2_of_R1 i₁ q h1a h1b (by omega) h2
            exact hpq_case (by omega) hp_lt (by omega) hq_lt
          · -- i₂, j ∈ R1 -> p < s + k (since σ i₂ < σ p), q < s + k (since σ j < σ q)
            have hp_lt : p.val < s + k := by
              by_contra h; exact hnoR2_of_R1 i₂ p h1a h1b (by omega) h4
            have hq_lt : q.val < s + k := by
              by_contra h; exact hnoR2_of_R1 j q h2a h2b (by omega) (lt_trans h1 h2)
            exact hpq_case (by omega) hp_lt (by omega) hq_lt
          · -- j, p ∈ R1 -> q < s + k (since σ j < σ q)
            have hq_lt : q.val < s + k := by
              by_contra h; exact hnoR2_of_R1 j q h1a h1b (by omega) (lt_trans h1 h2)
            exact hpq_case h2a h2b (by omega) hq_lt
          · exact hpq_case h1a h1b h2a h2b
          · -- i₁, i₂ ∈ R1 -> p, q < s + k (since σ i₁ < σ q and σ i₂ < σ p)
            have hp_lt : p.val < s + k := by
              by_contra h; exact hnoR2_of_R1 i₂ p h2a h2b (by omega) h4
            have hq_lt : q.val < s + k := by
              by_contra h; exact hnoR2_of_R1 i₁ q h1a h1b (by omega) h2
            exact hpq_case (by omega) hp_lt (by omega) hq_lt
        · -- At most 1 of {i₁, i₂, j, p, q} is in R1 -> mapIdx gives 42153 or 24153 in β!
          have hnot_i₁j : ¬ (s ≤ i₁.val ∧ i₁.val < s + k ∧ s ≤ j.val ∧ j.val < s + k) := fun h => h2in (Or.inl h)
          have hnot_i₂j : ¬ (s ≤ i₂.val ∧ i₂.val < s + k ∧ s ≤ j.val ∧ j.val < s + k) := fun h => h2in (Or.inr (Or.inl h))
          have hnot_jp : ¬ (s ≤ j.val ∧ j.val < s + k ∧ s ≤ p.val ∧ p.val < s + k) := fun h => h2in (Or.inr (Or.inr (Or.inl h)))
          have hnot_pq : ¬ (s ≤ p.val ∧ p.val < s + k ∧ s ≤ q.val ∧ q.val < s + k) := fun h => h2in (Or.inr (Or.inr (Or.inr (Or.inl h))))
          have hnot_i₁i₂ : ¬ (s ≤ i₁.val ∧ i₁.val < s + k ∧ s ≤ i₂.val ∧ i₂.val < s + k) := fun h => h2in (Or.inr (Or.inr (Or.inr (Or.inr h))))
          have hnot_i₁q : ¬ (s ≤ i₁.val ∧ i₁.val < s + k ∧ s ≤ q.val ∧ q.val < s + k) := by
            intro ⟨a, b, c, d⟩; exact hnot_i₁j ⟨a, b, by omega, by omega⟩
          have hnot_i₂q : ¬ (s ≤ i₂.val ∧ i₂.val < s + k ∧ s ≤ q.val ∧ q.val < s + k) := by
            intro ⟨a, b, c, d⟩; exact hnot_i₂j ⟨a, b, by omega, by omega⟩
          have hnot_i₂p : ¬ (s ≤ i₂.val ∧ i₂.val < s + k ∧ s ≤ p.val ∧ p.val < s + k) := by
            intro ⟨a, b, c, d⟩; exact hnot_i₂j ⟨a, b, by omega, by omega⟩
          have h5β : Contains β ![4, 2, 1, 5, 3] ∨ Contains β ![2, 4, 1, 5, 3] :=
            (contains_42153_or_24153_iff β).mpr
              ⟨mapIdx i₁, mapIdx i₂, mapIdx j, mapIdx p, mapIdx q,
                hmap_lt i₁ j hi₁j hi₁0 hj0 hnot_i₁j,
                hmap_lt i₂ j hi₂j hi₂0 hj0 hnot_i₂j,
                hmap_lt j p hjp hj0 hp0 hnot_jp,
                hmap_lt p q hpq hp0 hq0 hnot_pq,
                (inflateS2_order_beta hk hn α β hβ0 j i₁ hj0 hi₁0 (fun ⟨a, b, c, d⟩ => hnot_i₁j ⟨c, d, a, b⟩)).mp h1,
                (inflateS2_order_beta hk hn α β hβ0 i₁ q hi₁0 hq0 hnot_i₁q).mp h2,
                (inflateS2_order_beta hk hn α β hβ0 q i₂ hq0 hi₂0 (fun ⟨a, b, c, d⟩ => hnot_i₂q ⟨c, d, a, b⟩)).mp h3,
                (inflateS2_order_beta hk hn α β hβ0 i₂ p hi₂0 hp0 hnot_i₂p).mp h4⟩
          rcases h5β with ha | hb
          · exact hβ.2.1 ha
          · exact hβ.2.2 hb
  exact ⟨⟨hno3124, fun h => hno5 (Or.inl h), fun h => hno5 (Or.inr h)⟩, hindec, hσ0⟩

/-- Surjectivity of `inflateS2` onto skew-indecomposable S2-avoiding permutations with `σ 0 ≠ 0`. -/
lemma inflateS2_surjective (m' : ℕ) (hm' : 1 ≤ m')
    (σ : Equiv.Perm (Fin (m' + 1))) (hσ : AvS2 σ) (hindec : ¬ IsSkewDec σ) (hσ0 : σ 0 ≠ 0) :
    ∃ (k : ℕ) (hk : k ∈ Finset.Ico 1 m')
      (α : Equiv.Perm (Fin k)) (_ : AvS2 α)
      (β : Equiv.Perm (Fin (m' + 1 - k))) (_ : AvS2 β)
      (hβ0 : β ⟨0, by rw [Finset.mem_Ico] at hk; omega⟩ ≠ ⟨m' + 1 - k - 1, by rw [Finset.mem_Ico] at hk; omega⟩),
      permCast (by rw [Finset.mem_Ico] at hk; omega : k + (m' + 1 - k) = m' + 1)
        (inflateS2 (Finset.mem_Ico.mp hk).1 (by have := Finset.mem_Ico.mp hk; omega) α β hβ0) = σ := by
  set p0 := (σ.symm 0).val
  have hp0_pos : 1 ≤ p0 := by
    by_contra hlt; push Not at hlt
    have hp0_eq : σ.symm 0 = 0 := Fin.ext (by change p0 = 0; omega)
    have := σ.apply_symm_apply 0
    rw [hp0_eq] at this
    exact hσ0 this
  have hp0_lt : p0 < m' := by
    have hle : p0 ≤ m' := by have := (σ.symm 0).isLt; omega
    by_contra hge; push Not at hge
    have hp0_eq : σ.symm 0 = ⟨m', by omega⟩ := Fin.ext (by dsimp; omega)
    have hlast : σ ⟨m', by omega⟩ = 0 := by rw [← hp0_eq]; exact σ.apply_symm_apply 0
    apply hindec
    refine ⟨m', hm', by omega, ?_⟩
    intro i hi
    have hne : σ i ≠ 0 := by
      intro h; have := σ.injective (h.trans hlast.symm)
      have := congr_arg Fin.val this; dsimp at this; omega
    have hne_val : (σ i).val ≠ 0 := fun h => hne (Fin.ext h)
    omega
  let Lvals : Finset ℕ := (Finset.univ.filter (fun i : Fin (m' + 1) => i.val < p0)).image (fun i => (σ i).val)
  have hL_nonempty : Lvals.Nonempty := ⟨(σ 0).val, Finset.mem_image.mpr ⟨0, by simp; omega, rfl⟩⟩
  set mL := Lvals.min' hL_nonempty
  have hmL_mem : mL ∈ Lvals := Finset.min'_mem Lvals hL_nonempty
  rcases Finset.mem_image.mp hmL_mem with ⟨iL, hiL_mem, hiL_val⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiL_mem
  have hmL_le : ∀ i : Fin (m' + 1), i.val < p0 → mL ≤ (σ i).val := by
    intro i hi
    exact Finset.min'_le Lvals (σ i).val (Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩)
  have hmL_pos : 1 ≤ mL := by
    have hne : σ iL ≠ 0 := by
      intro h; have := σ.injective (h.trans (σ.apply_symm_apply 0).symm)
      have := congr_arg Fin.val this; dsimp [p0] at hiL_mem; omega
    have hne_val : (σ iL).val ≠ 0 := fun h => hne (Fin.ext h)
    omega
  have hR_order : ∀ i j : Fin (m' + 1), p0 < i.val → i < j →
      (σ i).val < mL → (σ j).val < mL := by
    intro i j hi hij hlt_i
    by_contra hge_j; push Not at hge_j
    have hne_j : (σ j).val ≠ mL := by
      intro h; have := σ.injective (Fin.ext (h.trans hiL_val.symm))
      have := congr_arg Fin.val this; omega
    exact hσ.1 ((contains_3124_iff σ).mpr ⟨iL, σ.symm 0, i, j,
      by rw [Fin.lt_def]; exact hiL_mem,
      by rw [Fin.lt_def]; exact hi,
      hij,
      by rw [Fin.lt_def, σ.apply_symm_apply]; have hne_i : σ i ≠ 0 := by
           intro h; have := σ.injective (h.trans (σ.apply_symm_apply 0).symm)
           have := congr_arg Fin.val this; dsimp [p0] at hi; omega
         have : (σ i).val ≠ 0 := fun h => hne_i (Fin.ext h); simp only [Fin.val_zero]; omega,
      by rw [Fin.lt_def]; omega,
      by rw [Fin.lt_def]; omega⟩)
  let R1pos : Finset (Fin (m' + 1)) :=
    Finset.univ.filter (fun i : Fin (m' + 1) => p0 < i.val ∧ mL < (σ i).val)
  have hR1_nonempty : R1pos.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall_lt : ∀ i : Fin (m' + 1), p0 ≤ i.val → (σ i).val < mL := by
      intro i hi
      by_cases heq : i.val = p0
      · have hi_eq : i = σ.symm 0 := Fin.ext heq
        rw [hi_eq, σ.apply_symm_apply]; simp; omega
      · by_contra hge; push Not at hge
        have hne : (σ i).val ≠ mL := by
          intro h; have := σ.injective (Fin.ext (h.trans hiL_val.symm))
          have := congr_arg Fin.val this; omega
        have hmem : i ∈ R1pos := by simp [R1pos]; omega
        rw [hempty] at hmem; exact Finset.notMem_empty i hmem
    have hcard_lt : (Finset.univ.filter (fun i : Fin (m' + 1) => (σ i).val < mL)).card = m' + 1 - p0 := by
      have heq_set : Finset.univ.filter (fun i : Fin (m' + 1) => (σ i).val < mL) =
          Finset.univ.filter (fun i : Fin (m' + 1) => p0 ≤ i.val) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hlt; by_contra hltp; exact absurd (hmL_le i (not_le.mp hltp)) (not_le.mpr hlt)
        · exact hall_lt i
      rw [heq_set]
      have hbij : (Finset.univ.filter (fun i : Fin (m' + 1) => p0 ≤ i.val)).card =
          (Finset.range (m' + 1 - p0)).card := by
        refine Finset.card_bij (fun i _ => i.val - p0) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [Finset.mem_range]; omega
        · intro i₁ hi₁ i₂ hi₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          ext; omega
        · intro x hx; rw [Finset.mem_range] at hx
          exact ⟨⟨p0 + x, by omega⟩, by simp, by simp⟩
      rw [hbij, Finset.card_range]
    have hcard_lt2 : (Finset.univ.filter (fun i : Fin (m' + 1) => (σ i).val < mL)).card = mL := by
      have hbij : (Finset.univ.filter (fun i : Fin (m' + 1) => (σ i).val < mL)).card =
          (Finset.range mL).card := by
        refine Finset.card_bij (fun i _ => (σ i).val) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro i₁ _ i₂ _ h; exact σ.injective (Fin.ext h)
        · intro x hx; rw [Finset.mem_range] at hx
          have hx_lt : x < m' + 1 := by have := (σ iL).isLt; omega
          refine ⟨σ.symm ⟨x, hx_lt⟩, ?_, by simp⟩
          simp [hx]
      rw [hbij, Finset.card_range]
    apply hindec
    refine ⟨p0, hp0_pos, by omega, ?_⟩
    intro i hi
    have := hmL_le i hi
    omega
  set k := R1pos.card
  have hk_pos : 1 ≤ k := Finset.Nonempty.card_pos hR1_nonempty
  have hp0k_le : p0 + k ≤ m' := by
    have hsub : R1pos ⊆ Finset.univ.filter (fun i : Fin (m' + 1) => p0 < i.val) := by
      intro i hi; simp only [R1pos, Finset.mem_filter] at hi; simp [hi.2.1]
    have hle := Finset.card_le_card hsub
    have hcard : (Finset.univ.filter (fun i : Fin (m' + 1) => p0 < i.val)).card = m' - p0 := by
      have hbij : (Finset.univ.filter (fun i : Fin (m' + 1) => p0 < i.val)).card =
          (Finset.range (m' - p0)).card := by
        refine Finset.card_bij (fun i _ => i.val - (p0 + 1)) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [Finset.mem_range]; omega
        · intro i₁ hi₁ i₂ hi₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          ext; omega
        · intro x hx; rw [Finset.mem_range] at hx
          exact ⟨⟨p0 + 1 + x, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_mk]; omega, by simp⟩
      rw [hbij, Finset.card_range]
    omega
  have hk_lt : k < m' := by omega
  have hR1_pos_eq : ∀ i : Fin (m' + 1), i ∈ R1pos ↔ p0 < i.val ∧ i.val ≤ p0 + k := by
    have hdown : ∀ i j : Fin (m' + 1), p0 < i.val → i < j → j ∈ R1pos → i ∈ R1pos := by
      intro i j hi hij hj
      simp only [R1pos, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨hi, ?_⟩
      by_contra hle; push Not at hle
      have hne : (σ i).val ≠ mL := by
        intro h; have := σ.injective (Fin.ext (h.trans hiL_val.symm))
        have := congr_arg Fin.val this; omega
      have := hR_order i j hi hij (by omega)
      omega
    intro i
    constructor
    · intro hi
      have hi_gt : p0 < i.val := (Finset.mem_filter.mp hi).2.1
      refine ⟨hi_gt, ?_⟩
      by_contra hgt; push Not at hgt
      have hsub : Finset.univ.filter (fun j : Fin (m' + 1) => p0 < j.val ∧ j.val ≤ i.val) ⊆ R1pos := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        by_cases heq : j = i
        · exact heq ▸ hi
        · exact hdown j i hj.1 (by rw [Fin.lt_def]; have : j.val ≠ i.val := fun h => heq (Fin.ext h); omega) hi
      have hle := Finset.card_le_card hsub
      have hcard : (Finset.univ.filter (fun j : Fin (m' + 1) => p0 < j.val ∧ j.val ≤ i.val)).card =
          i.val - p0 := by
        have hbij : (Finset.univ.filter (fun j : Fin (m' + 1) => p0 < j.val ∧ j.val ≤ i.val)).card =
            (Finset.range (i.val - p0)).card := by
          refine Finset.card_bij (fun j _ => j.val - (p0 + 1)) ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [Finset.mem_range]; omega
          · intro j₁ hj₁ j₂ hj₂ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
            ext; omega
          · intro x hx; rw [Finset.mem_range] at hx
            exact ⟨⟨p0 + 1 + x, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_mk]; omega, by simp⟩
        rw [hbij, Finset.card_range]
      omega
    · rintro ⟨hi1, hi2⟩
      by_contra hnot
      have hsub : R1pos ⊆ Finset.univ.filter (fun j : Fin (m' + 1) => p0 < j.val ∧ j.val < i.val) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hj1 : p0 < j.val := (Finset.mem_filter.mp hj).2.1
        refine ⟨hj1, ?_⟩
        by_contra hge; push Not at hge
        by_cases heq : i = j
        · exact hnot (heq ▸ hj)
        · exact hnot (hdown i j hi1 (by rw [Fin.lt_def]; have : i.val ≠ j.val := fun h => heq (Fin.ext h); omega) hj)
      have hle := Finset.card_le_card hsub
      have hcard : (Finset.univ.filter (fun j : Fin (m' + 1) => p0 < j.val ∧ j.val < i.val)).card =
          i.val - p0 - 1 := by
        have hbij : (Finset.univ.filter (fun j : Fin (m' + 1) => p0 < j.val ∧ j.val < i.val)).card =
            (Finset.range (i.val - p0 - 1)).card := by
          refine Finset.card_bij (fun j _ => j.val - (p0 + 1)) ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [Finset.mem_range]; omega
          · intro j₁ hj₁ j₂ hj₂ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
            ext; omega
          · intro x hx; rw [Finset.mem_range] at hx
            exact ⟨⟨p0 + 1 + x, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_mk]; omega, by simp⟩
        rw [hbij, Finset.card_range]
      omega
  let R1vals : Finset ℕ := R1pos.image (fun i => (σ i).val)
  have hR1v_ne : R1vals.Nonempty := hR1_nonempty.image _
  set a := R1vals.min' hR1v_ne
  have ha_mem : a ∈ R1vals := Finset.min'_mem R1vals hR1v_ne
  rcases Finset.mem_image.mp ha_mem with ⟨ia, hia_mem, hia_val⟩
  have ha_gt_mL : mL < a := by
    rw [← hia_val]; exact (Finset.mem_filter.mp hia_mem).2.2
  have hR1_contig : ∀ x : Fin (m' + 1), x.val < p0 →
      ¬ (∃ b₁ b₂ : Fin (m' + 1), b₁ ∈ R1pos ∧ b₂ ∈ R1pos ∧ (σ b₁).val < (σ x).val ∧ (σ x).val < (σ b₂).val) := by
    intro x hx ⟨b₁, b₂, hb₁, hb₂, h1, h2⟩
    have hb₁_gt : p0 < b₁.val := (Finset.mem_filter.mp hb₁).2.1
    have hb₂_gt : p0 < b₂.val := (Finset.mem_filter.mp hb₂).2.1
    have hne : b₁ ≠ b₂ := by intro h; subst h; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hσ.1 ((contains_3124_iff σ).mpr ⟨x, σ.symm 0, b₁, b₂,
        by rw [Fin.lt_def]; exact hx,
        by rw [Fin.lt_def]; exact hb₁_gt, hlt,
        by rw [Fin.lt_def, σ.apply_symm_apply]; have := (Finset.mem_filter.mp hb₁).2.2; simp only [Fin.val_zero]; omega,
        by rw [Fin.lt_def]; exact h1,
        by rw [Fin.lt_def]; exact h2⟩)
    · have hmL_lt_b₁ : mL < (σ b₁).val := (Finset.mem_filter.mp hb₁).2.2
      have h5 : Contains σ ![4, 2, 1, 5, 3] ∨ Contains σ ![2, 4, 1, 5, 3] :=
        (contains_42153_or_24153_iff σ).mpr ⟨iL, x, σ.symm 0, b₂, b₁,
          by rw [Fin.lt_def]; exact hiL_mem,
          by rw [Fin.lt_def]; exact hx,
          by rw [Fin.lt_def]; exact hb₂_gt, hgt,
          by rw [Fin.lt_def, σ.apply_symm_apply]; simp only [Fin.val_zero]; omega,
          by rw [Fin.lt_def]; omega,
          by rw [Fin.lt_def]; exact h1,
          by rw [Fin.lt_def]; exact h2⟩
      rcases h5 with h42 | h24
      · exact hσ.2.1 h42
      · exact hσ.2.2 h24
  have hR1_val_iff : ∀ i : Fin (m' + 1), i ∈ R1pos ↔ a ≤ (σ i).val ∧ (σ i).val < a + k := by
    set b := R1vals.max' hR1v_ne
    have hb_mem : b ∈ R1vals := Finset.max'_mem R1vals hR1v_ne
    rcases Finset.mem_image.mp hb_mem with ⟨ib, hib_mem, hib_val⟩
    have hbetween : ∀ j : Fin (m' + 1), a ≤ (σ j).val → (σ j).val ≤ b → j ∈ R1pos := by
      intro j hja hjb
      by_cases hjL : j.val < p0
      · exfalso
        have hne_a : (σ j).val ≠ a := by
          intro h; have := σ.injective (Fin.ext (h.trans hia_val.symm))
          have := congr_arg Fin.val this; have := (Finset.mem_filter.mp hia_mem).2.1; omega
        have hne_b : (σ j).val ≠ b := by
          intro h; have := σ.injective (Fin.ext (h.trans hib_val.symm))
          have := congr_arg Fin.val this; have := (Finset.mem_filter.mp hib_mem).2.1; omega
        exact hR1_contig j hjL ⟨ia, ib, hia_mem, hib_mem, by omega, by omega⟩
      · by_cases hj0 : j.val = p0
        · exfalso; have hj_eq : j = σ.symm 0 := Fin.ext hj0
          rw [hj_eq, σ.apply_symm_apply] at hja; simp at hja; omega
        · simp only [R1pos, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hb_eq : b = a + k - 1 := by
      have hset : R1vals = Finset.Icc a b := by
        ext v
        simp only [Finset.mem_Icc]
        constructor
        · intro hv; exact ⟨Finset.min'_le R1vals v hv, Finset.le_max' R1vals v hv⟩
        · rintro ⟨hva, hvb⟩
          have hv_lt : v < m' + 1 := by have := (σ ib).isLt; omega
          refine Finset.mem_image.mpr ⟨σ.symm ⟨v, hv_lt⟩, ?_, by simp⟩
          apply hbetween <;> simp [hva, hvb]
      have hcard : R1vals.card = k := Finset.card_image_of_injective _ (fun _ _ h => σ.injective (Fin.ext h))
      rw [hset, Nat.card_Icc] at hcard
      have hab : a ≤ b := Finset.min'_le R1vals b hb_mem
      omega
    intro i
    constructor
    · intro hi
      have hmem : (σ i).val ∈ R1vals := Finset.mem_image.mpr ⟨i, hi, rfl⟩
      have h1 := Finset.min'_le R1vals _ hmem
      have h2 := Finset.le_max' R1vals _ hmem
      omega
    · rintro ⟨h1, h2⟩; exact hbetween i h1 (by omega)
  have hR2_lt : ∀ j : Fin (m' + 1), p0 + k < j.val → (σ j).val < mL := by
    intro j hj
    by_contra hge; push Not at hge
    have hne : (σ j).val ≠ mL := by
      intro h; have := σ.injective (Fin.ext (h.trans hiL_val.symm))
      have := congr_arg Fin.val this; omega
    have hmem : j ∈ R1pos := by simp [R1pos]; omega
    have := (hR1_pos_eq j).mp hmem
    omega
  have hmL_eq : mL = m' + 1 - k - p0 := by
    have heq_set : Finset.univ.filter (fun j : Fin (m' + 1) => (σ j).val < mL) =
        insert (σ.symm 0) (Finset.univ.filter (fun j : Fin (m' + 1) => p0 + k < j.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hlt
        by_cases hjL : j.val < p0
        · exfalso; exact absurd (hmL_le j hjL) (not_le.mpr hlt)
        · by_cases hj0 : j.val = p0
          · left; exact Fin.ext hj0
          · right
            by_contra hle; push Not at hle
            have hmem : j ∈ R1pos := (hR1_pos_eq j).mpr ⟨by omega, by omega⟩
            have := (Finset.mem_filter.mp hmem).2.2; omega
      · rintro (rfl | hgt)
        · rw [σ.apply_symm_apply]; simp; omega
        · exact hR2_lt j hgt
    have hcard1 : (Finset.univ.filter (fun j : Fin (m' + 1) => (σ j).val < mL)).card = mL := by
      have hbij : (Finset.univ.filter (fun j : Fin (m' + 1) => (σ j).val < mL)).card =
          (Finset.range mL).card := by
        refine Finset.card_bij (fun j _ => (σ j).val) ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj
        · intro j₁ _ j₂ _ h; exact σ.injective (Fin.ext h)
        · intro x hx; rw [Finset.mem_range] at hx
          have hx_lt : x < m' + 1 := by have := (σ iL).isLt; omega
          exact ⟨σ.symm ⟨x, hx_lt⟩, by simp [hx], by simp⟩
      rw [hbij, Finset.card_range]
    have hnot_mem : σ.symm 0 ∉ Finset.univ.filter (fun j : Fin (m' + 1) => p0 + k < j.val) := by
      simp [p0]
    have hcard2 : (Finset.univ.filter (fun j : Fin (m' + 1) => p0 + k < j.val)).card = m' - (p0 + k) := by
      have hbij : (Finset.univ.filter (fun j : Fin (m' + 1) => p0 + k < j.val)).card =
          (Finset.range (m' - (p0 + k))).card := by
        refine Finset.card_bij (fun j _ => j.val - (p0 + k + 1)) ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          ext; omega
        · intro x hx; rw [Finset.mem_range] at hx
          exact ⟨⟨p0 + k + 1 + x, by omega⟩, by simp; omega, by simp⟩
      rw [hbij, Finset.card_range]
    rw [heq_set, Finset.card_insert_of_notMem hnot_mem, hcard2] at hcard1
    omega
  have ha_le : a + k ≤ m' + 1 := by
    have hmem : a + k - 1 ∈ R1vals := by
      by_contra hnot
      have hcard : R1vals.card = k := Finset.card_image_of_injective _ (fun _ _ h => σ.injective (Fin.ext h))
      have hsub : R1vals ⊆ Finset.Ico a (a + k - 1) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        have hvi := (hR1_val_iff i).mp hi
        have hne : (σ i).val ≠ a + k - 1 := fun h => hnot (h ▸ hv)
        simp only [Finset.mem_Ico]; omega
      have hle := Finset.card_le_card hsub
      simp only [Nat.card_Ico] at hle; omega
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    have := (σ i).isLt; omega
  obtain ⟨α, hα_val⟩ : ∃ α : Equiv.Perm (Fin k),
      ∀ i : Fin k, (α i).val = (σ ⟨p0 + 1 + i.val, by omega⟩).val - a := by
    refine ⟨Equiv.ofBijective (fun i : Fin k => ⟨(σ ⟨p0 + 1 + i.val, by omega⟩).val - a, by
        have hmem : (⟨p0 + 1 + i.val, by omega⟩ : Fin (m' + 1)) ∈ R1pos :=
          (hR1_pos_eq _).mpr ⟨by simp; omega, by simp; omega⟩
        have hv := (hR1_val_iff _).mp hmem; omega⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
        intro i₁ i₂ heq
        have h1 := (hR1_val_iff ⟨p0 + 1 + i₁.val, by omega⟩).mp
          ((hR1_pos_eq _).mpr ⟨by simp; omega, by simp; omega⟩)
        have h2 := (hR1_val_iff ⟨p0 + 1 + i₂.val, by omega⟩).mp
          ((hR1_pos_eq _).mpr ⟨by simp; omega, by simp; omega⟩)
        have hval : (σ ⟨p0 + 1 + i₁.val, by omega⟩).val = (σ ⟨p0 + 1 + i₂.val, by omega⟩).val := by
          have := congr_arg Fin.val heq; dsimp at this; omega
        have := σ.injective (Fin.ext hval)
        exact Fin.ext (by have := congr_arg Fin.val this; dsimp at this; omega), rfl⟩), ?_⟩
    intro i; simp [Equiv.ofBijective_apply]
  obtain ⟨β, hβ_L, hβ_p0, hβ_R2⟩ : ∃ β : Equiv.Perm (Fin (m' + 1 - k)),
      (∀ i : Fin (m' + 1 - k), i.val < p0 →
        (β i).val = if (σ ⟨i.val, by omega⟩).val < a
          then (σ ⟨i.val, by omega⟩).val - 1 else (σ ⟨i.val, by omega⟩).val - k) ∧
      (∀ i : Fin (m' + 1 - k), i.val = p0 → (β i).val = a - 1) ∧
      (∀ i : Fin (m' + 1 - k), p0 < i.val →
        (β i).val = (σ ⟨i.val + k, by omega⟩).val - 1) := by
    let fβ : Fin (m' + 1 - k) → Fin (m' + 1 - k) := fun i =>
      if hi1 : i.val < p0 then
        let y := (σ ⟨i.val, by omega⟩).val
        if hy : y < a then ⟨y - 1, by omega⟩ else ⟨y - k, by have := (σ ⟨i.val, by omega⟩).isLt; omega⟩
      else if hi2 : i.val = p0 then
        ⟨a - 1, by omega⟩
      else
        ⟨(σ ⟨i.val + k, by omega⟩).val - 1, by
          have := hR2_lt ⟨i.val + k, by omega⟩ (by simp; omega); omega⟩
    have hfβ_inj : Function.Injective fβ := by
      intro i₁ i₂ heq
      have hval := congr_arg Fin.val heq
      simp only [fβ] at hval
      have hL_notR1 : ∀ x : Fin (m' + 1), x.val < p0 → (σ x).val < a ∨ a + k ≤ (σ x).val := by
        intro x hx
        by_contra h; push Not at h
        have hmem := (hR1_val_iff x).mpr h
        have := (hR1_pos_eq x).mp hmem; omega
      have hL_pos : ∀ x : Fin (m' + 1), x.val < p0 → 1 ≤ (σ x).val := by
        intro x hx; have := hmL_le x hx; omega
      have hR2_pos : ∀ x : Fin (m' + 1), p0 + k < x.val → 1 ≤ (σ x).val := by
        intro x hx
        have hne : σ x ≠ 0 := by
          intro h; have := σ.injective (h.trans (σ.apply_symm_apply 0).symm)
          have := congr_arg Fin.val this; dsimp [p0] at hx; omega
        have : (σ x).val ≠ 0 := fun h => hne (Fin.ext h); omega
      split_ifs at hval
      all_goals
        simp only [Fin.val_mk] at hval
        try (exfalso; have := hL_notR1 ⟨i₁.val, by omega⟩ (by omega); have := hL_pos ⟨i₁.val, by omega⟩ (by omega);
             have := hR2_lt ⟨i₂.val + k, by omega⟩ (by dsimp; omega); omega)
        try (exfalso; have := hL_notR1 ⟨i₂.val, by omega⟩ (by omega); have := hL_pos ⟨i₂.val, by omega⟩ (by omega);
             have := hR2_lt ⟨i₁.val + k, by omega⟩ (by dsimp; omega); omega)
        try (exfalso; have := hL_notR1 ⟨i₁.val, by omega⟩ (by omega); have := hL_pos ⟨i₁.val, by omega⟩ (by omega); omega)
        try (exfalso; have := hL_notR1 ⟨i₂.val, by omega⟩ (by omega); have := hL_pos ⟨i₂.val, by omega⟩ (by omega); omega)
        try (exfalso; have := hR2_lt ⟨i₁.val + k, by omega⟩ (by dsimp; omega); have := hR2_pos ⟨i₁.val + k, by omega⟩ (by dsimp; omega); omega)
        try (exfalso; have := hR2_lt ⟨i₂.val + k, by omega⟩ (by dsimp; omega); have := hR2_pos ⟨i₂.val + k, by omega⟩ (by dsimp; omega); omega)
        try (ext; omega)
        try (have h1 := hL_pos ⟨i₁.val, by omega⟩ (by omega); have h2 := hL_pos ⟨i₂.val, by omega⟩ (by omega);
             have := σ.injective (Fin.ext (by omega : (σ ⟨i₁.val, by omega⟩).val = (σ ⟨i₂.val, by omega⟩).val));
             exact Fin.ext (by have := congr_arg Fin.val this; dsimp at this; exact this))
        try (have h1 := hL_notR1 ⟨i₁.val, by omega⟩ (by omega); have h2 := hL_notR1 ⟨i₂.val, by omega⟩ (by omega);
             have := σ.injective (Fin.ext (by omega : (σ ⟨i₁.val, by omega⟩).val = (σ ⟨i₂.val, by omega⟩).val));
             exact Fin.ext (by have := congr_arg Fin.val this; dsimp at this; exact this))
        try (exfalso; have h1 := hL_pos ⟨i₁.val, by omega⟩ (by omega); have h2 := hR2_pos ⟨i₂.val + k, by omega⟩ (by dsimp; omega);
             have := σ.injective (Fin.ext (by omega : (σ ⟨i₁.val, by omega⟩).val = (σ ⟨i₂.val + k, by omega⟩).val));
             have := congr_arg Fin.val this; dsimp at this; omega)
        try (exfalso; have h1 := hR2_pos ⟨i₁.val + k, by omega⟩ (by dsimp; omega); have h2 := hL_pos ⟨i₂.val, by omega⟩ (by omega);
             have := σ.injective (Fin.ext (by omega : (σ ⟨i₁.val + k, by omega⟩).val = (σ ⟨i₂.val, by omega⟩).val));
             have := congr_arg Fin.val this; dsimp at this; omega)
        try (have h1 := hR2_pos ⟨i₁.val + k, by omega⟩ (by dsimp; omega); have h2 := hR2_pos ⟨i₂.val + k, by omega⟩ (by dsimp; omega);
             have := σ.injective (Fin.ext (by omega : (σ ⟨i₁.val + k, by omega⟩).val = (σ ⟨i₂.val + k, by omega⟩).val));
             have := congr_arg Fin.val this; dsimp at this; ext; omega)
    refine ⟨Equiv.ofBijective fβ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hfβ_inj, rfl⟩), ?_, ?_, ?_⟩
    · intro i hi; simp only [Equiv.ofBijective_apply, fβ, dif_pos hi]; split_ifs <;> rfl
    · intro i hi; simp only [Equiv.ofBijective_apply, fβ, dif_neg (by omega : ¬ i.val < p0), dif_pos hi]
    · intro i hi; simp only [Equiv.ofBijective_apply, fβ, dif_neg (by omega : ¬ i.val < p0),
        dif_neg (by omega : i.val ≠ p0)]
  have hfc_β : firstCompSize β = p0 + 1 := by
    have hle_fc : firstCompSize β ≤ p0 + 1 := by
      by_cases hp1 : p0 + 1 = m' + 1 - k
      · rw [hp1]; exact firstCompSize_le β
      · apply firstCompSize_min β
        refine ⟨by omega, by omega, ?_⟩
        intro i hi
        by_cases hi1 : i.val < p0
        · rw [hβ_L i hi1]
          have := hmL_le ⟨i.val, by omega⟩ hi1
          have hnotR1 : (σ ⟨i.val, by omega⟩).val < a ∨ a + k ≤ (σ ⟨i.val, by omega⟩).val := by
            by_contra hc; push Not at hc
            have := (hR1_pos_eq ⟨i.val, by omega⟩).mp ((hR1_val_iff _).mpr hc); dsimp at this; omega
          split_ifs <;> omega
        · rw [hβ_p0 i (by omega)]; omega
    apply le_antisymm hle_fc
    by_contra hlt; push Not at hlt
    have hs_pos := firstCompSize_pos (by omega : 1 ≤ m' + 1 - k) β
    rcases firstCompSize_spec β with hcut | heq'
    · apply hindec
      refine ⟨firstCompSize β, hs_pos, by omega, ?_⟩
      intro i hi
      have h1 := hcut.2.2 ⟨i.val, by omega⟩ hi
      rw [hβ_L ⟨i.val, by omega⟩ (by dsimp; omega)] at h1
      have hfin : (⟨i.val, by omega⟩ : Fin (m' + 1)) = i := Fin.ext rfl
      rw [hfin] at h1
      have hnotR1 : (σ i).val < a ∨ a + k ≤ (σ i).val := by
        by_contra hc; push Not at hc
        have := (hR1_pos_eq i).mp ((hR1_val_iff i).mpr hc); omega
      have ha_lt : a - 1 < m' + 1 - k - firstCompSize β := by
        have := isSkewCut_ge hcut ⟨p0, by omega⟩ (by dsimp; omega)
        rwa [hβ_p0 ⟨p0, by omega⟩ rfl] at this
      split_ifs at h1 <;> omega
    · omega
  have hβ0 : β ⟨0, by omega⟩ ≠ ⟨m' + 1 - k - 1, by omega⟩ := by
    intro heq
    have hcut1 : IsSkewCut β 1 := by
      refine ⟨by omega, by omega, ?_⟩
      intro i hi
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi0, heq]
    have := firstCompSize_min β hcut1
    omega
  have hα_av : AvS2 α := by
    have hemb : ∀ {r : ℕ} (π : Fin r → ℕ), Contains α π → Contains σ π := by
      intro r π ⟨f, hf, hord⟩
      refine ⟨fun x => ⟨p0 + 1 + (f x).val, by omega⟩,
        fun x y hxy => by rw [Fin.lt_def]; simp; exact hf hxy, ?_⟩
      intro x y
      have hx := (hR1_val_iff ⟨p0 + 1 + (f x).val, by omega⟩).mp
        ((hR1_pos_eq _).mpr ⟨by simp; omega, by simp; omega⟩)
      have hy := (hR1_val_iff ⟨p0 + 1 + (f y).val, by omega⟩).mp
        ((hR1_pos_eq _).mpr ⟨by simp; omega, by simp; omega⟩)
      rw [← hord x y, Fin.lt_def, Fin.lt_def, hα_val, hα_val]; dsimp only; omega
    exact ⟨fun c => hσ.1 (hemb _ c), fun c => hσ.2.1 (hemb _ c), fun c => hσ.2.2 (hemb _ c)⟩
  have hβ_av : AvS2 β := by
    have hia_pos := (hR1_pos_eq ia).mp hia_mem
    let emb : Fin (m' + 1 - k) → Fin (m' + 1) := fun i =>
      if i.val < p0 then ⟨i.val, by omega⟩
      else if i.val = p0 then ia
      else ⟨i.val + k, by omega⟩
    have hnotR1 : ∀ z : Fin (m' + 1), z.val < p0 → (σ z).val < a ∨ a + k ≤ (σ z).val := by
      intro z hz; by_contra hc; push Not at hc
      have := (hR1_pos_eq z).mp ((hR1_val_iff z).mpr hc); omega
    have hL_pos : ∀ z : Fin (m' + 1), z.val < p0 → 1 ≤ (σ z).val := by
      intro z hz; have := hmL_le z hz; omega
    have hR2_pos : ∀ z : Fin (m' + 1), p0 + k < z.val → 1 ≤ (σ z).val := by
      intro z hz
      have hne : σ z ≠ 0 := by
        intro h; have := σ.injective (h.trans (σ.apply_symm_apply 0).symm)
        have := congr_arg Fin.val this; dsimp [p0] at hz; omega
      have : (σ z).val ≠ 0 := fun h => hne (Fin.ext h); omega
    have hshift : ∀ i : Fin (m' + 1 - k),
        (σ (emb i)).val = if (β i).val < a - 1 then (β i).val + 1
          else if (β i).val = a - 1 then a else (β i).val + k := by
      intro i
      by_cases hi1 : i.val < p0
      · have hemb_i : emb i = ⟨i.val, by omega⟩ := by simp [emb, hi1]
        rw [hemb_i, hβ_L i hi1]
        have h1 := hnotR1 ⟨i.val, by omega⟩ hi1
        have h2 := hL_pos ⟨i.val, by omega⟩ hi1
        split_ifs <;> omega
      · by_cases hi2 : i.val = p0
        · have hemb_i : emb i = ia := by simp [emb, hi2]
          rw [hemb_i, hia_val, hβ_p0 i hi2]
          split_ifs <;> omega
        · have hi3 : p0 < i.val := by omega
          have hemb_i : emb i = ⟨i.val + k, by omega⟩ := by simp [emb, hi1, hi2]
          rw [hemb_i, hβ_R2 i hi3]
          have h1 := hR2_lt ⟨i.val + k, by omega⟩ (by dsimp; omega)
          have h2 := hR2_pos ⟨i.val + k, by omega⟩ (by dsimp; omega)
          split_ifs <;> omega
    have hemb : ∀ {r : ℕ} (π : Fin r → ℕ), Contains β π → Contains σ π := by
      intro r π ⟨f, hf, hord⟩
      refine ⟨fun x => emb (f x), ?_, ?_⟩
      · intro x y hxy
        have hlt : (f x).val < (f y).val := hf hxy
        rw [Fin.lt_def]; dsimp only [emb]; split_ifs <;> (try simp only [Fin.val_mk]) <;> omega
      · intro x y
        rw [← hord x y, Fin.lt_def, Fin.lt_def, hshift (f x), hshift (f y)]
        split_ifs <;> omega
    exact ⟨fun c => hσ.1 (hemb _ c), fun c => hσ.2.1 (hemb _ c), fun c => hσ.2.2 (hemb _ c)⟩
  have hrec : permCast (by omega : k + (m' + 1 - k) = m' + 1)
      (inflateS2 hk_pos (by omega) α β hβ0) = σ := by
    obtain ⟨_, hL, h0, hR1, hR2⟩ := inflateS2_spec hk_pos (by omega) α β hβ0
    have hrStar_eq : (β ⟨firstCompSize β - 1, by omega⟩).val = a - 1 := by
      rw [hβ_p0 ⟨firstCompSize β - 1, by omega⟩ (by dsimp; omega)]
    ext i
    rw [permCast_val]
    by_cases hi1 : i.val < p0
    · rw [hL ⟨i.val, by omega⟩ (by change i.val < firstCompSize β - 1; omega), hrStar_eq,
        hβ_L ⟨i.val, by omega⟩ (by dsimp; exact hi1)]
      have hfin : (⟨i.val, by omega⟩ : Fin (m' + 1)) = i := Fin.ext rfl
      rw [hfin]
      have hnotR1 : (σ i).val < a ∨ a + k ≤ (σ i).val := by
        by_contra hc; push Not at hc
        have := (hR1_pos_eq i).mp ((hR1_val_iff i).mpr hc); omega
      have hpos : 1 ≤ (σ i).val := by have := hmL_le i hi1; omega
      split_ifs <;> omega
    · by_cases hi2 : i.val = p0
      · rw [h0 ⟨i.val, by omega⟩ (by change i.val = firstCompSize β - 1; omega)]
        have hi_eq : i = σ.symm 0 := Fin.ext hi2
        rw [hi_eq, σ.apply_symm_apply]; rfl
      · by_cases hi3 : i.val ≤ p0 + k
        · rw [hR1 ⟨i.val, by omega⟩ (by change firstCompSize β ≤ i.val; omega)
            (by change i.val < firstCompSize β + k; omega), hrStar_eq, hα_val]
          have hmem : i ∈ R1pos := (hR1_pos_eq i).mpr ⟨by omega, hi3⟩
          have hv := (hR1_val_iff i).mp hmem
          have hfin : (⟨p0 + 1 + (i.val - firstCompSize β), by omega⟩ : Fin (m' + 1)) = i :=
            Fin.ext (by dsimp; omega)
          rw [hfin]; omega
        · rw [hR2 ⟨i.val, by omega⟩ (by change firstCompSize β + k ≤ i.val; omega),
            hβ_R2 ⟨i.val - k, by omega⟩ (by dsimp; omega)]
          have hpos : 1 ≤ (σ i).val := by
            have hne : σ i ≠ 0 := by
              intro h; have := σ.injective (h.trans (σ.apply_symm_apply 0).symm)
              have := congr_arg Fin.val this; dsimp [p0] at hi2; omega
            have : (σ i).val ≠ 0 := fun h => hne (Fin.ext h); omega
          have hfin : (⟨i.val - k + k, by omega⟩ : Fin (m' + 1)) = i := Fin.ext (by dsimp; omega)
          rw [hfin]; omega
  exact ⟨k, Finset.mem_Ico.mpr ⟨hk_pos, hk_lt⟩, α, hα_av, β, hβ_av, hβ0, hrec⟩

/-- Injectivity of `inflateS2` on `(k, α, β)`. -/
lemma inflateS2_injective (m' : ℕ) (hm' : 1 ≤ m')
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ Finset.Ico 1 m') (hk₂ : k₂ ∈ Finset.Ico 1 m')
    {α₁ : Equiv.Perm (Fin k₁)} {β₁ : Equiv.Perm (Fin (m' + 1 - k₁))}
    (hβ₁0 : β₁ ⟨0, by rw [Finset.mem_Ico] at hk₁; omega⟩ ≠ ⟨m' + 1 - k₁ - 1, by rw [Finset.mem_Ico] at hk₁; omega⟩)
    {α₂ : Equiv.Perm (Fin k₂)} {β₂ : Equiv.Perm (Fin (m' + 1 - k₂))}
    (hβ₂0 : β₂ ⟨0, by rw [Finset.mem_Ico] at hk₂; omega⟩ ≠ ⟨m' + 1 - k₂ - 1, by rw [Finset.mem_Ico] at hk₂; omega⟩)
    (hperm : permCast (by rw [Finset.mem_Ico] at hk₁; omega : k₁ + (m' + 1 - k₁) = m' + 1)
        (inflateS2 (Finset.mem_Ico.mp hk₁).1 (by have := Finset.mem_Ico.mp hk₁; omega) α₁ β₁ hβ₁0) =
      permCast (by rw [Finset.mem_Ico] at hk₂; omega : k₂ + (m' + 1 - k₂) = m' + 1)
        (inflateS2 (Finset.mem_Ico.mp hk₂).1 (by have := Finset.mem_Ico.mp hk₂; omega) α₂ β₂ hβ₂0)) :
    k₁ = k₂ ∧ HEq α₁ α₂ ∧ HEq β₁ β₂ := by
  have hk₁' := Finset.mem_Ico.mp hk₁
  have hk₂' := Finset.mem_Ico.mp hk₂
  obtain ⟨⟨hs1_ge2, hs1_le, hr1_gt, hr1_lt⟩, hL1, h01, hR11, hR21⟩ :=
    inflateS2_spec hk₁'.1 (by omega) α₁ β₁ hβ₁0
  obtain ⟨⟨hs2_ge2, hs2_le, hr2_gt, hr2_lt⟩, hL2, h02, hR12, hR22⟩ :=
    inflateS2_spec hk₂'.1 (by omega) α₂ β₂ hβ₂0
  set s₁ := firstCompSize β₁ with hs1_def
  set s₂ := firstCompSize β₂ with hs2_def
  simp only [← hs1_def] at hr1_gt hr1_lt hL1 hR11
  simp only [← hs2_def] at hr2_gt hr2_lt hL2 hR12
  have hs_eq : s₁ = s₂ := by
    have h0_1 : (permCast (by omega : k₁ + (m' + 1 - k₁) = m' + 1)
        (inflateS2 hk₁'.1 (by omega) α₁ β₁ hβ₁0) ⟨s₁ - 1, by omega⟩).val = 0 := by
      rw [permCast_val]; exact h01 ⟨s₁ - 1, by omega⟩ rfl
    have h0_2 : (permCast (by omega : k₂ + (m' + 1 - k₂) = m' + 1)
        (inflateS2 hk₂'.1 (by omega) α₂ β₂ hβ₂0) ⟨s₂ - 1, by omega⟩).val = 0 := by
      rw [permCast_val]; exact h02 ⟨s₂ - 1, by omega⟩ rfl
    rw [hperm] at h0_1
    have hinj := (permCast (by omega : k₂ + (m' + 1 - k₂) = m' + 1)
      (inflateS2 hk₂'.1 (by omega) α₂ β₂ hβ₂0)).injective (Fin.ext (h0_1.trans h0_2.symm))
    have := congr_arg Fin.val hinj; dsimp at this; omega
  have hminL1 : ∀ i : Fin (m' + 1), i.val < s₁ - 1 →
      (m' + 1 - k₁ - s₁) + 1 ≤ (permCast (by omega : k₁ + (m' + 1 - k₁) = m' + 1)
        (inflateS2 hk₁'.1 (by omega) α₁ β₁ hβ₁0) i).val := by
    intro i hi
    rw [permCast_val, hL1 ⟨i.val, by omega⟩ hi]
    simp only [Fin.val_mk]
    have hge : m' + 1 - k₁ - s₁ ≤ (β₁ ⟨i.val, by omega⟩).val := by
      rcases firstCompSize_spec β₁ with hcut | heq'
      · exact hcut.2.2 ⟨i.val, by omega⟩ (by dsimp; omega)
      · have : s₁ = m' + 1 - k₁ := heq'; omega
    split_ifs <;> omega
  have hminL2 : ∀ i : Fin (m' + 1), i.val < s₂ - 1 →
      (m' + 1 - k₂ - s₂) + 1 ≤ (permCast (by omega : k₂ + (m' + 1 - k₂) = m' + 1)
        (inflateS2 hk₂'.1 (by omega) α₂ β₂ hβ₂0) i).val := by
    intro i hi
    rw [permCast_val, hL2 ⟨i.val, by omega⟩ hi]
    simp only [Fin.val_mk]
    have hge : m' + 1 - k₂ - s₂ ≤ (β₂ ⟨i.val, by omega⟩).val := by
      rcases firstCompSize_spec β₂ with hcut | heq'
      · exact hcut.2.2 ⟨i.val, by omega⟩ (by dsimp; omega)
      · have : s₂ = m' + 1 - k₂ := heq'; omega
    split_ifs <;> omega
  have hach1 : ∃ i : Fin (m' + 1), i.val < s₁ - 1 ∧
      (permCast (by omega : k₁ + (m' + 1 - k₁) = m' + 1)
        (inflateS2 hk₁'.1 (by omega) α₁ β₁ hβ₁0) i).val = (m' + 1 - k₁ - s₁) + 1 := by
    set j := β₁.symm ⟨m' + 1 - k₁ - s₁, by omega⟩
    have hβj : (β₁ j).val = m' + 1 - k₁ - s₁ := congr_arg Fin.val (β₁.apply_symm_apply _)
    have hj_lt : j.val < s₁ := by
      by_contra hge
      rcases firstCompSize_spec β₁ with hcut | heq'
      · have := isSkewCut_ge hcut j (not_lt.mp hge); omega
      · have : s₁ = m' + 1 - k₁ := heq'; have := j.isLt; omega
    have hj_ne : j.val ≠ s₁ - 1 := by
      intro h; have hj_eq : j = ⟨s₁ - 1, by omega⟩ := Fin.ext h
      rw [hj_eq] at hβj; omega
    refine ⟨⟨j.val, by omega⟩, by dsimp; omega, ?_⟩
    rw [permCast_val, hL1 ⟨j.val, by omega⟩ (by dsimp; omega)]
    have hfin : (⟨j.val, by omega⟩ : Fin (m' + 1 - k₁)) = j := Fin.ext rfl
    rw [hfin, hβj, if_pos hr1_gt]
  have hach2 : ∃ i : Fin (m' + 1), i.val < s₂ - 1 ∧
      (permCast (by omega : k₂ + (m' + 1 - k₂) = m' + 1)
        (inflateS2 hk₂'.1 (by omega) α₂ β₂ hβ₂0) i).val = (m' + 1 - k₂ - s₂) + 1 := by
    set j := β₂.symm ⟨m' + 1 - k₂ - s₂, by omega⟩
    have hβj : (β₂ j).val = m' + 1 - k₂ - s₂ := congr_arg Fin.val (β₂.apply_symm_apply _)
    have hj_lt : j.val < s₂ := by
      by_contra hge
      rcases firstCompSize_spec β₂ with hcut | heq'
      · have := isSkewCut_ge hcut j (not_lt.mp hge); omega
      · have : s₂ = m' + 1 - k₂ := heq'; have := j.isLt; omega
    have hj_ne : j.val ≠ s₂ - 1 := by
      intro h; have hj_eq : j = ⟨s₂ - 1, by omega⟩ := Fin.ext h
      rw [hj_eq] at hβj; omega
    refine ⟨⟨j.val, by omega⟩, by dsimp; omega, ?_⟩
    rw [permCast_val, hL2 ⟨j.val, by omega⟩ (by dsimp; omega)]
    have hfin : (⟨j.val, by omega⟩ : Fin (m' + 1 - k₂)) = j := Fin.ext rfl
    rw [hfin, hβj, if_pos hr2_gt]
  have hk_eq : k₁ = k₂ := by
    rcases hach1 with ⟨i₁, hi₁, hv₁⟩
    rcases hach2 with ⟨i₂, hi₂, hv₂⟩
    have hle1 := hminL2 i₁ (by omega)
    have hle2 := hminL1 i₂ (by omega)
    rw [← hperm, hv₁] at hle1
    rw [hperm, hv₂] at hle2
    omega
  subst hk_eq
  have hinf_eq : inflateS2 hk₁'.1 (by omega) α₁ β₁ hβ₁0 = inflateS2 hk₁'.1 (by omega) α₂ β₂ hβ₂0 := by
    ext i
    have hi : i.val < m' + 1 := by have := i.isLt; omega
    have := congr_arg (fun τ : Equiv.Perm (Fin (m' + 1)) => (τ ⟨i.val, hi⟩).val) hperm
    simpa [permCast_val] using this
  have hr_eq : (β₁ ⟨s₁ - 1, by omega⟩).val = (β₂ ⟨s₂ - 1, by omega⟩).val := by
    set j₁ := α₁.symm ⟨0, by omega⟩
    have hα₁j : (α₁ j₁).val = 0 := congr_arg Fin.val (α₁.apply_symm_apply _)
    set j₂ := α₂.symm ⟨0, by omega⟩
    have hα₂j : (α₂ j₂).val = 0 := congr_arg Fin.val (α₂.apply_symm_apply _)
    have h1 := congr_arg (fun τ : Equiv.Perm (Fin (k₁ + (m' + 1 - k₁))) =>
      (τ ⟨s₁ + j₁.val, by have := j₁.isLt; omega⟩).val) hinf_eq
    rw [hR11 _ (by dsimp [s₁]; omega) (by dsimp [s₁]; have := j₁.isLt; omega),
        hR12 _ (by dsimp [s₂]; omega) (by dsimp [s₂]; have := j₁.isLt; omega)] at h1
    have hfin1 : (⟨s₁ + j₁.val - s₁, by have := j₁.isLt; omega⟩ : Fin k₁) = j₁ := Fin.ext (by simp)
    rw [hfin1, hα₁j] at h1
    have h2 := congr_arg (fun τ : Equiv.Perm (Fin (k₁ + (m' + 1 - k₁))) =>
      (τ ⟨s₂ + j₂.val, by have := j₂.isLt; omega⟩).val) hinf_eq
    rw [hR11 _ (by dsimp [s₁]; omega) (by dsimp [s₁]; have := j₂.isLt; omega),
        hR12 _ (by dsimp [s₂]; omega) (by dsimp [s₂]; have := j₂.isLt; omega)] at h2
    have hfin2 : (⟨s₂ + j₂.val - s₂, by have := j₂.isLt; omega⟩ : Fin k₁) = j₂ := Fin.ext (by simp)
    rw [hfin2, hα₂j] at h2
    omega
  have hα_eq : α₁ = α₂ := by
    ext i
    have h1 := congr_arg (fun τ : Equiv.Perm (Fin (k₁ + (m' + 1 - k₁))) =>
      (τ ⟨s₁ + i.val, by have := i.isLt; omega⟩).val) hinf_eq
    rw [hR11 _ (by dsimp [s₁]; omega) (by dsimp [s₁]; have := i.isLt; omega),
        hR12 _ (by dsimp [s₂]; omega) (by dsimp [s₂]; have := i.isLt; omega)] at h1
    have hf1 : (⟨s₁ + i.val - s₁, by have := i.isLt; omega⟩ : Fin k₁) = i := Fin.ext (by simp)
    have hf2 : (⟨s₁ + i.val - s₂, by have := i.isLt; omega⟩ : Fin k₁) = i := Fin.ext (by dsimp; omega)
    rw [hf1, hf2] at h1
    change (β₁ ⟨s₁ - 1, by omega⟩).val + 1 + (α₁ i).val =
      (β₂ ⟨s₂ - 1, by omega⟩).val + 1 + (α₂ i).val at h1
    omega
  have hβ_eq : β₁ = β₂ := by
    ext i
    by_cases hi1 : i.val < s₁ - 1
    · have h1 := congr_arg (fun τ : Equiv.Perm (Fin (k₁ + (m' + 1 - k₁))) =>
        (τ ⟨i.val, by have := i.isLt; omega⟩).val) hinf_eq
      rw [hL1 _ hi1, hL2 _ (by dsimp [s₂]; omega)] at h1
      simp only [Fin.eta] at h1
      have hne1 : (β₁ i).val ≠ (β₁ ⟨s₁ - 1, by omega⟩).val := by
        intro h; have := β₁.injective (Fin.ext h); have := congr_arg Fin.val this; dsimp at this; omega
      have hne2 : (β₂ i).val ≠ (β₂ ⟨s₂ - 1, by omega⟩).val := by
        intro h; have := β₂.injective (Fin.ext h); have := congr_arg Fin.val this; dsimp at this; omega
      split_ifs at h1 <;> omega
    · by_cases hi2 : i.val = s₁ - 1
      · have hf1 : i = ⟨s₁ - 1, by omega⟩ := Fin.ext hi2
        have hf2 : (⟨s₁ - 1, by omega⟩ : Fin (m' + 1 - k₁)) = ⟨s₂ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hf1, hr_eq, hf2]
      · have h1 := congr_arg (fun τ : Equiv.Perm (Fin (k₁ + (m' + 1 - k₁))) =>
          (τ ⟨i.val + k₁, by have := i.isLt; omega⟩).val) hinf_eq
        rw [hR21 _ (by dsimp [s₁]; omega), hR22 _ (by dsimp [s₂]; omega)] at h1
        have hf : (⟨i.val + k₁ - k₁, by have := i.isLt; omega⟩ : Fin (m' + 1 - k₁)) = i := Fin.ext (by simp)
        rw [hf] at h1; omega
  exact ⟨rfl, heq_of_eq hα_eq, heq_of_eq hβ_eq⟩

set_option maxHeartbeats 400000 in
/-- Key recurrence for skew-indecomposable permutations in S2:
`I2 m = f2 (m - 1) + ∑ k ∈ Ico 1 (m - 1), f2 k * (f2 (m - k) - f2 (m - k - 1))` for `m ≥ 2`. -/
lemma I2_recurrence (m : ℕ) (hm : 2 ≤ m) :
    I2 m = f2 (m - 1) + ∑ k ∈ Finset.Ico 1 (m - 1), f2 k * (f2 (m - k) - f2 (m - k - 1)) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  have hm' : 1 ≤ m' := by omega
  simp only [I2, Nat.add_sub_cancel, show m' + 1 ≠ 0 by omega, ↓reduceIte]
  have hpart : Fintype.card {σ : Equiv.Perm (Fin (m' + 1)) // AvS2 σ ∧ ¬ IsSkewDec σ} =
      Fintype.card {σ : Equiv.Perm (Fin (m' + 1)) // AvS2 σ ∧ ¬ IsSkewDec σ ∧ σ 0 = 0} +
      Fintype.card {σ : Equiv.Perm (Fin (m' + 1)) // AvS2 σ ∧ ¬ IsSkewDec σ ∧ σ 0 ≠ 0} := by
    simp only [Fintype.card_subtype]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext σ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · rw [Finset.disjoint_left]; intro σ h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact h2.2.2.2 h1.2.2.2
  rw [hpart, card_S2_start_zero m' hm']
  congr 1
  have hsum : ∑ k ∈ Finset.Ico 1 m', f2 k * (f2 (m' + 1 - k) - f2 (m' + 1 - k - 1)) =
      Fintype.card (Σ k : {k : ℕ // k ∈ Finset.Ico 1 m'},
        {α : Equiv.Perm (Fin k.1) // AvS2 α} ×
        {β : Equiv.Perm (Fin (m' + 1 - k.1)) // AvS2 β ∧
          β ⟨0, by have := Finset.mem_Ico.mp k.2; omega⟩ ≠
          ⟨m' + 1 - k.1 - 1, by have := Finset.mem_Ico.mp k.2; omega⟩}) := by
    rw [Fintype.card_sigma, ← Finset.sum_attach (Finset.Ico 1 m')]
    refine Finset.sum_congr rfl ?_
    intro ⟨k, hk⟩ _
    rw [Finset.mem_Ico] at hk
    rw [Fintype.card_prod, card_S2_not_start_max (m' + 1 - k) (by omega)]
    simp [f2, show k ≠ 0 by omega]
  rw [hsum]
  symm
  refine Fintype.card_of_bijective (f := fun x =>
    ⟨permCast (by have := Finset.mem_Ico.mp x.1.2; omega : x.1.1 + (m' + 1 - x.1.1) = m' + 1)
      (inflateS2 (Finset.mem_Ico.mp x.1.2).1 (by have := Finset.mem_Ico.mp x.1.2; omega) x.2.1.1 x.2.2.1 x.2.2.2.2), by
      have hk := Finset.mem_Ico.mp x.1.2
      have hmem := inflateS2_mem hk.1 (by omega) x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2
      rw [avS2_permCast_iff, isSkewDec_permCast_iff]
      refine ⟨hmem.1, hmem.2.1, ?_⟩
      intro h0
      apply hmem.2.2
      ext
      have := congr_arg Fin.val h0
      rw [permCast_val] at this
      simpa using this⟩) ⟨?_, ?_⟩
  · intro ⟨⟨k₁, hk₁⟩, ⟨α₁, hα₁⟩, ⟨β₁, hβ₁, hβ₁0⟩⟩ ⟨⟨k₂, hk₂⟩, ⟨α₂, hα₂⟩, ⟨β₂, hβ₂, hβ₂0⟩⟩ heq
    dsimp only at α₁ hα₁ β₁ hβ₁ hβ₁0 α₂ hα₂ β₂ hβ₂ hβ₂0 heq
    obtain ⟨hk_eq, hα_eq, hβ_eq⟩ := inflateS2_injective m' hm' hk₁ hk₂ hβ₁0 hβ₂0 (congr_arg Subtype.val heq)
    subst hk_eq
    have hα_eq' : α₁ = α₂ := eq_of_heq hα_eq
    have hβ_eq' : β₁ = β₂ := eq_of_heq hβ_eq
    subst hα_eq'; subst hβ_eq'; rfl
  · intro ⟨σ, hσ, hindec, hσ0⟩
    rcases inflateS2_surjective m' hm' σ hσ hindec hσ0 with ⟨k, hk, α, hα, β, hβ, hβ0, hrec⟩
    refine ⟨⟨⟨k, hk⟩, ⟨α, hα⟩, ⟨β, hβ, hβ0⟩⟩, Subtype.ext ?_⟩
    exact hrec

/-! ### Power series conclusion for Case 2 -/

theorem avoid_S2_eq_coeff_A {A : PowerSeries ℚ}
    (hA : 1 - X * A = (1 - X) * (1 - X ^ 2 * A ^ 2) ^ 2) (n : ℕ) :
    (avoid (n + 1) ![3, 1, 2, 4] ![4, 2, 1, 5, 3] ![2, 4, 1, 5, 3] : ℚ) =
      PowerSeries.coeff n A := by
  set Y2 : PowerSeries ℚ := PowerSeries.mk (fun m => (f2 m : ℚ))
  set I2s : PowerSeries ℚ := PowerSeries.mk (fun m => (I2 m : ℚ))
  -- 1. Y2 = I2s * (1 + Y2)
  have hY2_eq : Y2 = I2s * (1 + Y2) := by
    ext m
    cases m with
    | zero =>
      rw [PowerSeries.coeff_mk, f2_zero, coeff_mul_range]
      simp [I2s, I2_zero]
    | succ m' =>
      rw [PowerSeries.coeff_mk, mul_add, mul_one, map_add, PowerSeries.coeff_mk, coeff_mul_range]
      have hrec := f2_skew_recurrence (m' + 1) (by omega)
      rw [hrec, Nat.cast_add, Nat.cast_sum]
      congr 1
      trans ∑ k ∈ Finset.Ico 1 (m' + 1), PowerSeries.coeff k I2s * PowerSeries.coeff (m' + 1 - k) Y2
      · apply Finset.sum_congr rfl
        intro k _
        simp [I2s, Y2]
      · symm
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [I2s, Y2, PowerSeries.coeff_mk, I2_zero, f2_zero, Nat.sub_self, Nat.cast_zero,
          mul_zero, zero_mul, add_zero]
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
        · intro k₁ _ k₂ _ h; omega
        · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨k - 1, by rw [Finset.mem_range]; omega, by omega⟩
        · intro k _; simp
  -- 2. I2s = X + (1 - X) * Y2^2
  have hI2_eq : I2s = X + (1 - X) * Y2 ^ 2 := by
    ext m
    match m with
    | 0 =>
      rw [PowerSeries.coeff_mk, I2_zero, map_add, PowerSeries.coeff_X, if_neg (by decide),
        zero_add, coeff_mul_range]
      simp [Y2, pow_two, coeff_mul_range, f2_zero]
    | 1 =>
      rw [PowerSeries.coeff_mk, I2_one, map_add, PowerSeries.coeff_X, if_pos rfl, coeff_mul_range]
      simp [Y2, pow_two, coeff_mul_range, Finset.sum_range_succ, f2_zero]
    | m' + 2 =>
      rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_X, if_neg (by omega), zero_add]
      have hrw : (1 - X) * Y2 ^ 2 = Y2 ^ 2 - X * Y2 ^ 2 := by ring
      rw [hrw, map_sub, coeff_succ_X_mul, pow_two, coeff_mul_range, coeff_mul_range]
      have hrec := I2_recurrence (m' + 2) (by omega)
      -- Notice f2 (m' + 2 - k) ≥ f2 (m' + 2 - k - 1) for 1 ≤ k ≤ m' + 1:
      have hmono : ∀ j ≥ 1, f2 j ≤ f2 (j + 1) := by
        intro j hj
        rw [← card_S2_start_zero j hj]
        simp only [f2, show j + 1 ≠ 0 by omega, ↓reduceIte, Fintype.card_subtype]
        apply Finset.card_le_card
        intro σ hσ; simp only [Finset.mem_filter] at hσ ⊢; exact ⟨hσ.1, hσ.2.1⟩
      -- Expand LHS = f2 (m' + 1) + ∑ k ∈ Ico 1 (m' + 1), f2 k * (f2 (m' + 2 - k) - f2 (m' + 1 - k))
      rw [hrec]
      have hLHS : ((f2 (m' + 2 - 1) + ∑ k ∈ Finset.Ico 1 (m' + 2 - 1),
          f2 k * (f2 (m' + 2 - k) - f2 (m' + 2 - k - 1)) : ℕ) : ℚ) =
          (f2 (m' + 1) : ℚ) * (f2 1 : ℚ) +
          ∑ k ∈ Finset.Ico 1 (m' + 1), ((f2 k : ℚ) * (f2 (m' + 2 - k) : ℚ) -
            (f2 k : ℚ) * (f2 (m' + 1 - k) : ℚ)) := by
        rw [Nat.cast_add, Nat.cast_sum, f2_one, Nat.cast_one, mul_one]
        simp only [show m' + 2 - 1 = m' + 1 by omega]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hle : f2 (m' + 1 - k) ≤ f2 (m' + 2 - k) := by
          have := hmono (m' + 1 - k) (by omega)
          rwa [show m' + 1 - k + 1 = m' + 2 - k by omega] at this
        have hsub : m' + 2 - k - 1 = m' + 1 - k := by omega
        rw [hsub, Nat.cast_mul, Nat.cast_sub hle, mul_sub]
      rw [hLHS, Finset.sum_sub_distrib]
      -- Now match with RHS = ∑_{k=0}^{m'+2} f2 k * f2 (m'+2-k) - ∑_{k=0}^{m'+1} f2 k * f2 (m'+1-k)!
      have hS1 : ∑ k ∈ Finset.range (m' + 3), PowerSeries.coeff k Y2 * PowerSeries.coeff (m' + 2 - k) Y2 =
          (f2 (m' + 1) : ℚ) * (f2 1 : ℚ) +
          ∑ k ∈ Finset.Ico 1 (m' + 1), (f2 k : ℚ) * (f2 (m' + 2 - k) : ℚ) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Y2, PowerSeries.coeff_mk, f2_zero, Nat.sub_self, Nat.cast_zero,
          mul_zero, zero_mul, add_zero, show m' + 2 - (m' + 1) = 1 by omega]
        rw [add_comm]
        congr 1
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
        · intro k₁ _ k₂ _ h; omega
        · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨k - 1, by rw [Finset.mem_range]; omega, by omega⟩
        · intro k _; simp
      have hS2 : ∑ k ∈ Finset.range (m' + 2), PowerSeries.coeff k Y2 * PowerSeries.coeff (m' + 1 - k) Y2 =
          ∑ k ∈ Finset.Ico 1 (m' + 1), (f2 k : ℚ) * (f2 (m' + 1 - k) : ℚ) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Y2, PowerSeries.coeff_mk, f2_zero, Nat.sub_self, Nat.cast_zero,
          mul_zero, zero_mul, add_zero]
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
        · intro k₁ _ k₂ _ h; omega
        · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨k - 1, by rw [Finset.mem_range]; omega, by omega⟩
        · intro k _; simp
      rw [hS1, hS2]
      ring
  -- 3. Combine hY2_eq and hI2_eq to get 1 - Y2 = (1 - X) * (1 - Y2^2)^2!
  have hY2_func : 1 - Y2 = (1 - X) * (1 - Y2 ^ 2) ^ 2 := by
    have h1 : Y2 = (X + (1 - X) * Y2 ^ 2) * (1 + Y2) := by rw [← hI2_eq]; exact hY2_eq
    linear_combination -(1 - Y2) * h1
  have hXA_func : 1 - (X * A) = (1 - X) * (1 - (X * A) ^ 2) ^ 2 := by
    have hr : (X * A) ^ 2 = X ^ 2 * A ^ 2 := by ring
    rw [hr]; exact hA
  have hY2_eq_XA : Y2 = X * A :=
    eq_of_func_eq (by simp [Y2, f2_zero]) (coeff_zero_X_mul A) hY2_func hXA_func
  have hc := congr_arg (PowerSeries.coeff (n + 1)) hY2_eq_XA
  rw [coeff_succ_X_mul] at hc
  simp only [Y2, PowerSeries.coeff_mk, f2, Nat.succ_ne_zero, ↓reduceIte] at hc
  rw [← hc]
  unfold avoid
  exact congr_arg Nat.cast (Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl)))

end Case2

end OMA.A218225Proof

open OMA.A218225Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a218225.main := by
  intro A hA n
  exact ⟨avoid_S1_eq_coeff_A hA n, avoid_S2_eq_coeff_A hA n, avoid_S3_eq_coeff_A hA n⟩
