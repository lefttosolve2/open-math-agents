import OMAStatements.S_mo_258499
import Mathlib

/-!
Binomial moments (from the Bernstein polynomial identities) give the expectation of any
function that is affine in the two counts. On the range of summation every prediction lies
in [0, 1], where the absolute loss is affine, so both risks are explicit and the identity of
part 1 is algebra. Part 2 instantiates part 1 at z = 1/2 and picks explicit coins.
-/

open OMA.S_mo_258499 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_258499.main := by
  -- Step A: binomial moments
  have A0 : ∀ (m : ℕ) (x : ℝ), ∑ j ∈ range (m + 1), binomialMass m j x = 1 := by
    intro m x
    have h := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum ℝ m)
    rw [Polynomial.eval_finsetSum, Polynomial.eval_one] at h
    refine Eq.trans (sum_congr rfl fun j _ => ?_) h
    simp [bernsteinPolynomial, binomialMass]
  have A1 : ∀ (m : ℕ) (x : ℝ),
      ∑ j ∈ range (m + 1), (j : ℝ) * binomialMass m j x = m * x := by
    intro m x
    have h := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum_smul ℝ m)
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_natCast_mul, Polynomial.eval_X,
      nsmul_eq_mul] at h
    refine Eq.trans (sum_congr rfl fun j _ => ?_) h
    simp [bernsteinPolynomial, binomialMass]
  -- Step B: expectation of an affine function
  have B : ∀ (n k : ℕ) (p q c0 c1 c2 : ℝ),
      trainingExpectation n k p q (fun j l => c0 + c1 * j + c2 * l) =
        c0 + c1 * (k * p) + c2 * ((n - k : ℕ) * q) := by
    intro n k p q c0 c1 c2
    simp only [trainingExpectation]
    have inner : ∀ j : ℕ, ∑ l ∈ range (n - k + 1),
        binomialMass k j p * binomialMass (n - k) l q * (c0 + c1 * j + c2 * l) =
          binomialMass k j p * (c0 + c1 * j + c2 * ((n - k : ℕ) * q)) := by
      intro j
      rw [sum_congr rfl fun l _ => (by ring :
          binomialMass k j p * binomialMass (n - k) l q * (c0 + c1 * j + c2 * l) =
            binomialMass k j p * (binomialMass (n - k) l q * (c0 + c1 * j) +
              c2 * (l * binomialMass (n - k) l q))),
        ← mul_sum, sum_add_distrib, ← sum_mul, ← mul_sum, A0, A1]
      ring
    rw [sum_congr rfl fun j _ => inner j]
    rw [sum_congr rfl fun j _ => (by ring :
        binomialMass k j p * (c0 + c1 * j + c2 * ((n - k : ℕ) * q)) =
          binomialMass k j p * (c0 + c2 * ((n - k : ℕ) * q)) + c1 * (j * binomialMass k j p)),
      sum_add_distrib, ← sum_mul, ← mul_sum, A0, A1]
    ring
  -- Step C: the loss is affine on [0, 1]
  have C : ∀ a y : ℝ, 0 ≤ y → y ≤ 1 → coinLoss a y = a + (1 - 2 * a) * y := by
    intro a y h0 h1
    unfold coinLoss
    rw [abs_of_nonpos (by linarith), abs_of_nonneg h0]
    ring
  -- Step D: part 1
  have P1 : ∀ (n k : ℕ), 0 < k → k < n → ∀ (p q z : ℝ),
      p ∈ Set.Icc 0 1 → q ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 →
      pooledRisk n k p q z - selectorRisk n k p q z =
        2 * z * (1 - z) * (p - q)^2 +
          ((k : ℝ) / n - z) * (p - q) * (1 - 2 * (z * p + (1 - z) * q)) := by
    intro n k hk hkn p q z _ _ _
    have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hm : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hP : pooledRisk n k p q z = (z * p + (1 - z) * q) +
        (1 - 2 * (z * p + (1 - z) * q)) / n * (k * p) +
          (1 - 2 * (z * p + (1 - z) * q)) / n * ((n - k : ℕ) * q) := by
      unfold pooledRisk
      rw [← B n k p q]
      simp only [trainingExpectation]
      refine sum_congr rfl fun j hj => sum_congr rfl fun l hl => ?_
      rw [mem_range] at hj hl
      have h1 : ((j + l : ℕ) : ℝ) / n ≤ 1 := by
        rw [div_le_one hn]
        exact_mod_cast (by omega : j + l ≤ n)
      rw [C _ _ (by positivity) h1]
      push_cast
      ring
    have hS : selectorRisk n k p q z = (z * p + (1 - z) * q) +
        z * (1 - 2 * p) / k * (k * p) +
          (1 - z) * (1 - 2 * q) / ((n - k : ℕ) : ℝ) * ((n - k : ℕ) * q) := by
      unfold selectorRisk
      rw [← B n k p q]
      simp only [trainingExpectation]
      refine sum_congr rfl fun j hj => sum_congr rfl fun l hl => ?_
      rw [mem_range] at hj hl
      have h1 : (j : ℝ) / k ≤ 1 := by
        rw [div_le_one hk']
        exact_mod_cast (by omega : j ≤ k)
      have h2 : (l : ℝ) / ((n - k : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hm]
        exact_mod_cast (by omega : l ≤ n - k)
      rw [C _ _ (by positivity) h1, C _ _ (by positivity) h2]
      ring
    have hS2 : selectorRisk n k p q z =
        z * (p + (1 - 2 * p) * p) + (1 - z) * (q + (1 - 2 * q) * q) := by
      rw [hS]
      linear_combination (z * (1 - 2 * p) * p) * inv_mul_cancel₀ hk'.ne' +
        ((1 - z) * (1 - 2 * q) * q) * inv_mul_cancel₀ hm.ne'
    rw [hP, hS2, Nat.cast_sub hkn.le]
    linear_combination ((1 - 2 * (z * p + (1 - z) * q)) * q) * mul_inv_cancel₀ hn.ne'
  -- Step E: part 2, using only part 1
  refine ⟨P1, fun n k hk hkn => ?_⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hw0 : 0 < (k : ℝ) / n := div_pos (by exact_mod_cast hk) hn
  have hw1 : (k : ℝ) / n < 1 := by
    rw [div_lt_one hn]
    exact_mod_cast hkn
  have hz : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨⟨?_, fun hne => ?_⟩, ⟨1, ⟨zero_le_one, le_refl _⟩, 0, ⟨le_refl _, zero_le_one⟩, ?_⟩⟩
  · rintro ⟨p, hp, q, hq, hlt⟩ heq
    have h := P1 n k hk hkn p q (1 / 2) hp hq hz
    have hw : (k : ℝ) / n = 1 / 2 := by
      rw [div_eq_iff hn.ne']
      have : ((2 * k : ℕ) : ℝ) = n := by rw [heq]
      push_cast at this
      linarith
    rw [hw] at h
    nlinarith [sq_nonneg (p - q)]
  · have hw : (k : ℝ) / n ≠ 1 / 2 := by
      intro h
      apply hne
      rw [div_eq_iff hn.ne'] at h
      exact_mod_cast (by linarith : (2 * k : ℝ) = n)
    rcases lt_or_gt_of_ne hw with h | h
    · refine ⟨1 / 2 - (k : ℝ) / n, ⟨by linarith, by linarith⟩, 0,
        ⟨le_refl _, zero_le_one⟩, ?_⟩
      have e := P1 n k hk hkn (1 / 2 - (k : ℝ) / n) 0 (1 / 2) ⟨by linarith, by linarith⟩
        ⟨le_refl _, zero_le_one⟩ hz
      have : 0 < (k : ℝ) / n * (1 / 2 - (k : ℝ) / n) ^ 2 :=
        mul_pos hw0 (pow_pos (by linarith) 2)
      nlinarith [e, this]
    · refine ⟨0, ⟨le_refl _, zero_le_one⟩, (k : ℝ) / n - 1 / 2,
        ⟨by linarith, by linarith⟩, ?_⟩
      have e := P1 n k hk hkn 0 ((k : ℝ) / n - 1 / 2) (1 / 2) ⟨le_refl _, zero_le_one⟩
        ⟨by linarith, by linarith⟩ hz
      have : 0 < (1 - (k : ℝ) / n) * ((k : ℝ) / n - 1 / 2) ^ 2 :=
        mul_pos (by linarith) (pow_pos (by linarith) 2)
      nlinarith [e, this]
  · have e := P1 n k hk hkn 1 0 (1 / 2) ⟨zero_le_one, le_refl _⟩ ⟨le_refl _, zero_le_one⟩ hz
    nlinarith [e]
