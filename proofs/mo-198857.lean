import OMAStatements.S_mo_198857
import Mathlib

/-!
# Proof of mo-198857

We establish the closed form `expectedMissed N p = ∑ i, (1 - p i) ^ N` by linearity of
expectation and independence across the `N` draws, then bound the difference from the
uniform distribution by `2 * N * tv` using the Lipschitz bound `|x ^ N - y ^ N| ≤ N * |x - y|`
on `[0, 1]`.
-/

open OMA.S_mo_198857

private lemma abs_pow_sub_pow_le_unit {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (N : ℕ) :
    |x ^ N - y ^ N| ≤ N * |x - y| := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h1 : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by ring
    rw [h1]
    have h2 : |x * (x ^ n - y ^ n) + (x - y) * y ^ n| ≤
        |x| * |x ^ n - y ^ n| + |x - y| * |y ^ n| := by
      calc |x * (x ^ n - y ^ n) + (x - y) * y ^ n|
          ≤ |x * (x ^ n - y ^ n)| + |(x - y) * y ^ n| := abs_add_le _ _
        _ = |x| * |x ^ n - y ^ n| + |x - y| * |y ^ n| := by rw [abs_mul, abs_mul]
    have hxabs : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; exact hx1
    have hyabs : |y ^ n| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hy0 n)]
      exact pow_le_one₀ hy0 hy1
    have h3 : |x| * |x ^ n - y ^ n| ≤ 1 * (n * |x - y|) :=
      mul_le_mul hxabs ih (abs_nonneg _) zero_le_one
    have h4 : |x - y| * |y ^ n| ≤ |x - y| * 1 :=
      mul_le_mul_of_nonneg_left hyabs (abs_nonneg _)
    push_cast
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_198857.main := by
  intro b N hb p hp_nonneg hp_sum u tv
  have h1 : expectedMissed N p = ∑ i : Fin b, (1 - p i) ^ N := by
    unfold expectedMissed
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hterm : ∀ x : Fin N → Fin b,
        (∏ j : Fin N, p (x j)) * (if ∀ j : Fin N, x j ≠ i then (1 : ℝ) else 0) =
        ∏ j : Fin N, if x j ≠ i then p (x j) else 0 := by
      intro x
      by_cases hx : ∀ j : Fin N, x j ≠ i
      · simp [hx]
      · simp only [hx, ↓reduceIte, mul_zero]
        push Not at hx
        obtain ⟨j, hj⟩ := hx
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : Fin N) (k : Fin b) => if k ≠ i then p k else 0)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hsum : (∑ k : Fin b, if k ≠ i then p k else 0) + p i = ∑ k : Fin b, p k := by
      have hpi : p i = ∑ k : Fin b, if k = i then p k else 0 := by simp
      rw [hpi, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hki : k = i <;> simp [hki]
    linarith
  refine ⟨h1, ?_⟩
  rw [h1]
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hu0 : 0 ≤ 1 - u := by
    dsimp only [u]
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hule : (1 : ℝ) / b ≤ 1 := (div_le_one hb_pos).mpr hb1
    linarith
  have hu1 : 1 - u ≤ 1 := by
    dsimp only [u]
    have : (0 : ℝ) ≤ 1 / b := by positivity
    linarith
  have hsum_u : (b : ℝ) * (1 - u) ^ N = ∑ _i : Fin b, (1 - u) ^ N := by
    simp
  rw [hsum_u, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin b, ((1 - p i) ^ N - (1 - u) ^ N)|
      ≤ ∑ i : Fin b, |(1 - p i) ^ N - (1 - u) ^ N| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin b, (N : ℝ) * |p i - u| := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hpi1 : p i ≤ 1 := by
          rw [← hp_sum]
          exact Finset.single_le_sum (fun j _ => hp_nonneg j) (Finset.mem_univ i)
        have hdiff : |(1 - p i) - (1 - u)| = |p i - u| := by
          rw [show (1 - p i) - (1 - u) = -(p i - u) by ring, abs_neg]
        rw [← hdiff]
        exact abs_pow_sub_pow_le_unit (x := 1 - p i) (by linarith) (by linarith [hp_nonneg i]) hu0 hu1 N
    _ = 2 * (N : ℝ) * tv := by
        dsimp only [tv]
        rw [← Finset.mul_sum]
        ring
