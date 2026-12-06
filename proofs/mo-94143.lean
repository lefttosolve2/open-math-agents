import OMAStatements.S_mo_94143
import Mathlib

/-!
# Proof of MO 94143: The `s = 1` case of the infinite sum of products

For `s = 1`, `1 - (1 - 2⁻¹ ^ l) ^ 1 = 2⁻¹ ^ l`, so the product over `l ∈ {1, ..., k}` equals
`2⁻¹ ^ (∑ l ∈ Icc 1 k, l) = 2⁻¹ ^ (k * (k + 1) / 2)`. Summability follows by comparison with
`2⁻¹ ^ k`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_94143.main := by
  have hsum : ∀ k : ℕ, ∑ l ∈ Finset.Icc 1 k, l = k * (k + 1) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      have hdiv : 2 ∣ k * (k + 1) := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (m + m + 1), by ring⟩
        · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
      rcases hdiv with ⟨q, hq⟩
      have hq2 : (k + 1) * (k + 2) = 2 * (q + k + 1) := by
        linarith [show (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) by ring]
      rw [hq, hq2, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
      ring
  have hprod : ∀ k : ℕ,
      ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) =
        ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) := by
    intro k
    have hsimp : (∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ))) =
        ∏ l ∈ Finset.Icc 1 k, (2 : ℝ)⁻¹ ^ l := by
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [pow_one, sub_sub_cancel]
    rw [hsimp, Finset.prod_pow_eq_pow_sum, hsum k]
  refine ⟨hprod, ?_⟩
  have hgeom : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine hgeom.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
  · rw [hprod k]
    positivity
  · rw [hprod k]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    have hk : k ≤ k * (k + 1) / 2 := by
      rcases k with _ | k
      · simp
      · rw [Nat.le_div_iff_mul_le (by norm_num)]
        nlinarith
    exact hk
