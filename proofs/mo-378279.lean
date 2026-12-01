import OMAStatements.S_mo_378279

/-!
For `q = 1` the outer sum is empty. `1 ≤ √x` because `1 * 1 ≤ x`. Every term of the double sum
is a quotient of nonnegative numbers (or zero), and the prefactor `x / q` is nonnegative.
-/

open OMA.S_mo_378279

theorem OMA.solution : type_of% @OMA.S_mo_378279.main := by
  intro x hx
  refine ⟨?_, Nat.le_sqrt.mpr (by omega), fun q => ?_⟩
  · simp [E]
  · unfold E
    refine mul_nonneg (div_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg q))
      (Finset.sum_nonneg fun a _ => ?_)
    split_ifs
    · refine Finset.sum_nonneg fun b _ => ?_
      split_ifs
      · exact div_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg _))
      · exact le_rfl
    · exact le_rfl
