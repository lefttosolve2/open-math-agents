import OMAStatements.S_mse_4861216
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4861216.main := by
  intro n a l ha hl hs
  obtain ⟨j, hj⟩ : ∃ j, 0 < l j := by
    by_contra hc
    push_neg at hc
    have : ∑ i, l i = 0 := Finset.sum_eq_zero (fun i _ => le_antisymm (hc i) (hl i))
    linarith
  calc |∑ i, l i * a i| ≤ ∑ i, |l i * a i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, l i * |a i| := Finset.sum_congr rfl (fun i _ => by rw [abs_mul, abs_of_nonneg (hl i)])
    _ < ∑ i, l i := by
      apply Finset.sum_lt_sum
      · intro i _
        nlinarith [hl i, ha i, abs_nonneg (a i)]
      · exact ⟨j, Finset.mem_univ _, by nlinarith [ha j]⟩
    _ = 1 := hs
