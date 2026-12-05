import OMAStatements.S_mo_360638

namespace OMA.P_mo_360638

open OMA.S_mo_360638

theorem solution : type_of% @OMA.S_mo_360638.main := by
  intro a x ha ha1
  have hbound : ∀ n : ℕ, |orbit a x n| ≤ a ^ n * |x| := by
    intro n
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      simp only [orbit, step]
      split_ifs
      · simp only [abs_zero]
        positivity
      · rw [abs_mul, abs_of_pos ha, pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left ih ha.le
  refine ⟨hbound, ?_⟩
  refine squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hbound n) ?_
  simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha1).mul_const |x|

end OMA.P_mo_360638

theorem OMA.solution : type_of% @OMA.S_mo_360638.main :=
  OMA.P_mo_360638.solution
