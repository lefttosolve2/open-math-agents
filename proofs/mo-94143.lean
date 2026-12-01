import OMAStatements.S_mo_94143

open Finset

private theorem triangularSum (k : ℕ) : (∑ l ∈ Icc 1 k, l) = k * (k + 1) / 2 := by
  calc
    _ = ∑ l ∈ range (k + 1), l := by
      rw [sum_range_eq_add_Ico (fun l : ℕ => l) (by omega : 0 < k + 1), zero_add,
        Ico_add_one_right_eq_Icc]
    _ = _ := by rw [sum_range_id, Nat.add_sub_cancel, Nat.mul_comm k]

theorem OMA.solution : type_of% @OMA.S_mo_94143.main := by
  have h (k : ℕ) :
      (∏ l ∈ Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ))) =
        (2 : ℝ)⁻¹ ^ (k * (k + 1) / 2) := by
    simp only [pow_one, sub_sub_cancel]
    rw [prod_pow_eq_pow_sum, triangularSum]
  refine ⟨h, ?_⟩
  simp only [h]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
  rcases k with _ | k
  · simp
  · exact Nat.mul_le_mul_left _ (by omega)
