import OMAStatements.S_arxiv_2105_08580

open OMA.S_arxiv_2105_08580 Matrix
open scoped Kronecker

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_08580.main := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide, by decide⟩
  intro e he
  have h :
      H 3 ![[2], [1], [1, 1]] ![0, 1, 2] =
        {-2, -1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3} := by decide
  rw [h]
  have nd (x : ℤ) (hx : x ∈ ({-2, -1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3} : Multiset ℤ)) :
      ¬ e ∣ x := by
    have hx' : x = -2 ∨ x = -1 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by simpa using hx
    rintro ⟨k, hk⟩
    have hzero : k ≠ 0 := by
      rintro rfl
      simp only [mul_zero] at hk
      rcases hx' with h | h | h | h | h <;> omega
    rcases lt_or_gt_of_ne hzero with hk₀ | hk₀
    · have hmul : e * k ≤ e * -1 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rcases hx' with h | h | h | h | h <;> nlinarith
    · have hmul : e * 1 ≤ e * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rcases hx' with h | h | h | h | h <;> nlinarith
  rw [Multiset.filter_eq_nil.mpr nd]
  rfl
