import OMAStatements.S_mo_309177

namespace OMA.P_mo_309177

open OMA.S_mo_309177

theorem solution : ∀ x : ℝ,
    {z : ℝ | z ^ 2 - 1 ≤ x} =
      if x < -1 then ∅ else Set.Icc (-Real.sqrt (x + 1)) (Real.sqrt (x + 1)) := by
  intro x
  split_ifs with hx
  · ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    nlinarith [sq_nonneg z]
  · push_neg at hx
    have hnn : 0 ≤ x + 1 := by linarith
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_Icc]
    have hsq : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt hnn
    have hsqrt_nn : 0 ≤ Real.sqrt (x + 1) := Real.sqrt_nonneg _
    constructor
    · intro hz
      have h1 : z ^ 2 ≤ Real.sqrt (x + 1) ^ 2 := by linarith
      exact abs_le.mp (abs_le_of_sq_le_sq h1 hsqrt_nn)
    · rintro ⟨h1, h2⟩
      nlinarith

end OMA.P_mo_309177

theorem OMA.solution : type_of% @OMA.S_mo_309177.main := OMA.P_mo_309177.solution
