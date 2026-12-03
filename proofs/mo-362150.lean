import OMAStatements.S_mo_362150

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_362150.main := by
  have h₁ : {x : ℝ | |x| ≤ 1} = Icc (-1) 1 := by ext x; change |x| ≤ 1 ↔ -1 ≤ x ∧ x ≤ 1; exact abs_le
  have h₂ : {x : ℝ | |2*x| ≤ 1} = Icc (-(1/2)) (1/2) := by
    ext x
    simp only [mem_setOf_eq, abs_le, mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [h₁, h₂, Real.volume_Icc, Real.volume_Icc]
  norm_num
