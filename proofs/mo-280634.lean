import OMAStatements.S_mo_280634

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_280634.main := by
  intro t
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_280634.f]
  · simp [OMA.S_mo_280634.f, sq, derivative_mul]
  · simp [OMA.S_mo_280634.f, sq, derivative_mul]
    ring
  · simp [OMA.S_mo_280634.f, sq, derivative_mul]
    norm_num
