import OMAStatements.S_mo_328337
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_328337.main := by
  intro R _ σ a x y
  refine ⟨?_, ?_, ?_⟩
  · simp only [OMA.S_mo_328337.D, mul_add, map_add, add_mul]
    abel
  · simp only [OMA.S_mo_328337.D, map_mul, mul_sub, sub_mul, mul_assoc]
    abel
  · simp [OMA.S_mo_328337.D]
