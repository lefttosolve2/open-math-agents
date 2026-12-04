import OMAStatements.S_mo_328337
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

open OMA.S_mo_328337

theorem OMA.solution : type_of% @OMA.S_mo_328337.main := by
  intro R _ σ a x y
  refine ⟨?_, ?_, ?_⟩
  · simp only [D, map_add, mul_add, add_mul]; abel
  · simp only [D, map_mul, sub_mul, mul_sub, mul_assoc]; abel
  · simp only [D, map_one, mul_one, one_mul, sub_self]
