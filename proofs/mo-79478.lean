import OMAStatements.S_mo_79478
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_79478.main := by
  intro Ω n β H q hq X U V hX c hc
  refine ⟨?_, ?_, mul_pos (sq_pos_of_ne_zero hc) hq, ?_⟩
  · intro t ω
    rw [hX]
    ring
  · intro t ω i
    field_simp
  · grind
