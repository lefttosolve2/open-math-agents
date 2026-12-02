import OMAStatements.S_mo_250669
import Mathlib

/-!
Proof of mo-250669. With zero phases, `2 cos t + (-1) cos t = cos t` and
`3 cos t + (-2) cos t = cos t`, two different nonzero-amplitude representations.
-/

theorem OMA.solution : type_of% @OMA.S_mo_250669.main := by
  refine ⟨2, -1, 0, 0, 3, -2, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro h
    have := congrArg Prod.fst h
    norm_num at this
  · intro t; simp only [add_zero]; ring
  · intro t; simp only [add_zero]; ring
