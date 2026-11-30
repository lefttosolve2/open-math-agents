import OMAStatements.S_mo_286696
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286696.main := by
  refine ⟨?_, ⟨1/2, 0, 1/2, ?_⟩, ⟨1, 0, 0, ?_⟩⟩
  · rintro x y z ⟨hx, hz, hy, hs⟩
    unfold OMA.S_mo_286696.objective
    have hz' : z = 1 - x := by linarith
    subst hz'
    constructor <;> nlinarith [sq_nonneg (x - (1 - x)), sq_nonneg y, sq_nonneg (2*x - 1)]
  · unfold OMA.S_mo_286696.feasible OMA.S_mo_286696.objective
    norm_num
  · unfold OMA.S_mo_286696.feasible OMA.S_mo_286696.objective
    norm_num
