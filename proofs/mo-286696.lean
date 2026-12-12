import OMAStatements.S_mo_286696
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286696.main := by
  refine ⟨?_, ⟨1/2, 0, 1/2, ?_, ?_⟩, ⟨1, 0, 0, ?_, ?_⟩⟩
  · intro x y z h
    obtain ⟨hx, hz, hy, hs⟩ := h
    have hs2 : (x+z)^2 = 1 := by rw [hs]; norm_num
    unfold OMA.S_mo_286696.objective
    constructor
    · nlinarith [sq_nonneg (x-z), sq_nonneg y]
    · nlinarith [hy, hs2]
  · unfold OMA.S_mo_286696.feasible
    norm_num
  · unfold OMA.S_mo_286696.objective
    norm_num
  · unfold OMA.S_mo_286696.feasible
    norm_num
  · unfold OMA.S_mo_286696.objective
    norm_num
