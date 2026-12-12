import OMAStatements.S_mo_425884
import Mathlib

-- Problem: mo-425884
-- Upstream: https://mathoverflow.net/questions/425884
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_425884

open OMA.S_mo_425884

theorem cocycle (d ω11 ω12 ω21 ω22 : Rat) (z m1 n1 n2 : Rat × Rat) :
    thetaExp d ω11 ω12 ω21 ω22 (latticeShift ω11 ω12 ω21 ω22 z m1 n1) n2 +
      thetaExp d ω11 ω12 ω21 ω22 z n1 -
      thetaExp d ω11 ω12 ω21 ω22 z (n1.1 + n2.1, n1.2 + n2.2) +
      2 * d * dot2 n2 m1 =
    d * (ω12 - ω21) * (n1.1 * n2.2 - n1.2 * n2.1) := by
  dsimp [thetaExp, latticeShift, bilin2, dot2]
  ring

end OMA.Aux_mo_425884

theorem OMA.solution : type_of% @OMA.S_mo_425884.main := by
  refine ⟨⟨OMA.Aux_mo_425884.cocycle, ?_⟩, ⟨?_, ?_, by decide, by decide⟩, ?_, ?_⟩
  · intro d ω11 ω12 ω21 ω22 hd
    constructor
    · intro vanishes
      have h := vanishes (0, 0) (0, 0) (1, 0) (0, 1)
      rw [OMA.Aux_mo_425884.cocycle] at h
      simp only [zero_mul, sub_zero, mul_one] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)
    · intro hs z m1 n1 n2
      rw [OMA.Aux_mo_425884.cocycle, hs, sub_self, mul_zero, zero_mul]
  · intro g
    simp [OMA.S_mo_425884.thetaDim]
  · intro d g hd hg
    unfold OMA.S_mo_425884.thetaDim
    exact hd.trans (le_self_pow (by omega) (by omega))
  · intro ell sp g h
    omega
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
