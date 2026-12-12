-- Upstream: statements/mo-425884.lean (declaration OMA.S_mo_425884.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_425884
import Mathlib

open OMA.S_mo_425884

theorem OMA.solution : type_of% @OMA.S_mo_425884.main := by
  have key : ∀ d ω11 ω12 ω21 ω22 : Rat, ∀ z m1 n1 n2 : Rat × Rat,
      thetaExp d ω11 ω12 ω21 ω22 (latticeShift ω11 ω12 ω21 ω22 z m1 n1) n2 +
        thetaExp d ω11 ω12 ω21 ω22 z n1 -
        thetaExp d ω11 ω12 ω21 ω22 z (n1.1 + n2.1, n1.2 + n2.2) +
        2 * d * dot2 n2 m1 =
      d * (ω12 - ω21) * (n1.1 * n2.2 - n1.2 * n2.1) := by
    intros
    simp only [thetaExp, latticeShift, bilin2, dot2]
    ring
  refine ⟨⟨key, fun d ω11 ω12 ω21 ω22 hd => ⟨fun h => ?_, fun h z m1 n1 n2 => by rw [key, h]; ring⟩⟩,
    ⟨fun g => by simp [thetaDim], fun d g hd hg => le_trans hd (Nat.le_self_pow (by omega) d),
      by norm_num [thetaDim], by norm_num [thetaDim]⟩,
    fun ell sp g h => ⟨by omega, fun h1 => by omega, fun h1 => by omega⟩, by decide⟩
  have h0 := h 0 0 (1, 0) (0, 1)
  rw [key] at h0
  have h3 : d * (ω12 - ω21) = 0 := by
    dsimp only at h0
    linarith
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd h4 hd
  · linarith
