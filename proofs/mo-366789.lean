import OMAStatements.S_mo_366789
import Mathlib

/-!
# Proof of MathOverflow 366789: Non-local-solvability of `u_t = v, v_tt = u_x`

Any solution `(U, W)` near `(0, 0)` satisfies `Dt U =ᶠ[𝓝 (0, 0)] W`, hence differentiating
both sides in `t` at `(0, 0)` forces `Dt (Dt U) (0, 0) = Dt W (0, 0)`. Thus the 2-jet with
`u.tt = 1`, `v.t = 0`, and all other coordinates `0` belongs to `V(Δ)` but not to `S(Δ)`.
-/

namespace OMA.P_mo_366789

open OMA.S_mo_366789
open Topology Filter

theorem proof_main : ¬ LocallySolvable := by
  intro hloc
  let J : Jet := ⟨(0, 0), ⟨0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩
  have hV : InV J := by
    simp [InV, J]
  have hS : InS J := by
    have hmem : J ∈ ({K | InV K} : Set Jet) := hV
    rw [hloc] at hmem
    exact hmem
  rcases hS with ⟨_, U, W, _, _, heq, hU, hW⟩
  have hUW : Dt U =ᶠ[𝓝 (0, 0)] W := heq.mono fun p hp => hp.1
  have hfderiv : fderiv ℝ (Dt U) (0, 0) = fderiv ℝ W (0, 0) :=
    Filter.EventuallyEq.fderiv_eq hUW
  have hDt : Dt (Dt U) (0, 0) = Dt W (0, 0) := by
    simp only [Dt, hfderiv]
  have h1 : Dt (Dt U) (0, 0) = 1 := by
    have h := congrArg Coords.tt hU
    dsimp only [coordsAt, J] at h
    exact h
  have h0 : Dt W (0, 0) = 0 := by
    have h := congrArg Coords.t hW
    dsimp only [coordsAt, J] at h
    exact h
  linarith

end OMA.P_mo_366789

theorem OMA.solution : type_of% @OMA.S_mo_366789.main := @OMA.P_mo_366789.proof_main
