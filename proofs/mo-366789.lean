import OMAStatements.S_mo_366789
import Mathlib

open Topology Filter
open OMA.S_mo_366789

theorem OMA.solution : type_of% @OMA.S_mo_366789.main := by
  intro h
  unfold LocallySolvable at h
  let J : Jet := ⟨(0, 0), ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0⟩⟩
  have hV : InV J := by
    unfold InV
    exact ⟨rfl, rfl⟩
  have hS : InS J := (Set.ext_iff.mp h J).mp hV
  unfold InS at hS
  obtain ⟨-, U, W, -, -, hev, hU, hW⟩ := hS
  have h1 : Dt U =ᶠ[𝓝 J.base] W := hev.mono fun p hp => hp.1
  have h2 : Dt (Dt U) J.base = Dt W J.base := by
    show fderiv ℝ (Dt U) J.base (1, 0) = fderiv ℝ W J.base (1, 0)
    rw [h1.fderiv_eq]
  have h3 : Dt (Dt U) J.base = 0 := congrArg Coords.tt hU
  have h4 : Dt W J.base = 1 := congrArg Coords.t hW
  rw [h3, h4] at h2
  exact zero_ne_one h2
