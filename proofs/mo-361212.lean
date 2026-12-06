import OMAStatements.S_mo_361212
import Mathlib

open OMA.S_mo_361212 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361212.main) := by
  intro h
  have hnp : NonpositiveSpacelike Real.cosh := by
    intro t P hP hv
    exfalso
    have h1 := hv (1, 0) (by rw [hP]; exact Submodule.mem_top) (by simp)
    simp [normSq] at h1
    linarith
  have hgeo : SpacelikeGeodesic Real.cosh (fun _ => 0) (fun s => s) := by
    refine ⟨contDiff_const, contDiff_id, fun s => ⟨?_, ?_, ?_⟩⟩
    · simp [normSq]
    · simp
    · simp
  have hjac : Jacobi Real.cosh (fun _ => 0) (fun s => s) Real.sin (fun _ => 0) := by
    refine ⟨Real.contDiff_sin, contDiff_const, fun s => ⟨?_, ?_⟩⟩
    · simp
    · simp
  refine h Real.cosh Real.contDiff_cosh (fun t => Real.cosh_pos t) inferInstance hnp
    (fun _ => 0) (fun s => s) hgeo 0 Real.pi Real.pi_pos
    ⟨Real.sin, fun _ => 0, hjac, by simp, by simp, Real.pi / 2,
      ⟨by positivity, by linarith [Real.pi_pos]⟩, by simp⟩
