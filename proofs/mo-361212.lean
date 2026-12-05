import OMAStatements.S_mo_361212
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361212.main) := by
  intro h
  have d1 : deriv (fun _ : ℝ => (0:ℝ)) = fun _ => 0 := by funext s; simp
  have d2 : deriv (fun s : ℝ => s) = fun _ => 1 := by funext s; simp
  have d7 : deriv (fun _ : ℝ => (1:ℝ)) = fun _ => 0 := by funext s; simp
  have d3 : deriv Real.cosh = Real.sinh := Real.deriv_cosh
  have d4 : deriv Real.sinh = Real.cosh := Real.deriv_sinh
  have d5 : deriv Real.sin = Real.cos := Real.deriv_sin
  have d6 : deriv Real.cos = fun x => -Real.sin x := Real.deriv_cos'
  have hnp : OMA.S_mo_361212.NonpositiveSpacelike Real.cosh := by
    intro t P hP hv
    exfalso
    have h1 := hv (1, 0) (by rw [hP]; trivial) (by simp)
    simp [OMA.S_mo_361212.normSq] at h1
    linarith
  have hgeo : OMA.S_mo_361212.SpacelikeGeodesic Real.cosh (fun _ => 0) (fun s => s) := by
    refine ⟨contDiff_const, contDiff_id, fun s => ?_⟩
    simp only [d1, d2, d7, d3, OMA.S_mo_361212.normSq]
    simp
  have hjac : OMA.S_mo_361212.Jacobi Real.cosh (fun _ => 0) (fun s => s) Real.sin
      (fun _ => 0) := by
    refine ⟨Real.contDiff_sin, contDiff_const, fun s => ?_⟩
    simp only [d1, d2, d7, d3, d4, d5, d6]
    simp
  exact h Real.cosh Real.contDiff_cosh Real.cosh_pos inferInstance hnp (fun _ => 0)
    (fun s => s) hgeo 0 Real.pi Real.pi_pos
    ⟨Real.sin, fun _ => 0, hjac, by simp, by simp, Real.pi / 2,
      ⟨by positivity, by linarith [Real.pi_pos]⟩, by simp⟩
