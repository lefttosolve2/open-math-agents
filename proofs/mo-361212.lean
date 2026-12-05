import OMAStatements.S_mo_361212
import Mathlib
open OMA.S_mo_361212

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361212.main) := by
  intro h
  have hn : NonpositiveSpacelike Real.cosh := by
    intro t P hP hpos
    subst P
    have hc := hpos ((1, 0) : ℝ × ℝ) Submodule.mem_top (by simp)
    norm_num [normSq] at hc
  have hg : SpacelikeGeodesic Real.cosh (fun _ => 0) id := by
    refine ⟨contDiff_const, contDiff_id, ?_⟩
    intro s
    simp [normSq, Real.deriv_cosh, Real.deriv_sinh]
  have hj : Jacobi Real.cosh (fun _ => 0) id Real.sin (fun _ => 0) := by
    refine ⟨Real.contDiff_sin, contDiff_const, ?_⟩
    intro s
    simp [Real.deriv_cosh, Real.deriv_sinh, Real.deriv_sin, Real.deriv_cos]
  apply h Real.cosh Real.contDiff_cosh Real.cosh_pos (by infer_instance) hn _ _ hg 0 Real.pi Real.pi_pos
  refine ⟨Real.sin, (fun _ => 0), hj, by simp, by simp, Real.pi / 2, ?_, ?_⟩
  · constructor <;> linarith [Real.pi_pos]
  · simp [Real.sin_pi_div_two]
