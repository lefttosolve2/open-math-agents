import OMAStatements.S_mo_361212
import Mathlib

/-!
The hypothesis `NonpositiveSpacelike f` is vacuous: the vector `(1, 0)` has negative squared norm.
So two-dimensional de Sitter space, with `f = cosh`, is admissible, and along its equator
`t = 0`, `x = s` the Jacobi field `A = sin`, `B = 0` vanishes at `0` and `π` but not at `π / 2`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361212.main) := by
  intro h
  have d1 : (deriv fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := deriv_const' 0
  have d2 : (deriv fun s : ℝ => s) = fun _ => 1 := deriv_id''
  have d3 : (deriv fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := deriv_const' 1
  refine h Real.cosh Real.contDiff_cosh Real.cosh_pos inferInstance ?_ (fun _ => 0) (fun s => s)
    ?_ 0 Real.pi Real.pi_pos ⟨Real.sin, fun _ => 0, ?_, by simp, by simp,
      Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, by simp⟩
  · intro t P hP hpos
    exfalso
    have := hpos (1, 0) (by rw [hP]; exact Submodule.mem_top) (by simp)
    norm_num [OMA.S_mo_361212.normSq] at this
  · refine ⟨contDiff_const, contDiff_id, fun s => ?_⟩
    simp only [OMA.S_mo_361212.normSq, d1, d2, d3, Real.deriv_cosh, Real.sinh_zero,
      Real.cosh_zero]
    norm_num
  · refine ⟨Real.contDiff_sin, contDiff_const, fun s => ⟨?_, ?_⟩⟩
    · simp only [d1, d2, Real.deriv_cosh, Real.deriv_sinh, Real.deriv_sin, Real.deriv_cos',
        Real.sinh_zero, Real.cosh_zero]
      ring
    · simp only [d1, d2, Real.deriv_cosh, Real.deriv_sinh, Real.deriv_sin,
        Real.sinh_zero, Real.cosh_zero]
      ring
