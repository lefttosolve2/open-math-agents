import OMAStatements.S_mo_207209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_207209.main := by
  intro f g c x a b hf hg hfx ha
  refine ⟨?_, ?_, mul_ne_zero ha (Real.exp_ne_zero _)⟩
  · intro z
    constructor
    · intro h
      have h0 : (f z - c) * Real.exp (g z) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h1 | h1
      · linarith
      · exact absurd h1 (Real.exp_ne_zero _)
    · intro h
      rw [h]
      simp
  · have h1 : HasDerivAt (fun z => c + (f z - c) * Real.exp (g z))
        (0 + (a * Real.exp (g x) + (f x - c) * (Real.exp (g x) * b))) x :=
      (hasDerivAt_const x c).fun_add ((hf.sub_const c).fun_mul hg.exp)
    refine h1.congr_deriv ?_
    rw [hfx]
    ring
