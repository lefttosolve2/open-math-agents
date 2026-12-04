import OMAStatements.S_mo_207209
import Mathlib

open MeasureTheory Set Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_207209.main := by
  intro f g c x a b hf hg hfx ha
  refine ⟨fun z => ?_, ?_, mul_ne_zero ha (Real.exp_pos _).ne'⟩
  · constructor
    · intro h
      have h2 : (f z - c) * Real.exp (g z) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · linarith
      · exact absurd h3 (Real.exp_pos _).ne'
    · intro h; rw [h]; ring
  · have h1 : HasDerivAt (fun z => f z - c) a x := hf.sub_const c
    have h2 : HasDerivAt (fun z => Real.exp (g z)) (Real.exp (g x) * b) x := hg.exp
    have h3 := (h1.mul h2).const_add c
    exact h3.congr_deriv (by rw [hfx]; ring)
