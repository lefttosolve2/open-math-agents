import OMAStatements.S_mo_418175
import Mathlib

-- Problem: Differentiability of a weak solution
-- Credit: @kent234535

open OMA.S_mo_418175

theorem OMA.solution : type_of% @OMA.S_mo_418175.main := by
  let h : ℝ × ℝ → ℝ := fun z => z.1 + z.2
  have hx : dx h = fun _ => 1 := by
    funext z
    exact ((hasDerivAt_id z.1).add_const z.2).deriv
  have hy : dy h = fun _ => 1 := by
    funext z
    exact ((hasDerivAt_id z.2).const_add z.1).deriv
  refine ⟨h, by intro n; unfold h; fun_prop, ?_, ?_, ?_⟩
  · intro z
    rw [hx, hy]
    simp [dx, dy]
  · intro x
    simp [hx, hy]
  · intro hd
    have hc : DifferentiableAt ℝ (fun t : ℝ => ((0 : ℝ), t)) 0 := by fun_prop
    have he := hd.comp 0 hc
    have habs : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
      simpa [Function.comp_def, evenReflection, h] using he
    exact not_differentiableAt_abs_zero habs
