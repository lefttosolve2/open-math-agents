import OMAStatements.S_mo_289993
import Mathlib

private lemma derivPoly (a t : ℝ) : HasDerivAt (fun z : ℝ => z^2-a*z^3) (2*t-a*(3*t^2)) t := by
  simpa [Pi.sub_def, Pi.mul_def, Pi.pow_def, Function.id_def] using
    (((hasDerivAt_id t).pow 2).sub (((hasDerivAt_id t).pow 3).const_mul a))

theorem OMA.solution : type_of% @OMA.S_mo_289993.main := by
  intro ε hε
  let x : ℝ := ε / 2
  let a : ℝ := 2 / (3 * x)
  have hx : 0 < x := by dsimp [x]; linarith
  have hxe : x < ε := by dsimp [x]; linarith
  have hax : 3 * a * x = 2 := by dsimp [a]; field_simp
  refine ⟨a, x, hx, hxe, ?_, ?_, ?_⟩
  · simpa using derivPoly a 0
  · have h : 2*x-a*(3*x^2) = 0 := by linear_combination -x*hax
    simpa [h] using derivPoly a x
  · simpa [Pi.sub_def, Pi.pow_def, Function.id_def] using
      (((hasDerivAt_id (0:ℝ)).const_mul 2).sub (((hasDerivAt_id (0:ℝ)).pow 2).const_mul (3*a)))
