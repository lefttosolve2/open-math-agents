import OMAStatements.S_mo_285531
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_285531.main := by
  intro u
  have h1 : ∀ s : ℝ, deriv (u s) = fun x => s * (2 * x) := by
    intro s
    funext x
    have : HasDerivAt (fun x : ℝ => s * x ^ 2) (s * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul s
    exact this.deriv
  have h2 : ∀ s : ℝ, deriv (deriv (u s)) 0 = 2 * s := by
    intro s
    rw [h1]
    have : HasDerivAt (fun x : ℝ => s * (2 * x)) (s * 2) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_mul s
    rw [this.deriv]
    ring
  have hI : ∫ s in (0 : ℝ)..1, 2 * s = 1 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  simp only [h2]
  rw [hI]
  norm_num
