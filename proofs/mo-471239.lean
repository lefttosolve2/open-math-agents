import OMAStatements.S_mo_471239
import Mathlib
open OMA.S_mo_471239

theorem OMA.solution : type_of% @OMA.S_mo_471239.main := by
  constructor
  · intro x y
    have h : 1 + x^2 + y^2 ≠ 0 := by positivity
    have hx : HasDerivAt (fun t : ℝ => 1 + t^2 + y^2) (2*x) x := by
      simpa [id] using (((hasDerivAt_id x).pow 2).const_add 1).add_const (y^2)
    have hy : HasDerivAt (fun t : ℝ => 1 + x^2 + t^2) (2*y) y := by
      simpa [id] using ((hasDerivAt_id y).pow 2).const_add (1+x^2)
    have hq : HasDerivAt (fun t : ℝ => t / (1 + t^2 + y^2))
        ((1 * (1 + x^2 + y^2) - x * (2*x)) / (1 + x^2 + y^2)^2) x :=
      (hasDerivAt_id x).div hx h
    have hp : HasDerivAt (fun t : ℝ => -t / (1+x^2+t^2))
        (((-1) * (1+x^2+y^2) - (-y)*(2*y))/(1+x^2+y^2)^2) y :=
      (hasDerivAt_id y).neg.div hy h
    change -(deriv (fun t => t / (1+t^2+y^2)) x -
      deriv (fun t => -t / (1+x^2+t^2)) y) / (2*Real.pi) = _
    rw [hq.deriv, hp.deriv]
    field_simp [h, Real.pi_ne_zero] <;> ring
  · intro x y h
    have hr : x^2 + y^2 ≠ 0 := ne_of_gt h
    have hr' : 1 + x^2 + y^2 ≠ 0 := by positivity
    have he : 1 + (x / (x^2+y^2))^2 + (-y/(x^2+y^2))^2 =
        (1+x^2+y^2)/(x^2+y^2) := by
      field_simp [hr] <;> ring
    rw [he]
    field_simp [hr, hr', Real.pi_ne_zero] <;> ring
