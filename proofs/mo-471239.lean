import OMAStatements.S_mo_471239
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471239.main := by
  refine ⟨?_, ?_⟩
  · intro x y
    have hpos : (1 + x^2 + y^2) ≠ 0 := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hd1 : HasDerivAt (fun t : ℝ => 1 + t^2 + y^2) (2 * x) x :=
      (((hasDerivAt_pow 2 x).const_add 1).add_const (y^2)).congr_deriv (by norm_num)
    have hd2 : HasDerivAt (fun t : ℝ => 1 + x^2 + t^2) (2 * y) y :=
      ((hasDerivAt_pow 2 y).const_add (1 + x^2)).congr_deriv (by norm_num)
    have hn : HasDerivAt (fun t : ℝ => -t) (-1) y := (hasDerivAt_id' y).neg
    have h1 : HasDerivAt (fun t : ℝ => t / (1 + t^2 + y^2))
        ((1 * (1 + x^2 + y^2) - x * (2 * x)) / (1 + x^2 + y^2)^2) x :=
      (hasDerivAt_id' x).div hd1 hpos
    have h2 : HasDerivAt (fun t : ℝ => -t / (1 + x^2 + t^2))
        ((-1 * (1 + x^2 + y^2) - (-y) * (2 * y)) / (1 + x^2 + y^2)^2) y :=
      hn.div hd2 hpos
    have hc : OMA.S_mo_471239.curl (fun a b => -b / (1 + a^2 + b^2))
        (fun a b => a / (1 + a^2 + b^2)) x y = 2 / (1 + x^2 + y^2)^2 := by
      show deriv (fun t : ℝ => t / (1 + t^2 + y^2)) x
        - deriv (fun t : ℝ => -t / (1 + x^2 + t^2)) y = _
      rw [h1.deriv, h2.deriv]
      field_simp
      ring
    rw [hc]
    field_simp
  · intro x y h
    have hne : x^2 + y^2 ≠ 0 := ne_of_gt h
    have hpos : (1 + x^2 + y^2) ≠ 0 := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have key : 1 + (x / (x^2 + y^2))^2 + (-y / (x^2 + y^2))^2
        = (1 + x^2 + y^2) / (x^2 + y^2) := by
      field_simp
      ring
    rw [key]
    field_simp
