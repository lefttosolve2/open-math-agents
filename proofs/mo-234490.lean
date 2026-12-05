import OMAStatements.S_mo_234490
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234490.main := by
  intro H A θ v I hv hH hval hder
  have hpow : HasDerivAt (fun x : ℝ => x ^ θ) (θ * v ^ (θ - 1)) v :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hv))
  have hprod : HasDerivAt (fun x : ℝ => A * x ^ θ * H x)
      (A * (θ * v ^ (θ - 1) * H v + v ^ θ * deriv H v)) v := by
    simpa [mul_add, mul_assoc, mul_left_comm, mul_comm] using
      ((hpow.mul hH.hasDerivAt).const_mul A)
  have hd : A * (θ * v ^ (θ - 1) * H v + v ^ θ * deriv H v) = 1 := by
    simpa [hprod.deriv] using hder
  have hp : v ^ θ = v * v ^ (θ - 1) := by
    have hh := Real.rpow_add (show 0 < v by exact hv) (θ - 1) 1
    rw [sub_add_cancel] at hh
    simpa [mul_comm] using hh
  rw [hp] at hd hval
  linear_combination (v * H v) * hd - (θ * H v + v * deriv H v) * hval
