import OMAStatements.S_mo_234490
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234490.main := by
  intro H A θ v I hv hH E0 hD
  have hd : HasDerivAt (fun x : ℝ => A * x ^ θ * H x)
      (A * (θ * v ^ (θ - 1)) * H v + A * v ^ θ * deriv H v) v :=
    ((Real.hasDerivAt_rpow_const (Or.inl hv.ne')).const_mul A).mul hH.hasDerivAt
  have E1 : A * (θ * v ^ (θ - 1)) * H v + A * v ^ θ * deriv H v = 1 := by
    rw [← hd.deriv]
    exact hD
  have hPQ : v ^ (θ - 1) * v = v ^ θ := by
    rw [Real.rpow_sub_one hv.ne' θ]
    field_simp
  generalize v ^ θ = P at *
  generalize v ^ (θ - 1) = Q at *
  generalize H v = h at *
  generalize deriv H v = h' at *
  linear_combination (v * h) * E1 - A * θ * h ^ 2 * hPQ - (θ * h + v * h') * E0
