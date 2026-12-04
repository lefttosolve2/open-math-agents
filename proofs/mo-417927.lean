import OMAStatements.S_mo_417927
import Mathlib

/- At the maximum point, `f x₀ ^ 2 ≤ g x₀ * f x₀ ≤ B * f x₀`, so `f x₀ > B ≥ 0` is impossible. -/
theorem OMA.solution : type_of% @OMA.S_mo_417927.main := by
  intro X f g lap x₀ B hB hnonneg hmax hg hlap hpde x
  have h0 := hnonneg x₀
  have hx := hmax x
  by_contra hcon
  push_neg at hcon
  have h1 : B < f x₀ := lt_of_lt_of_le hcon hx
  nlinarith [mul_le_mul_of_nonneg_right hg h0, mul_pos (sub_pos.mpr h1) (lt_of_le_of_lt hB h1)]
