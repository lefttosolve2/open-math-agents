import OMAStatements.S_mse_691572
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_691572.main := by
  intro f a b c d x₀ hx hf he hl
  have hmin : IsLocalMin (fun x => f x - (c * x + d)) x₀ := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    show f x₀ - (c * x₀ + d) ≤ f y - (c * y + d)
    linarith [hl y hy]
  have h1 := hf.hasDerivAt.sub (((hasDerivAt_id' (x := x₀)).const_mul c).add_const d)
  rw [mul_one] at h1
  have h2 := hmin.hasDerivAt_eq_zero h1
  linarith
