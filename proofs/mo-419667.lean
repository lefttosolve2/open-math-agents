import OMAStatements.S_mo_419667
import Mathlib

/-!
# mo-419667: no spatially constant solution with the given terminal value

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/419667

Proof sketch. `√1 = 1` and `√4 = 2`, so the hypotheses read `v + u² + 1 = 0` and
`v + u² / 8 + 1 = 0`. Subtracting gives `(7/8) u² = 0`, hence `u = 0`, and then `v = -1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_419667.main := by
  intro u v h1 h4
  have s4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [Real.sqrt_one, mul_one, div_one] at h1
  rw [s4, show u ^ 2 / (4 * 2 : ℝ) = u ^ 2 / 8 by ring] at h4
  have hu2 : u ^ 2 = 0 := by linarith
  have hu : u = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hu2
  refine ⟨hu, ?_⟩
  rw [hu2] at h1
  linarith
