import OMAStatements.S_mo_435313
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435313.main := by
  have key : ∀ u : ℝ, 0 ≤ u → Real.rpow (u ^ 2) (3 / 2) = u ^ 3 := by
    intro u hu
    show (u ^ 2) ^ (3 / 2 : ℝ) = u ^ 3
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu, ← Real.rpow_natCast u 3]
    norm_num
  intro x y
  constructor
  · intro h
    refine ⟨Real.sqrt |x|, Real.sqrt |y|, Real.sqrt_nonneg _, Real.sqrt_nonneg _,
      Real.sq_sqrt (abs_nonneg x), Real.sq_sqrt (abs_nonneg y), ?_⟩
    rw [← key _ (Real.sqrt_nonneg _), ← key _ (Real.sqrt_nonneg _),
      Real.sq_sqrt (abs_nonneg x), Real.sq_sqrt (abs_nonneg y)]
    exact h
  · rintro ⟨u, v, hu, hv, hx, hy, h⟩
    rw [← hx, ← hy, key u hu, key v hv]
    exact h
