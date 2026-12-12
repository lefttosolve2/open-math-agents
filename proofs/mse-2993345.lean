import OMAStatements.S_mse_2993345
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2993345.main := by
  constructor
  · intro a b hab
    dsimp only at hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h <;>
    rcases abs_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> rcases abs_cases b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
    rw [ha, hb] at hab <;> nlinarith
  · intro y
    rcases le_total 0 y with hy | hy
    · refine ⟨Real.sqrt y, ?_⟩
      dsimp only
      rw [abs_of_nonneg (Real.sqrt_nonneg y), Real.mul_self_sqrt hy]
    · refine ⟨-Real.sqrt (-y), ?_⟩
      dsimp only
      rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), neg_mul, Real.mul_self_sqrt (by linarith), neg_neg]
