import OMAStatements.S_mo_87914
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_87914.main := by
  intro f g h hfg
  have hnonneg : 0 ≤ f := by
    rw [hfg]
    positivity
  have hle : g ^ 2 ≤ f := by
    rw [hfg]
    linarith [sq_nonneg h]
  have hsqrt : Real.sqrt (f - g ^ 2) = |h| := by
    have harg : f - g ^ 2 = h ^ 2 := by linarith [hfg]
    rw [harg, Real.sqrt_sq_eq_abs]
  refine ⟨hnonneg, hle, ?_⟩
  rw [hsqrt]
  rcases le_total 0 h with hpos | hneg
  · left
    exact (abs_of_nonneg hpos).symm
  · right
    rw [abs_of_nonpos hneg]
    grind
