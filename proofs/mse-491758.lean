import OMAStatements.S_mse_491758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_491758.main := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_Ico]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    by_contra h
    push_neg at h
    have hs1 := Real.sq_sqrt (show (0 : ℝ) ≤ -7 * x + 1 by linarith)
    have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ x + 10 by linarith)
    have p1 := Real.sqrt_nonneg (-7 * x + 1)
    have p2 := Real.sqrt_nonneg (x + 10)
    have ha : Real.sqrt (-7 * x + 1) ≤ 8 := by nlinarith
    have hb : 1 ≤ Real.sqrt (x + 10) := by nlinarith
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨h1, by linarith, ?_⟩
    have hs1 := Real.sq_sqrt (show (0 : ℝ) ≤ -7 * x + 1 by linarith)
    have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ x + 10 by linarith)
    have p1 := Real.sqrt_nonneg (-7 * x + 1)
    have p2 := Real.sqrt_nonneg (x + 10)
    have ha : 8 < Real.sqrt (-7 * x + 1) := by nlinarith
    have hb : Real.sqrt (x + 10) < 1 := by nlinarith
    linarith
