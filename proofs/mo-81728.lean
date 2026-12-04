import OMAStatements.S_mo_81728
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_81728.main := by
  intro p hp hp2
  have hdisj : Disjoint (Set.Icc (0 : ℝ) p) (Set.Icc (1 - p) 1) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  rw [MeasureTheory.measure_union hdisj measurableSet_Icc,
    Real.volume_Icc, Real.volume_Icc, sub_zero, show (1 : ℝ) - (1 - p) = p by ring,
    ← ENNReal.ofReal_add hp hp]
  congr 1; ring
