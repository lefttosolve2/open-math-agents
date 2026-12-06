import OMAStatements.S_mo_81728
import Mathlib

/-!
Since p < 1 - p, the intervals [0, p] and [1 - p, 1] are disjoint, so the volume of
their union is p + p = 2p.
-/

theorem OMA.solution : type_of% @OMA.S_mo_81728.main := by
  intro p hp hp2
  have hd : Disjoint (Set.Icc (0 : ℝ) p) (Set.Icc (1 - p) 1) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    linarith [hx.2, hx'.1]
  rw [MeasureTheory.measure_union hd measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
    show (2 : ℝ) * p = (p - 0) + (1 - (1 - p)) by ring,
    ENNReal.ofReal_add (by linarith) (by linarith)]
