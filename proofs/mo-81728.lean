import OMAStatements.S_mo_81728
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_81728.main := by
  intro p hp hp2
  have hd : Disjoint (Set.Icc (0:ℝ) p) (Set.Icc (1 - p) 1) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    linarith [hx.2, hx'.1]
  rw [MeasureTheory.measure_union hd measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring
