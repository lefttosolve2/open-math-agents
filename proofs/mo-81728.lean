import OMAStatements.S_mo_81728
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_81728.main := by
  intro p hp hp2
  have hdisj : Disjoint (Set.Icc (0 : ℝ) p) (Set.Icc (1 - p) 1) :=
    Set.disjoint_left.mpr (fun x hx hx' => by
      have h1 := hx.2
      have h2 := hx'.1
      linarith)
  rw [MeasureTheory.measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring
