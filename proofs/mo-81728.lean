import OMAStatements.S_mo_81728

namespace OMA.P_mo_81728

open OMA.S_mo_81728 MeasureTheory

theorem solution : ∀ (p : ℝ) (hp : 0 ≤ p) (hp2 : p < 1 / 2),
    MeasureTheory.volume (Set.Icc (0 : ℝ) p ∪ Set.Icc (1 - p) 1) = ENNReal.ofReal (2 * p) := by
  intro p hp hp2
  have hdisj : Disjoint (Set.Icc (0 : ℝ) p) (Set.Icc (1 - p) 1) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  rw [measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc, sub_zero,
    sub_sub_cancel, ← ENNReal.ofReal_add hp hp]
  congr 1
  ring

end OMA.P_mo_81728

theorem OMA.solution : type_of% @OMA.S_mo_81728.main := OMA.P_mo_81728.solution
