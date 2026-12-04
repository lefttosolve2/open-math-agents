import OMAStatements.S_mo_371425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371425.main := by
  intro p r hr
  have hball : Metric.ball p r = Set.Ioo (p - r) (p + r) := by
    ext x
    rw [Metric.mem_ball]
    simp only [Real.dist_eq]
    rw [abs_lt]
    constructor
    · intro h
      constructor <;> linarith
    · rintro ⟨h₁, h₂⟩
      constructor <;> linarith
  rw [hball, Real.diam_Ioo]
  · ring
    grind
  · linarith
