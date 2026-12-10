import OMAStatements.S_mo_279976
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279976.main := by
  refine ⟨fun e => e.diam_univ, ?_⟩
  intro a b c d hab hcd
  refine ⟨?_, Real.diam_Ioo hab.le, Real.diam_Ioo hcd.le, fun h => by
    rwa [Real.diam_Ioo hab.le, Real.diam_Ioo hcd.le]⟩
  intro x hx y hy
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨min (min (x - a) (b - x)) (min (y - c) (d - y)), ?_, ?_, ?_, ?_, ?_⟩
  · apply lt_min <;> apply lt_min <;> linarith
  · rw [Real.ball_eq_Ioo]
    apply Set.Ioo_subset_Ioo
    · grind
    · grind
  · rw [Real.ball_eq_Ioo]
    apply Set.Ioo_subset_Ioo
    · grind
    · grind
  · exact (IsometryEquiv.addRight (y - x)).isometry
  · rw [Real.ball_eq_Ioo, Real.ball_eq_Ioo, Set.image_add_const_Ioo]
    congr 1 <;> ring
