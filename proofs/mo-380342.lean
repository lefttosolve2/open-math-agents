import OMAStatements.S_mo_380342
import Mathlib

open MeasureTheory

lemma layer_set_eq (L r : ℝ) (hr : 0 ≤ r) (hL : 2*r ≤ L) :
    {x : ℝ | x ∈ Set.Ioo 0 L ∧ min |x| |x-L| < r} =
      Set.Ioo 0 r ∪ Set.Ioo (L-r) L := by
  ext x
  constructor
  · rintro ⟨⟨hx0, hxL⟩, hm⟩
    rw [abs_of_pos hx0, abs_of_nonpos (sub_nonpos.mpr hxL.le)] at hm
    rcases min_lt_iff.mp hm with h | h
    · exact Or.inl ⟨hx0, h⟩
    · exact Or.inr ⟨by linarith, hxL⟩
  · simp only [Set.mem_union, Set.mem_Ioo]
    rintro (⟨hx0, hxr⟩ | ⟨hxr, hxL⟩)
    · refine ⟨⟨hx0, by linarith⟩, ?_⟩
      rw [abs_of_pos hx0]
      exact lt_of_le_of_lt (min_le_left _ _) hxr
    · refine ⟨⟨by linarith, hxL⟩, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hxL.le)]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_380342.main := by
  intro L r hr hL
  rw [layer_set_eq L r hr hL, measure_union]
  · rw [Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_add (by positivity)]
    congr 1 <;> ring
    grind
  · apply Set.disjoint_left.2
    intro x hx hy
    linarith [hx.2, hy.1]
  · exact measurableSet_Ioo
