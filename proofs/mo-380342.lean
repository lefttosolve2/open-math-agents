import OMAStatements.S_mo_380342
import Mathlib

/-!
# Lebesgue measure of the r-boundary layer of (0, L)

Proves `OMA.S_mo_380342.main`:
For `0 ≤ r` and `2 * r ≤ L`:
- If `r = 0`, the boundary layer is empty and both sides equal `0`.
- If `0 < r`, `{x ∈ (0, L) | min |x| |x - L| < r}` splits into the disjoint union
  `Set.Ioo 0 r ∪ Set.Ioo (L - r) L`, whose Lebesgue measure is
  `ENNReal.ofReal r + ENNReal.ofReal r = ENNReal.ofReal (2 * r)`.
-/

open OMA.S_mo_380342 MeasureTheory

open OMA.S_mo_380342 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_380342.main := by
  intro L r hr h2r
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp only [mul_zero, ENNReal.ofReal_zero]
    have hempty : {x : ℝ | x ∈ Set.Ioo 0 L ∧ min |x| |x - L| < 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      exact le_min (abs_nonneg x) (abs_nonneg (x - L))
    rw [hempty, measure_empty]
  · have hset : {x : ℝ | x ∈ Set.Ioo 0 L ∧ min |x| |x - L| < r} =
        Set.Ioo 0 r ∪ Set.Ioo (L - r) L := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioo, min_lt_iff]
      constructor
      · rintro ⟨⟨hx0, hxL⟩, hlt | hlt⟩
        · rw [abs_of_pos hx0] at hlt
          left
          exact ⟨hx0, hlt⟩
        · rw [abs_of_neg (sub_neg.mpr hxL), neg_sub] at hlt
          right
          exact ⟨by linarith, hxL⟩
      · rintro (⟨hx0, hxr⟩ | ⟨hxLr, hxL⟩)
        · refine ⟨⟨hx0, by linarith⟩, Or.inl ?_⟩
          rw [abs_of_pos hx0]
          exact hxr
        · refine ⟨⟨by linarith, hxL⟩, Or.inr ?_⟩
          rw [abs_of_neg (sub_neg.mpr hxL), neg_sub]
          linarith
    have hdisj : Disjoint (Set.Ioo 0 r) (Set.Ioo (L - r) L) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [Set.mem_Ioo] at hx1 hx2
      linarith
    rw [hset, measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo]
    simp only [sub_zero, sub_sub_cancel]
    rw [← ENNReal.ofReal_add hr hr]
    congr 1
    ring
