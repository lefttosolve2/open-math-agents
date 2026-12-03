import OMAStatements.S_mo_380342
import Mathlib

open OMA.S_mo_380342


theorem OMA.solution : type_of% @OMA.S_mo_380342.main := by
  intro L r hr hL
  have hset : {x : ℝ | x ∈ Set.Ioo 0 L ∧ min |x| |x - L| < r} = Set.Ioo 0 r ∪ Set.Ioo (L - r) L := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_Ioo, Set.mem_union, min_lt_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h | h⟩
      · rw [abs_of_pos h1] at h; left; exact ⟨h1, h⟩
      · rw [abs_of_neg (by linarith)] at h; right; constructor <;> linarith
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1, by linarith⟩, Or.inl (by rw [abs_of_pos h1]; exact h2)⟩
      · exact ⟨⟨by linarith, h2⟩, Or.inr (by rw [abs_of_neg (by linarith)]; linarith)⟩
  rw [hset, MeasureTheory.measure_union _ measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  · congr 1; ring
  · rw [Set.disjoint_left]
    intro x h1 h2
    simp only [Set.mem_Ioo] at h1 h2
    linarith
