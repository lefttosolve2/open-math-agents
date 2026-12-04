import OMAStatements.S_mo_380342
import Mathlib

-- The set is the disjoint union of (0, r) and (L - r, L), each of length r.

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_380342.main := by
  intro L r hr hL
  have hset : {x : ℝ | x ∈ Set.Ioo 0 L ∧ min |x| |x - L| < r} =
      Set.Ioo 0 r ∪ Set.Ioo (L - r) L := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_Ioo, Set.mem_union]
    constructor
    · rintro ⟨⟨h0, h1⟩, hm⟩
      rw [abs_of_pos h0, abs_of_neg (by linarith), min_lt_iff] at hm
      rcases hm with h | h
      · left; exact ⟨h0, h⟩
      · right; exact ⟨by linarith, h1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · refine ⟨⟨h0, by linarith⟩, ?_⟩
        rw [abs_of_pos h0, min_lt_iff]
        left; exact h1
      · have hx : 0 < x := by linarith
        refine ⟨⟨hx, h1⟩, ?_⟩
        rw [abs_of_pos hx, abs_of_neg (by linarith), min_lt_iff]
        right; linarith
  have hdisj : Disjoint (Set.Ioo 0 r) (Set.Ioo (L - r) L) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨h2, _⟩
    linarith
  rw [hset, measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring
