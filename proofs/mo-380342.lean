import OMAStatements.S_mo_380342
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380342.main := by
  intro L r hr hL
  have hset : {x : ℝ | x ∈ Set.Ioo 0 L ∧ min |x| |x-L| < r}
      = Set.Ioo 0 r ∪ Set.Ioo (L - r) L := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_Ioo, Set.mem_union, min_lt_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, h⟩
      rw [abs_of_pos h0, abs_of_neg (by linarith)] at h
      rcases h with h | h
      · left
        exact ⟨h0, h⟩
      · right
        exact ⟨by linarith, h1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · have hx : 0 < x ∧ x < L := ⟨h0, by linarith⟩
        refine ⟨hx, ?_⟩
        rw [abs_of_pos hx.1, abs_of_neg (by linarith)]
        left
        exact h1
      · have hx : 0 < x ∧ x < L := ⟨by linarith, h1⟩
        refine ⟨hx, ?_⟩
        rw [abs_of_pos hx.1, abs_of_neg (by linarith)]
        right
        linarith
  have hdisj : Disjoint (Set.Ioo 0 r) (Set.Ioo (L - r) L) :=
    Set.disjoint_left.mpr (fun x hx hx' => by
      simp only [Set.mem_Ioo] at hx hx'
      linarith)
  rw [hset, MeasureTheory.measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring
