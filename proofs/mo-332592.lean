import OMAStatements.S_mo_332592
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_332592.main := by
  intro a ε ha0 ha1 hε E
  have hE : E = Set.Icc 0 (min 1 (a + ε)) := by
    ext x
    constructor
    · rintro ⟨⟨h0, h1⟩, y, ⟨hy0, hya⟩, hxy⟩
      exact ⟨h0, le_min h1 (by linarith [(abs_le.mp hxy).2])⟩
    · rintro ⟨h0, hx⟩
      have h1 := hx.trans (min_le_left _ _)
      have h2 := hx.trans (min_le_right _ _)
      refine ⟨⟨h0, h1⟩, min x a, ⟨le_min h0 ha0, min_le_right _ _⟩, ?_⟩
      rcases le_total x a with h | h
      · rw [min_eq_left h, sub_self, abs_zero]
        exact hε
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        linarith
  exact ⟨hE, by rw [hE, Real.volume_Icc, sub_zero]⟩
