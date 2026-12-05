import OMAStatements.S_mo_332592
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332592.main := by
  intro a ε ha ha1 hε E
  have hE : E = Set.Icc 0 (min 1 (a + ε)) := by
    ext x
    simp only [E, Set.mem_setOf_eq, Set.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, y, ⟨hy0, hya⟩, hxy⟩
      have h2 := (abs_le.mp hxy).2
      exact ⟨hx0, hx1, by linarith⟩
    · rintro ⟨hx0, hx1, hxa⟩
      refine ⟨⟨hx0, hx1⟩, ?_⟩
      rcases le_total x a with h | h
      · exact ⟨x, ⟨hx0, h⟩, by simpa using hε⟩
      · exact ⟨a, ⟨ha, le_refl a⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  refine ⟨hE, ?_⟩
  rw [hE, Real.volume_Icc, sub_zero]
