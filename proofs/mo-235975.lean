import OMAStatements.S_mo_235975

namespace OMA.P_mo_235975
open OMA.S_mo_235975

theorem solution : ∀ a b : ℂ,
    (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ↔ a ≠ 0 ∧ b / a ≠ 0 ∧ b / a ≠ 1) ∧
    (a ≠ 0 → a * (b / a) = b) := by
  intro a b
  refine ⟨⟨?_, ?_⟩, fun ha => mul_div_cancel₀ b ha⟩
  · rintro ⟨ha, hb, hab⟩
    refine ⟨ha, div_ne_zero hb ha, ?_⟩
    intro h1
    exact hab ((div_eq_one_iff_eq ha).mp h1).symm
  · rintro ⟨ha, hba0, hba1⟩
    refine ⟨ha, ?_, ?_⟩
    · intro hb; exact hba0 (by simp [hb])
    · intro hab; exact hba1 (by rw [← hab, div_self ha])

end OMA.P_mo_235975

theorem OMA.solution : type_of% @OMA.S_mo_235975.main := OMA.P_mo_235975.solution
