import OMAStatements.S_mo_375795

namespace OMA.P_mo_375795

open OMA.S_mo_375795

theorem solution : ∀ (V : Type) (M W : Set (Triple V)),
  (∃ b : V → Bool, feasible M W b) ↔ ∃ b : V → Bool, cnf M W b := by
  intro V M W
  have heq : ∀ b : V → Bool, feasible M W b ↔ cnf M W b := by
    intro b
    constructor
    · rintro ⟨hM, hW⟩
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · have h := hM t ht; unfold blackCount at h
        cases h1 : b t.1 <;> cases h2 : b t.2.1 <;> cases h3 : b t.2.2 <;> simp_all
      · have h := hW t ht; unfold blackCount at h
        cases h1 : b t.1 <;> cases h2 : b t.2.1 <;> cases h3 : b t.2.2 <;> simp_all
    · rintro ⟨hM, hW⟩
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · have h := hM t ht; unfold blackCount
        cases h1 : b t.1 <;> cases h2 : b t.2.1 <;> cases h3 : b t.2.2 <;> simp_all
      · have h := hW t ht; unfold blackCount
        cases h1 : b t.1 <;> cases h2 : b t.2.1 <;> cases h3 : b t.2.2 <;> simp_all
  exact exists_congr heq

end OMA.P_mo_375795

theorem OMA.solution : type_of% @OMA.S_mo_375795.main := OMA.P_mo_375795.solution
