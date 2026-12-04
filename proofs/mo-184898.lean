import OMAStatements.S_mo_184898

namespace OMA.P_mo_184898
open OMA.S_mo_184898

theorem solution : ∀ a b : ℤ, (∃ x : ℤ, a*x+b=0) ↔ a ∣ b := by
  intro a b
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨-x, by linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨-k, by linarith⟩

end OMA.P_mo_184898

theorem OMA.solution : type_of% @OMA.S_mo_184898.main := OMA.P_mo_184898.solution
