import OMAStatements.S_mo_239233

namespace OMA.P_mo_239233
open OMA.S_mo_239233 Polynomial

theorem solution :
    (∀ r : ℝ, r ^ 2 = 5 → ((1 + r) / 2) ^ 2 - ((1 + r) / 2) - 1 = 0 ∧
      2 * ((1 + r) / 2) - 1 = r) ∧
    (∀ x : ZMod 2, x ^ 2 - 5 = (x + 1) ^ 2) ∧
    ((1 : ZMod 2) ^ 2 - 5 = 0 ∧ 2 * (1 : ZMod 2) = 0) ∧
    (∀ x : ZMod 2, x ^ 2 - x - 1 ≠ 0) := by
  refine ⟨fun r hr => ⟨by linear_combination (1 / 4 : ℝ) * hr, by ring⟩,
    by decide, by decide, by decide⟩

end OMA.P_mo_239233

theorem OMA.solution : type_of% @OMA.S_mo_239233.main := OMA.P_mo_239233.solution
