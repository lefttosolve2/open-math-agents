import OMAStatements.S_mo_255318

-- Reduction mo-255318.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_255318_R1

open OMA.S_mo_255318

def H1 : Prop := ∀ n r : ℕ, 2 ≤ r →
      (∃ decideWord : Word n → Bool,
        Nonempty (Turing.TM2ComputableInPolyTime id encodeBool decideWord) ∧
          ∀ w, decideWord w = true ↔ wordValue r w = 1)

def H2 : Prop := ∀ n r : ℕ, (∃ normalForm : Word n → Word n,
        Nonempty (Turing.TM2Computable id id normalForm) ∧
          (∀ w, wordValue r (normalForm w) = wordValue r w) ∧
          ∀ u v, normalForm u = normalForm v ↔ wordValue r u = wordValue r v)

theorem main : H1 → H2 → type_of% @OMA.S_mo_255318.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_255318_R1
