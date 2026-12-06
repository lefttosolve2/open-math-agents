import OMAStatements.S_mo_92986

-- Reduction mo-92986.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_92986_R1

open OMA.S_mo_92986

def H1 : Prop := ∀ (p : ℕ) (_ : Fact p.Prime), Function.Injective (inclusion p)

def H2 : Prop := ∀ (p : ℕ) (_ : Fact p.Prime), (∀ i : (ZMod p)ˣ, IsCokernel (inclusion p) (projection p i))

def H3 : Prop := ∀ (p : ℕ) (_ : Fact p.Prime), ∀ i j : (ZMod p)ˣ,
      (∃ e : ZMod p ≃+ ZMod p,
          e.toAddMonoidHom.comp (projection p i) = projection p j)

def H4 : Prop := ∀ (p : ℕ) (_ : Fact p.Prime), ((∃ e : ZMod (p ^ 2) ≃+ ZMod (p ^ 2),
          e.toAddMonoidHom.comp (inclusion p) = inclusion p ∧
          (projection p j).comp e.toAddMonoidHom = projection p i) ↔ i = j)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_92986.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_92986_R1
