import OMAStatements.S_mo_46311

-- Reduction mo-46311.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_46311_R1

open OMA.S_mo_46311

def H1 : Prop := (∀ (I:Type) (f:I→ℂ), Summable f → ∀ z:ℂ,
      HasSum (fun r:ℕ => coeff f r*z^r) (∏' i, (1+f i*z)))

def H2 : Prop := (∀ (I:Type) (r:ℕ), coeff (fun _:I => 0) (r+1)=0)

def H3 : Prop := ∀ a:ℕ→ℂ,
      (∀ k,block a (0,k)=a k)

def H4 : Prop := (∀ b i,portion a b i=if i.1≤b then block a i else 0) ∧ (∀ b k,block a (b+1,k)=coeff (portion a b) (k+1)) ∧ (Summable a → ∀ b,Summable (portion a b)) ∧ (Summable (block a) ↔ ∀ k,a k=0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_46311.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_46311_R1
