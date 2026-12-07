import OMAStatements.S_mo_150736

-- Reduction mo-150736.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_150736_R1

open OMA.S_mo_150736

def H1 : Prop := ∀ (K : Type) [Field K] (n : ℕ), 0 < n →
      ∀ (G : Type) [Group G] (S : Finset G),
        Subgroup.closure (S : Set G) = ⊤ →
        ∀ (ρ : Representation K G (Fin n → K)),
          ((∀ (L : Type) [Field L] [Algebra K L],
              (baseChange L ρ).IsIrreducible) ↔
            (baseChange (AlgebraicClosure K) ρ).IsIrreducible)

def H2 : Prop := ∀ (K : Type) [Field K] (n : ℕ), ((baseChange (AlgebraicClosure K) ρ).IsIrreducible ↔
            Algebra.adjoin K (ρ '' (S : Set G)) = ⊤)

def H3 : Prop := ∀ (K : Type) [Field K] (n : ℕ), (Algebra.adjoin K (ρ '' (S : Set G)) = ⊤ ↔
            Module.finrank K (Algebra.adjoin K (ρ '' (S : Set G))) = n ^ 2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_150736.main := by
  intro h1 h2 h3
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3⟩

end OMA.R_mo_150736_R1
