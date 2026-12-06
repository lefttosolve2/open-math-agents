import OMAStatements.S_mo_278600

-- Reduction mo-278600.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_278600_R1

open OMA.S_mo_278600

def H1 : Prop := ∀ (n : ℕ) (k l : ℤ), Nonempty (SerreDifferential n k l)

def H2 : Prop := ∀ (n : ℕ) (k l : ℤ), ∀ (d : SerreDifferential n k l),
        (∀ x : E4Page n, d.toAddMonoidHom (d.toAddMonoidHom x) = 0)

def H3 : Prop := ∀ (n : ℕ) (k l : ℤ), (∀ j : ℕ,
          d.toAddMonoidHom (TrivSqZeroExt.inr (hyperplaneClass n ^ j)) =
            TrivSqZeroExt.inl ((k * l) • hyperplaneClass n ^ (j + 2)))

def H4 : Prop := ∀ (n : ℕ) (k l : ℤ), (∀ j : ℕ, n < j + 2 →
          d.toAddMonoidHom (TrivSqZeroExt.inr (hyperplaneClass n ^ j)) = 0) ∧ (∀ j : ℕ, j + 2 ≤ n → ∀ c : ℤ,
          d.toAddMonoidHom (TrivSqZeroExt.inr (c • hyperplaneClass n ^ j)) = 0 ↔
            c * (k * l) = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_278600.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_278600_R1
