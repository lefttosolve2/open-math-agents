import OMAStatements.S_mo_56968

-- Reduction mo-56968.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_56968_R1

open OMA.S_mo_56968

def H1 : Prop := (∀ E : Set (ℝ × ℝ), IsClosed E →
      (SupportsCoupling E ↔ ∀ m : ℕ, ∃ w : BinIndex m → BinIndex m → ℝ,
        HasNormalBinMasses m w ∧ possibleMass E m w = 1))

def H2 : Prop := (∀ E : Set (ℝ × ℝ), MeasurableSet E →
      (SupportsCoupling E ↔ ∃ K : ℕ → Set (ℝ × ℝ),
        Monotone K ∧ (∀ k, IsCompact (K k) ∧ K k ⊆ E) ∧
        ∀ m : ℕ, ∃ w : BinIndex m → BinIndex m → ℝ, HasNormalBinMasses m w ∧
          ∀ k ≤ m, 1 - (1 / 2 : ℝ) ^ (k + 1) ≤ possibleMass (K k) m w))

def H3 : Prop := (∃! a : ℝ, 0 < a ∧ centerMass a = 1 / 2)

def H4 : Prop := (∀ a : ℝ, 0 ≤ a → (SupportsCoupling (openEndedStrip a) ↔ centerMass a ≤ 1 / 2)) ∧ (∀ a : ℝ, 0 ≤ a →
      ((∃ b : ℝ, a < b ∧ SupportsCoupling (finiteStrip a b)) ↔ centerMass a < 1 / 2)) ∧ (∀ a b : ℝ, 0 ≤ a → a < b → SupportsCoupling (finiteStrip a b) →
      2 * centerMass a + 2 * rightTail (b + a / 2) ≤ 1) ∧ (∀ a b : ℝ, 0 ≤ a → a < b → 2 * a ≤ b →
      2 * centerMass a + 4 * rightTail (b / 2) ≤ 1 → SupportsCoupling (finiteStrip a b))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_56968.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_56968_R1
