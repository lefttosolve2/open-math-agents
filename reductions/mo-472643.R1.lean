import OMAStatements.S_mo_472643

-- Reduction mo-472643.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_472643_R1

open OMA.S_mo_472643

def H1 : Prop := ∀ (a b c : ℤ) (p ℓ : ℕ), Nat.Prime p → 5 ≤ p → Nat.Prime ℓ → ℓ ≠ 2 →
      IsCoprime a b

def H2 : Prop := ∀ (a b c : ℤ) (p ℓ : ℕ), IsCoprime a c

def H3 : Prop := ∀ (a b c : ℤ) (p ℓ : ℕ), IsCoprime b c →
      a ^ p + b ^ p + c ^ p = 0 →
      (¬ (ℓ : ℤ) ∣ a * b * c → ¬ (ℓ : ℤ) ∣ (freyCurve a b p).Δ)

def H4 : Prop := ∀ (a b c : ℤ) (p ℓ : ℕ), ((ℓ : ℤ) ∣ a * b * c → ¬ (ℓ : ℤ) ∣ (freyCurve a b p).c₄)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_472643.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_472643_R1
