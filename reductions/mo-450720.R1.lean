import OMAStatements.S_mo_450720

-- Reduction mo-450720.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_450720_R1

open OMA.S_mo_450720

def H1 : Prop := (∀ p q : ℍ[ℝ], φ (p + q) = φ p + φ q)

def H2 : Prop := (∀ (r : ℝ) (q : ℍ[ℝ]), φ (r • q) = r • φ q)

def H3 : Prop := φ 1 = 1

def H4 : Prop := (∀ p q : ℍ[ℝ], φ (p * q) = φ q * φ p) ∧ (∀ q : ℍ[ℝ], φ (φ q) = q) ∧ ∀ q : ℍ[ℝ], φ q = qi * star q * qi⁻¹

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_450720.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_450720_R1
