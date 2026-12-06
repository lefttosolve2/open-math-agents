import OMAStatements.S_mo_172342

-- Reduction mo-172342.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_172342_R1

open OMA.S_mo_172342

def H1 : Prop := iteratedDeriv 0 (fun z : ℂ => (Complex.Gamma z)⁻¹) 0 / (Nat.factorial 0 : ℂ) = 0

def H2 : Prop := iteratedDeriv 1 (fun z : ℂ => (Complex.Gamma z)⁻¹) 0 / (Nat.factorial 1 : ℂ) = 1

def H3 : Prop := iteratedDeriv 2 (fun z : ℂ => (Complex.Gamma z)⁻¹) 0 / (Nat.factorial 2 : ℂ)
      = (Real.eulerMascheroniConstant : ℂ)

def H4 : Prop := iteratedDeriv 3 (fun z : ℂ => (Complex.Gamma z)⁻¹) 0 / (Nat.factorial 3 : ℂ)
      = (Real.eulerMascheroniConstant : ℂ) ^ 2 / 2 - (Real.pi : ℂ) ^ 2 / 12

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_172342.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_172342_R1
