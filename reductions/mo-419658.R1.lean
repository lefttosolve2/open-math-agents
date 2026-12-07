import OMAStatements.S_mo_419658

-- Reduction mo-419658.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_419658_R1

open OMA.S_mo_419658

def H1 : Prop := (∀ f g : L1T,
      ‖conv f g‖ ≤ ‖f‖ * ‖g‖ ∧
      conv f g = conv g f ∧
      (∀ h : L1T, conv (conv f g) h = conv f (conv g h)) ∧
      (∀ k : ℤ, coeffL1 (conv f g) k = coeffL1 f k * coeffL1 g k))

def H2 : Prop := (∀ n : ℕ,
      closedIdealGen (polyP (n + 1)) =
        Submodule.span ℂ ({fourierL1 0, fourierL1 ((n + 1 : ℕ) : ℤ)} : Set L1T))

def H3 : Prop := I_submod = Submodule.span ℂ ({fourierL1 0} : Set L1T)

def H4 : Prop := (∃ e : QuotientCharacter ≃ {k : ℤ // k ≠ 0},
      ∀ (χ : QuotientCharacter) (f : L1T),
        χ.toFun (Submodule.Quotient.mk f) = coeffL1 f (e χ).1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_419658.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_419658_R1
