import OMAStatements.S_mo_513707

-- Reduction mo-513707.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_513707_R1

open OMA.S_mo_513707

def H1 : Prop := ∀ {G : Type*} [AddCommGroup G] (a b c d : G) (h₁ : -a+b = 0) (h₂ : -(3:ℤ) • b+c+d = 0) (h₆ : (2:ℤ) • a-(3:ℤ) • b+(2:ℤ) • c = 0) (h₇ : a-(2:ℤ) • b+c = 0), a = 0

def H2 : Prop := ∀ {G : Type*} [AddCommGroup G] (a b c d : G) (h₁ : -a+b = 0) (h₂ : -(3:ℤ) • b+c+d = 0) (h₆ : (2:ℤ) • a-(3:ℤ) • b+(2:ℤ) • c = 0) (h₇ : a-(2:ℤ) • b+c = 0), b = 0

def H3 : Prop := ∀ {G : Type*} [AddCommGroup G] (a b c d : G) (h₁ : -a+b = 0) (h₂ : -(3:ℤ) • b+c+d = 0) (h₆ : (2:ℤ) • a-(3:ℤ) • b+(2:ℤ) • c = 0) (h₇ : a-(2:ℤ) • b+c = 0), c = 0

def H4 : Prop := ∀ {G : Type*} [AddCommGroup G] (a b c d : G) (h₁ : -a+b = 0) (h₂ : -(3:ℤ) • b+c+d = 0) (h₆ : (2:ℤ) • a-(3:ℤ) • b+(2:ℤ) • c = 0) (h₇ : a-(2:ℤ) • b+c = 0), d = 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_513707.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_513707_R1
