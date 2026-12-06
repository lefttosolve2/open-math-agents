import OMAStatements.S_mo_383355

-- Reduction mo-383355.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_383355_R1

open OMA.S_mo_383355

def H1 : Prop := ∀ q t : ℝ, 0 < q → q < 1 → 0 < t → t < 1 →
    (∀ a : ℕ → ℝ, a 0 = 1 →
      (∀ n, (1-q^(n+1))*a (n+1) = (1-t*q^n)*a n) → a = coeff q t)

def H2 : Prop := ∀ q t : ℝ, 2*g q t 2/((g q t 1)^2+g q t 2) = mix q t

def H3 : Prop := ∀ q t : ℝ, 0 < twist q t

def H4 : Prop := ∀ q t : ℝ, twist q t < 1 ∧ twist q q = q ∧ twist 0 t = 0 ∧ (mix (twist q t) t = mix q t ↔ q=t)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_383355.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_383355_R1
