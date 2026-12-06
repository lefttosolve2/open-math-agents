import OMAStatements.S_mo_81903

-- Reduction mo-81903.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_81903_R1

open OMA.S_mo_81903

def H1 : Prop := ∀ p m : ℕ, p.Prime → 0 < m → ∀ n q r : ℕ,
    (n,q,r) ∈ enumeration p m ↔
      q.Prime

def H2 : Prop := ∀ p m : ℕ, q ≠ p

def H3 : Prop := ∀ p m : ℕ, 0 < n

def H4 : Prop := ∀ p m : ℕ, 0 < r ∧ n ∣ m ∧ p^n + q^r ∣ p^(2*m)-1 ∧ p^m < q^r

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_81903.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_81903_R1
