import OMAStatements.S_oeis_a000254

-- Reduction oeis-a000254.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a000254_R1

open OMA.S_oeis_a000254

def H1 : Prop := (∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      (n.Prime → a n % n = n - 1) ∧ (¬ n.Prime → a n % n = 0))

def H2 : Prop := (∀ n : ℕ, 3 ≤ n →
      (n.Prime → a (n + 1) ^ 2 - a n ^ 2 ≡ 4 * n [MOD n ^ 2]) ∧
      (¬ n.Prime → (a (n + 1) ^ 2 - a n ^ 2) % n ^ 2 = 0))

def H3 : Prop := (∀ n : ℕ, 3 ≤ n →
      (n.Prime → (a (n + 1) ^ 3 - a n ^ 2) % n = n - 2) ∧
      (¬ n.Prime → (a (n + 1) ^ 3 - a n ^ 2) % n = 0))

def H4 : Prop := (∀ n : ℕ, 3 ≤ n →
      (n.Prime → (a n ^ 2 + a (n + 1) ^ 2) % n = 2) ∧
      (¬ n.Prime → (a n ^ 2 + a (n + 1) ^ 2) % n = 0))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a000254.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_oeis_a000254_R1
