import OMAReductions.R_oeis_a090698_R1
import Mathlib

/-!
Reduction of oeis-a090698.R1.H2: split n mod 5 into the three surviving classes.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a090698_R1_H2_R1

/-- The class n ≡ 0 (mod 5). -/
def H1 : Prop := ∀ p n : ℕ, p.Prime → p = 2 * n ^ 2 + 1 → n % 5 = 0 →
    ¬ (2 ^ (p - 1) - 3).Prime

/-- The class n ≡ 1 (mod 5). -/
def H2 : Prop := ∀ p n : ℕ, p.Prime → p = 2 * n ^ 2 + 1 → n % 5 = 1 →
    ¬ (2 ^ (p - 1) - 3).Prime

/-- The class n ≡ 4 (mod 5). -/
def H3 : Prop := ∀ p n : ℕ, p.Prime → p = 2 * n ^ 2 + 1 → n % 5 = 4 →
    ¬ (2 ^ (p - 1) - 3).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a090698_R1.H2 := by
  intro h0 h1 h4 p n hp heq hn2 hn3
  have : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4 := by omega
  rcases this with h | h | h
  · exact h0 p n hp heq h
  · exact h1 p n hp heq h
  · exact h4 p n hp heq h

end OMA.R_oeis_a090698_R1_H2_R1
