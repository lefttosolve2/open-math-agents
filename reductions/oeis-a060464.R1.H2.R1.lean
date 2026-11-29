import OMAReductions.R_oeis_a060464_R1
import Mathlib

/-!
Reduction of oeis-a060464.R1.H2: split the four residue classes mod 9.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a060464_R1_H2_R1

/-- The class n ≡ 1 (mod 9). -/
def H1 : Prop := ∀ n : ℕ, n % 9 = 1 →
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

/-- The class n ≡ 2 (mod 9). -/
def H2 : Prop := ∀ n : ℕ, n % 9 = 2 →
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

/-- The class n ≡ 7 (mod 9). -/
def H3 : Prop := ∀ n : ℕ, n % 9 = 7 →
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

/-- The class n ≡ 8 (mod 9). -/
def H4 : Prop := ∀ n : ℕ, n % 9 = 8 →
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a060464_R1.H2 := by
  intro h1 h2 h3 h4 n hr
  rcases hr with h | h | h | h
  · exact h1 n h
  · exact h2 n h
  · exact h3 n h
  · exact h4 n h

end OMA.R_oeis_a060464_R1_H2_R1
