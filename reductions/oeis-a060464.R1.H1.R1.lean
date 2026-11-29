import OMAReductions.R_oeis_a060464_R1
import Mathlib

/-!
Reduction of oeis-a060464.R1.H1: split n ≡ 0 (mod 3) into the three classes mod 9.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a060464_R1_H1_R1

/-- The class n ≡ 0 (mod 9). -/
def H1 : Prop := ∀ n : ℕ, n % 9 = 0 →
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

/-- The class n ≡ 3 (mod 9). -/
def H2 : Prop := ∀ n : ℕ, n % 9 = 3 →
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

/-- The class n ≡ 6 (mod 9). -/
def H3 : Prop := ∀ n : ℕ, n % 9 = 6 →
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

theorem main : H1 → H2 → H3 → OMA.R_oeis_a060464_R1.H1 := by
  intro h0 h3 h6 n hn
  have : n % 9 = 0 ∨ n % 9 = 3 ∨ n % 9 = 6 := by
    have : n % 9 % 3 = n % 3 := Nat.mod_mod_of_dvd n (by norm_num : 3 ∣ 9)
    omega
  rcases this with h | h | h
  · exact h0 n h
  · exact h3 n h
  · exact h6 n h

end OMA.R_oeis_a060464_R1_H1_R1
