import OMAReductions.R_oeis_a230596_R1
import Mathlib

/-!
Reduction of oeis-a230596.R1.H1: lift n ≡ 4 (mod 15) to two classes mod 30.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a230596_R1_H1_R1

/-- The class n ≡ 4 (mod 30). -/
def H1 : Prop := ∀ n : ℕ, n % 30 = 4 → 4 < n →
  ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
    x * y * z = t * (t + 1) / 2 ∧ p.Prime ∧ p ≠ 2 ∧ 8 * x + 1 = p ^ 2

/-- The class n ≡ 19 (mod 30). -/
def H2 : Prop := ∀ n : ℕ, n % 30 = 19 → 4 < n →
  ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
    x * y * z = t * (t + 1) / 2 ∧ p.Prime ∧ p ≠ 2 ∧ 8 * x + 1 = p ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a230596_R1.H1 := by
  intro h1 h2 n hr hn
  have : n % 30 = 4 ∨ n % 30 = 19 := by
    have : n % 30 % 15 = n % 15 := Nat.mod_mod_of_dvd n (by norm_num : 15 ∣ 30)
    omega
  rcases this with h | h
  · exact h1 n h hn
  · exact h2 n h hn

end OMA.R_oeis_a230596_R1_H1_R1
