import OMAReductions.R_oeis_a382055_R1
import Mathlib

/-!
Reduction of oeis-a382055.R1.H1: lift n ≡ 0 (mod 4) to two classes mod 8.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a382055_R1_H1_R1

/-- The class n ≡ 0 (mod 8). -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n % 8 = 0 → ∃ m : ℕ, 1 ≤ m ∧ OMA.S_oeis_a382055.Good n m

/-- The class n ≡ 4 (mod 8). -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → n % 8 = 4 → ∃ m : ℕ, 1 ≤ m ∧ OMA.S_oeis_a382055.Good n m

theorem main : H1 → H2 → OMA.R_oeis_a382055_R1.H1 := by
  intro h0 h4 n hn hr
  have : n % 8 = 0 ∨ n % 8 = 4 := by
    have : n % 8 % 4 = n % 4 := Nat.mod_mod_of_dvd n (by norm_num : 4 ∣ 8)
    omega
  rcases this with h | h
  · exact h0 n hn h
  · exact h4 n hn h

end OMA.R_oeis_a382055_R1_H1_R1
