import OMAReductions.R_oeis_a397445_R1
import Mathlib

/-!
Reduction of oeis-a397445.R1.H1: lift n ≡ 0 (mod 4) to two classes mod 8.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a397445_R1_H1_R1

/-- The class n ≡ 0 (mod 8). -/
def H1 : Prop := ∀ n : ℕ, n % 8 = 0 → (OMA.S_oeis_a397445.krawtchouk n).permanent ≠ 0

/-- The class n ≡ 4 (mod 8). -/
def H2 : Prop := ∀ n : ℕ, n % 8 = 4 → (OMA.S_oeis_a397445.krawtchouk n).permanent ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a397445_R1.H1 := by
  intro h1 h2 n hr
  have : n % 8 = 0 ∨ n % 8 = 4 := by
    have : n % 8 % 4 = n % 4 := Nat.mod_mod_of_dvd n (by norm_num : 4 ∣ 8)
    omega
  rcases this with h | h
  · exact h1 n h
  · exact h2 n h

end OMA.R_oeis_a397445_R1_H1_R1
