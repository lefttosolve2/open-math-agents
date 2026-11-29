import OMAReductions.R_oeis_a067803_R1
import Mathlib

/-!
Reduction of oeis-a067803.R1.H2: lift odd n ≡ 3 (mod 4) to two classes mod 8.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a067803_R1_H2_R1

open ArithmeticFunction

/-- The class n ≡ 3 (mod 8). -/
def H1 : Prop := ∀ n : ℕ, n % 8 = 3 → 11 * n + 7 ≤ 4 * sigma 1 n →
    sigma 1 n ≠ sigma 1 (n + 1) + n

/-- The class n ≡ 7 (mod 8). -/
def H2 : Prop := ∀ n : ℕ, n % 8 = 7 → 11 * n + 7 ≤ 4 * sigma 1 n →
    sigma 1 n ≠ sigma 1 (n + 1) + n

theorem main : H1 → H2 → OMA.R_oeis_a067803_R1.H2 := by
  intro h1 h2 n ho hr hineq
  have : n % 8 = 3 ∨ n % 8 = 7 := by
    have : n % 8 % 4 = n % 4 := Nat.mod_mod_of_dvd n (by norm_num : 4 ∣ 8)
    omega
  rcases this with h | h
  · exact h1 n h hineq
  · exact h2 n h hineq

end OMA.R_oeis_a067803_R1_H2_R1
