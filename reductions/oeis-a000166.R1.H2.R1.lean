import OMAReductions.R_oeis_a000166_R1
import Mathlib

/-!
Reduction of oeis-a000166.R1.H2: split the two even classes mod 8.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a000166_R1_H2_R1

/-- The class n ≡ 4 (mod 8). -/
def H1 : Prop := ∀ n a : ℕ, 10000 < n → Even n → n % 8 = 4 → 1 < a →
    (∀ p : ℕ, p ≤ 71 → p.Prime →
      p ∣ numDerangements (n % p) → p ^ 2 ∣ numDerangements (n % p ^ 2)) →
    (∀ p : ℕ, (p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29) →
      p ∣ n - 1 → p ^ 2 ∣ n - 1) →
    numDerangements n ≠ a ^ 2

/-- The class n ≡ 6 (mod 8). -/
def H2 : Prop := ∀ n a : ℕ, 10000 < n → Even n → n % 8 = 6 → 1 < a →
    (∀ p : ℕ, p ≤ 71 → p.Prime →
      p ∣ numDerangements (n % p) → p ^ 2 ∣ numDerangements (n % p ^ 2)) →
    (∀ p : ℕ, (p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29) →
      p ∣ n - 1 → p ^ 2 ∣ n - 1) →
    numDerangements n ≠ a ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a000166_R1.H2 := by
  intro h1 h2 n a hn he hr ha hp hn1
  rcases hr with h | h
  · exact h1 n a hn he h ha hp hn1
  · exact h2 n a hn he h ha hp hn1

end OMA.R_oeis_a000166_R1_H2_R1
