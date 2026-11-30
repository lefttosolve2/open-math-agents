import OMAStatements.S_oeis_a006077
import Mathlib

/-!
Reduction of oeis-a006077: split the three Hankel-determinant conjectures.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a006077_R1

open OMA.S_oeis_a006077

def H1 : Prop := ∀ n : ℕ, n % 3 = 1 → W n = 0

def H2 : Prop :=
  ∀ n : ℕ, (n % 3 = 0 ∨ n % 3 = 2) →
    ∃ k : ℕ, W n * (-1 : ℚ) ^ ((n + 1) / 3) / (6 : ℚ) ^ n = (2 * k + 1 : ℚ)

def H3 : Prop :=
  ∀ (p : ℕ) (x y : ℤ), Nat.Prime p → p % 3 = 1 →
    4 * (p : ℤ) = x ^ 2 + 27 * y ^ 2 → x % 3 = 1 →
    ∃ m : ℤ, W (p - 1) = (m : ℚ) ∧
      x * m ≡ (-1 : ℤ) ^ ((p + 1) / 2) * (x ^ 2 - (p : ℤ)) [ZMOD ((p : ℤ) ^ 2)]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a006077.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a006077_R1
