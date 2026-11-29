import OMAStatements.S_oeis_a087669
import Mathlib

/-!
Reduction of oeis-a087669: split starts (2n+1)/n by n mod 4.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087669_R1

open OMA.S_oeis_a087669

/-- n ≡ 0 (mod 4). -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n % 4 = 0 → ∃ m : ℕ, (f^[m] ((2 * n + 1 : ℚ) / n)).den = 1

/-- n ≡ 1 (mod 4). -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n % 4 = 1 → ∃ m : ℕ, (f^[m] ((2 * n + 1 : ℚ) / n)).den = 1

/-- n ≡ 2 (mod 4). -/
def H3 : Prop := ∀ n : ℕ, 1 ≤ n → n % 4 = 2 → ∃ m : ℕ, (f^[m] ((2 * n + 1 : ℚ) / n)).den = 1

/-- n ≡ 3 (mod 4). -/
def H4 : Prop := ∀ n : ℕ, 1 ≤ n → n % 4 = 3 → ∃ m : ℕ, (f^[m] ((2 * n + 1 : ℚ) / n)).den = 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a087669.main := by
  intro h0 h1 h2 h3 n hn
  have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases this with h | h | h | h
  · exact h0 n hn h
  · exact h1 n hn h
  · exact h2 n hn h
  · exact h3 n hn h

end OMA.R_oeis_a087669_R1
