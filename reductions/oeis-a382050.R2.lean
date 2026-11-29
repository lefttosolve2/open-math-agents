import OMAStatements.S_oeis_a382050
import Mathlib

/-!
Reduction of oeis-a382050.R2: split the existence conjecture by n mod 4.
The statement already excludes n ≡ 3 (mod 4); leave one hypothesis per remaining class.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a382050_R2

/-- Existence for n ≡ 0 (mod 4). -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n % 4 = 0 →
    ∃ m : ℕ, 0 < m ∧ (Nat.digits n (m * (m + 1))).Perm (List.range' 1 (n - 1))

/-- Existence for n ≡ 1 (mod 4). -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → n % 4 = 1 →
    ∃ m : ℕ, 0 < m ∧ (Nat.digits n (m * (m + 1))).Perm (List.range' 1 (n - 1))

/-- Existence for n ≡ 2 (mod 4). -/
def H3 : Prop :=
  ∀ n : ℕ, 5 < n → n % 4 = 2 →
    ∃ m : ℕ, 0 < m ∧ (Nat.digits n (m * (m + 1))).Perm (List.range' 1 (n - 1))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a382050.main := by
  intro h0 h1 h2 n hn hne
  have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 := by omega
  rcases this with h | h | h
  · exact h0 n hn h
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a382050_R2
