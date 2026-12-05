import Mathlib

namespace OMA.S_oeis_a243050

def fermat (k : ℕ) : ℕ := 2 ^ (2 ^ k) + 1

/-- A243050 restricted to odd inputs, where the binary period is the
multiplicative order of 2 modulo the input itself. -/
def isMember (n : ℕ) : Prop :=
  1 < n ∧ ¬ Nat.Prime n ∧ Odd n ∧
    ∃ j : ℕ, n - 1 = orderOf (2 : ZMod n) * 2 ^ j

theorem main : ∀ k : ℕ, ¬ Nat.Prime (fermat k) → isMember (fermat k) := by
  sorry

end OMA.S_oeis_a243050
