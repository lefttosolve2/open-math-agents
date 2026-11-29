import OMAStatements.S_oeis_a397341
import Mathlib

/-! # Reduction oeis-a397341.R1 - prime concatenations `F|p`, table vs tail

The conjecture: for every `F ≥ 1` there is a prime `p` such that the
concatenation `F * 10^d(p) + p` is again prime. Split at `F = 100`:

* `H1` : `1 ≤ F ≤ 100`, discharged by a finite table of prime witnesses
  (each `F` in this range has a computationally checkable prime `p`;
  primality of a table entry and of its concatenation is certifiable).
* `H2` : `F > 100`, the open tail needing a uniform construction. -/

namespace OMA.R_oeis_a397341_R1

/-- Table range: prefixes `1 ≤ F ≤ 100` are witnessed by a prime `p`. -/
def H1 : Prop :=
  ∀ F : ℕ, 1 ≤ F → F ≤ 100 → ∃ p : ℕ, p.Prime ∧
    (F * 10 ^ (Nat.digits 10 p).length + p).Prime

/-- Tail: every prefix `F > 100` is witnessed by a prime `p`. -/
def H2 : Prop :=
  ∀ F : ℕ, 100 < F → ∃ p : ℕ, p.Prime ∧
    (F * 10 ^ (Nat.digits 10 p).length + p).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397341.main := by
  intro h1 h2 F hF
  rcases Nat.lt_or_ge F 101 with hb | hb
  · exact h1 F hF (by omega)
  · exact h2 F (by omega)

end OMA.R_oeis_a397341_R1
