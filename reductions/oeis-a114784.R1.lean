import OMAStatements.S_oeis_a114784
import Mathlib

/-! # Reduction oeis-a114784.R1 - "digits 2 then prime(n)": iff split, table vs tail

The conjecture: `HasPrime n` (some `k ≥ 1` digits `2` followed by the decimal
digits of `prime n` is prime) holds exactly when `n ≠ 1` and `n ≠ 3`. Split at
`n = 100`:

* `H1` : the full equivalence for `1 ≤ n ≤ 100` - a finite range where each
  admissible `n` has a computationally checkable witness `k`, while the two
  forbidden cases produce numbers ending in `2` and `5` respectively (even, or
  divisible by `5`).
* `H2` : `HasPrime n` for every `n > 100` - the open tail; there `n ≠ 1, 3` is
  automatic, so existence alone reassembles the equivalence. -/

namespace OMA.R_oeis_a114784_R1

/-- Table range: the equivalence holds for `1 ≤ n ≤ 100`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 100 → (OMA.S_oeis_a114784.HasPrime n ↔ (n ≠ 1 ∧ n ≠ 3))

/-- Tail: every `n > 100` has a prime witness (`n ≠ 1 ∧ n ≠ 3` is automatic). -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → OMA.S_oeis_a114784.HasPrime n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a114784.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => h2 n (by omega)⟩

end OMA.R_oeis_a114784_R1
