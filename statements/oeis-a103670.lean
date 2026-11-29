import Mathlib

/-!
# A103670: smallest m such that A102730(m) = n

Source: https://oeis.org/A103670
Credit: @gaudinfrederic

Definition (OEIS): `a(n)` is the smallest `m` such that
`A102730(m) = n`, where `A102730(m)` counts the factorials `k!`,
`0 ≤ k ≤ m`, whose binary representation is a contiguous substring of
the binary representation of `m!` (the indices `k = 0` and `k = 1` are
both counted, as in the merged statement `statements/oeis-a102730`).

Conjecture (verbatim in the entry): "Reinhard Zumkeller conjectures (at
A102730) that this sequence is finite. I conjecture the contrary, that
a(n) exists for every n." `main` states Greathouse's conjecture:
`A102730` attains every value `n ≥ 1`.

## Encoding

* `occurs m n` mirrors `oeis-a102730`: the binary expansion of `m!`
  occurs as a contiguous substring of that of `n!`. Reversing both
  words preserves contiguous containment, so Lean's
  least-significant-digit-first expansions may be used throughout.
* `term n` counts the indices `m ≤ n` with `occurs m n`; no `k > n`
  can satisfy it since `k! > n!` then has more binary digits than `n!`
  (or equals it in length, whence infixity would force `k! = n!`).
-/

namespace OMA.S_oeis_a103670

/-- `m!` occurs as a contiguous substring of the binary expansion of
`n!` (little-endian digit lists, as in `oeis-a102730`). -/
def occurs (m n : ℕ) : Prop :=
  (Nat.digits 2 m.factorial).IsInfix (Nat.digits 2 n.factorial)

/-- `A102730 n`: the number of indices `0 ≤ m ≤ n` whose factorial
occurs in the binary expansion of `n!`. -/
noncomputable def term (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter (fun m => occurs m n)).card

/-- Greathouse's conjecture in A103670: `a(n)` exists for every `n`,
i.e. for every `n ≥ 1` some `m` satisfies `A102730 m = n`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, term m = n := by
  sorry

end OMA.S_oeis_a103670
