import Mathlib

/-!
# Efficiently getting bits of N! ?

Source: https://mathoverflow.net/questions/42046
Credit: @ssepic

The question (as asked): given `N` and `M`, is it possible to get the `M`'th bit of `N!` in time
`O(p(ln N, ln M))` for some polynomial `p`? (Equivalently, with `N = 2^η`, `M = 2^μ`: find bit
`2^μ` of `(2^η)!` in time `O(p(η, μ))`.)

`main` states the affirmative answer: the map `(N, M) ↦ (M'th bit of N!)` is computable by a
Turing machine in time polynomial in the length of the binary input, i.e. polynomial in
`log N + log M`, which is the same as `O(p(ln N, ln M))` for a polynomial `p`.

Conventions:
* Model of computation: Mathlib's `Turing.TM2ComputableInPolyTime` (multi-stack Turing machines;
  polynomial time is robust across the standard machine models).
* Input: the pair `(N, M)` in Mathlib's product encoding `Computability.encodingProd` of the
  binary encodings `Computability.encodingNatBool` (length `Θ(log N + log M)`).
  Output: one bit, in `Computability.encodingBoolBool`.
* "The `M`'th bit" is `Nat.testBit (N !) M`, the coefficient of `2 ^ M` in the binary expansion of
  `N!` (bits indexed from the least significant one, starting at `0`; this matches "bit `2^μ`").
  The question's main case is base 2 and time; its asides ("or digit of any small base",
  "time/space", "NP-complete?") are not part of this statement.
-/

namespace OMA.S_mo_42046

open Computability

/-- The function asked about: the `M`'th binary digit of `N!`. -/
def factorialBit (x : ℕ × ℕ) : Bool := Nat.testBit (Nat.factorial x.1) x.2

theorem main :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodingProd encodingNatBool encodingNatBool).encode encodingBoolBool.encode
      factorialBit) := by
  sorry

end OMA.S_mo_42046
