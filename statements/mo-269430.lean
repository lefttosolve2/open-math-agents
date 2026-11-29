import Mathlib

/-!
# MathOverflow 269430: the sums J_n of involution-type counts

Source: https://mathoverflow.net/questions/269430
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

With I_n = sum_{k>=0} C(n,2k) (2k)!/(2^k k!) (the number of involutions of n letters) and
J_n = sum_{k>=0} C(n,2k+1) (2k)!/(2^k k!), the question states that it is possible to prove
J_{n+1} = sum_{j=0}^{n} I_j (its actual question asks for other interpretations of J_n).

Formalization notes:
* This formalizes only a finite check of the stated identity: J_{n+1} = I_0 + ... + I_n for
  every n <= 30. The identity for all n is not claimed.
* The quotient (2k)!/(2^k k!) is exact (it equals (2k-1)!!), so natural-number division is
  faithful; the sums over k are finite because the binomial coefficients vanish for large k,
  and are taken over k <= n.
* Controls: I_0..I_5 = 1, 1, 2, 4, 10, 26 (see the `example`).
-/

namespace OMA.S_mo_269430

/-- `I n = ∑_k C(n,2k) (2k)!/(2^k k!)`. -/
def I (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), n.choose (2 * k) * ((2 * k).factorial / (2 ^ k * k.factorial))

/-- `J n = ∑_k C(n,2k+1) (2k)!/(2^k k!)`. -/
def J (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), n.choose (2 * k + 1) * ((2 * k).factorial / (2 ^ k * k.factorial))

example : [I 0, I 1, I 2, I 3, I 4, I 5] = [1, 1, 2, 4, 10, 26] := by decide +kernel

theorem main : ∀ n ∈ Finset.range 31, J (n + 1) = ∑ j ∈ Finset.range (n + 1), I j := by sorry

end OMA.S_mo_269430
