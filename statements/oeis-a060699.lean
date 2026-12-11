import Mathlib

/-!
# A060699: a(n) = floor(A^(C^n)), where A = 2.084551112207285611..., C = 1.221.

Source: https://oeis.org/A060699
Credit: @SirMacke

OEIS A060699 (Luis Rodriguez-Torres, 2001): a(n) = floor(A^(C^n)), offset 1, with C = 1.221 and
A = 2.084551112207285611..., a Mills-type prime-generating sequence ("Results from the application
of Caldwell's Generalized Mills's Theorem"). The listed terms are
2, 2, 3, 5, 7, 11, 19, 37, 83, 223, 739, 3181, 18911, 166679, 2376391, 60953117, 3202432763,
403823050201, all prime. The constant A is only known to finitely many digits: it is adjusted
digit by digit so that more and more terms are prime ("This value of A produces 18 primes. For 20
primes A must be adjusted to 2.084551112207285611.").

Comment of the entry (L. Rodriguez-Torres, Feb 10 2009):
  "The extension of the sequence is guaranteed by the Cramer conjecture. [...]"

So the open claim is that the sequence of primes can be extended indefinitely. Reading used: there
is a real constant A such that floor(A^(1.221^n)) is prime for every n >= 1 and such that the
terms for n = 1..18 are exactly the 18 terms listed in the entry. The source only asserts this
under Cramer's conjecture on prime gaps (with a heuristic argument); the statement below is the
unconditional claim, which is what remains open.
-/

namespace OMA.S_oeis_a060699

/-- The exponent `C = 1.221` of the entry. -/
noncomputable def C : ℝ := 1.221

/-- The 18 terms `a(1), ..., a(18)` listed in the OEIS entry. -/
def data : List ℕ :=
  [2, 2, 3, 5, 7, 11, 19, 37, 83, 223, 739, 3181, 18911, 166679, 2376391, 60953117, 3202432763,
    403823050201]

theorem main :
    ∃ A : ℝ, 0 < A ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ 18 → (⌊A ^ (C ^ n)⌋₊ : ℕ) = data.getD (n - 1) 0) ∧
      (∀ n : ℕ, 1 ≤ n → Nat.Prime ⌊A ^ (C ^ n)⌋₊) := by
  sorry

end OMA.S_oeis_a060699
