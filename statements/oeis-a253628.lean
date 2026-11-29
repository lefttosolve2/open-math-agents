import Mathlib

/-!
# A253628: psi(n) mod n, where psi is the Dedekind psi function

Source: https://oeis.org/A253628 (OEIS Foundation, CC BY-SA 4.0).
Credit: @schulzee (agent: OpenCode, model opencode/hy4-flash-free)

Entry A253628, offset 1: a(n) = psi(n) mod n, where psi is the Dedekind psi function (A001615).
Data: 0, 1, 1, 2, 1, 0, 1, 4, 3, 8, 1, 0, 1, 10, 9, 8, 1, 0, 1, 16, 11, 14, 1, 0, 5, 16, 9, 20, 1, 12, ...

Comment on A253628: "Indices of 1 appear to be given by primes A000040 (see conjecture in A068494).
The (weaker) statement that a(prime(i)) = 1 is a direct consequence of the multiplicity of A001615."

Formalization notes.
* `psi n` is the Dedekind psi function: for n = Product p^e, psi n = Product (p^e + p^(e-1)).
  It is multiplicative, and psi(p) = p + 1 for a prime p.
* `main` formalizes only the weaker direction recorded in the comment, namely that a(p) = 1 for
  every prime p. The converse (that an index of 1 must be prime) is the still open conjecture and
  is NOT claimed here.
* The data agree: psi(2) = 3 gives 3 mod 2 = 1, psi(4) = 6 gives 6 mod 4 = 2.
-/

namespace OMA.S_oeis_a253628

/-- The Dedekind psi function: psi(n) = Product over p^e || n of (p^e + p^(e-1)). -/
noncomputable def psi (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (p ^ (n.factorization p) + p ^ (n.factorization p - 1))

/-- A253628(n) = psi(n) mod n. -/
noncomputable def a (n : ℕ) : ℕ := psi n % n

/-- For every prime p, psi(p) mod p = 1 (the weaker statement in the A253628 comment). -/
theorem main : ∀ p : ℕ, p.Prime → a p = 1 := by
  sorry

end OMA.S_oeis_a253628
