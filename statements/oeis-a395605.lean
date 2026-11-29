import Mathlib

/-!
A395605, Simone Cammarasana, April 30, 2026.
Source: https://oeis.org/A395605
Credit: @rgoldman73-dev (Codex).

The Lucas numbers are the traces of powers of the Fibonacci matrix:
L(0)=2, L(1)=1, L(n+2)=L(n+1)+L(n).
For prime p, the additive Mobius transform at p^(k+1) is
L(p^(k+1))-L(p^k). Its quotient by p^(k+1) is an integer.

The conjectural p-adic limit and its leading digit are expressed by
congruences: the integer sequence must be Cauchy modulo every p^r,
and its eventual residue modulo p must equal its initial residue.
Completeness of Z_p makes these precisely the stated limit and digit
conditions. Index k=0 here corresponds to u_1 in the source.
-/
namespace OMA.S_oeis_a395605

def fibMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]
def lucas (n : ℕ) : ℤ := Matrix.trace (fibMatrix ^ n)
def u (p k : ℕ) : ℤ :=
  (lucas (p ^ (k + 1)) - lucas (p ^ k)) / (p : ℤ) ^ (k + 1)

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 →
    (∀ r : ℕ, ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N,
      u p k % (p : ℤ) ^ r = u p l % (p : ℤ) ^ r) ∧
    (∃ N : ℕ, ∀ k ≥ N, u p k % p = u p 0 % p) := by
  sorry

end OMA.S_oeis_a395605
