import Mathlib

/-!
# A192062: Square Array T(ij) read by antidiagonals (from NE to SW) with columns 2j being the denominators of continued fraction convergents

Source: https://oeis.org/A192062
Credit: @bufoproover

Use zero-based row and column indices for the square arrays T of A192062
and A of A191971. For every natural column index j, including zero, set
T(0,j) = 0, T(1,j) = 1, A(0,j) = 2, and A(1,j) = 1. For i ≥ 1, use
T(2i,j) = T(2i-2,j) + T(2i-1,j),
T(2i+1,j) = T(2i-1,j) + j*T(2i,j),
A(2i,j) = j*A(2i-1,j) + A(2i-2,j), and
A(2i+1,j) = A(2i,j) + A(2i-1,j). ([oeis.org](https://oeis.org/A192062))

The conjecture is that T(2n,j) = A(n,j)*T(n,j),
A(3n,j) = A(n,j)*B(n,j), B(5n,j) = B(n,j)*C(n,j),
C(7n,j) = C(n,j)*D(n,j), and so on through the primes in increasing
order. A solution is a single infinite sequence of integer-valued arrays
starting with T and A, with each multiplication identity holding for
every positive row index n and every natural column index j. The step
from array k to array k+1 uses prime index k, with index zero giving 2. ([oeis.org](https://oeis.org/A192062/internal))
-/

namespace OMA.S_oeis_a192062

def T : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 1
  | n + 2, j =>
      T n j + (if n % 2 = 0 then 1 else j) * T (n + 1) j

def A : ℕ → ℕ → ℕ
  | 0, _ => 2
  | 1, _ => 1
  | n + 2, j =>
      A n j + (if n % 2 = 0 then j else 1) * A (n + 1) j

theorem main :
    ∃ X : ℕ → ℕ → ℕ → ℤ,
      (∀ n j : ℕ, X 0 n j = (T n j : ℤ)) ∧
      (∀ n j : ℕ, X 1 n j = (A n j : ℤ)) ∧
      (∀ k n j : ℕ, 0 < n →
        X k (Nat.nth Nat.Prime k * n) j = X k n j * X (k + 1) n j) := by
  sorry

end OMA.S_oeis_a192062
