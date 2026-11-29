import Mathlib

/-!
# A386649: Product of first n central trinomial coefficients (A002426) for n > 0 with a(0) = 1.

Status: open conjecture (Paul D. Hanna, Aug 2025; also stated in A214589, Aug 20 2025).

Source: https://oeis.org/A386649

a(n) = Product_(k=0..n) A002426(k) (offset 0, data 1, 1, 3, 21, 399, ...), where A002426(k), the central trinomial
coefficient, is the coefficient of x^k in (1 + x + x^2)^k.
Conjecture (in the entry): a(n) = A214589(n) - 2 for n >= 1, where A214589(n) is the number of n X n X n
triangular 0..2 arrays with every horizontal row having the same average value. Such an array has rows
i = 0, ..., n-1 (top to bottom), row i having i + 1 entries in 0..2; the average of a row is the sum of its
entries divided by its length. The equation is stated over ℤ.
-/

namespace OMA.S_oeis_a386649

open Polynomial

/-- A002426(k): the coefficient of x^k in (1 + x + x^2)^k. -/
noncomputable def A002426 (k : ℕ) : ℕ := ((1 + X + X ^ 2 : ℕ[X]) ^ k).coeff k

/-- a(n) = Product_(k=0..n) A002426(k). -/
noncomputable def a (n : ℕ) : ℕ := ∏ k ∈ Finset.range (n + 1), A002426 k

/-- All rows of the triangular array have the same average value. -/
def SameAvg {n : ℕ} (x : (i : Fin n) → Fin (i + 1) → Fin 3) : Prop :=
  ∀ i i' : Fin n, (∑ j, ((x i j : ℕ) : ℚ)) / ((i : ℚ) + 1) = (∑ j, ((x i' j : ℕ) : ℚ)) / ((i' : ℚ) + 1)

/-- A214589(n): the number of such triangular arrays with n rows. -/
noncomputable def A214589 (n : ℕ) : ℕ := Nat.card {x : (i : Fin n) → Fin (i + 1) → Fin 3 // SameAvg x}

theorem main : ∀ n : ℕ, 1 ≤ n → (a n : ℤ) = (A214589 n : ℤ) - 2 := by
  sorry

end OMA.S_oeis_a386649
