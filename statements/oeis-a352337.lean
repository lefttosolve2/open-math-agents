import Mathlib

/-!
# OEIS A352337: Numbers m such that A_m(j) = 1 for some j, where A_m(k+1) = 2*A_m(k) - sigma(A_m(k)) and A_m(1) = m.

Source: https://oeis.org/A352337

Conjecture: every term has some k for which A_m(k) is a power of two.
-/

namespace OMA.S_oeis_a352337

def sig (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

def step (n : ℤ) : ℤ := 2 * n - (sig n.toNat : ℤ)

def A (m : ℕ) (k : ℕ) : ℤ := step^[k - 1] (m : ℤ)

def P (m : ℕ) : Prop := 0 < m ∧ ∃ j : ℕ, 1 ≤ j ∧ A m j = 1

def inSeq (m : ℕ) : Bool := decide (0 < m) && (List.range (m + 2)).any (fun j => A m (j + 1) == 1)

def a352337 (n : ℕ) : ℕ := ((List.range (10 * n + 10)).filter inSeq).getD (n - 1) 0

theorem main : ∀ m : ℕ, P m → ∃ k : ℕ, 1 ≤ k ∧ ∃ e : ℕ, A m k = (2 : ℤ) ^ e := by
  sorry

end OMA.S_oeis_a352337
