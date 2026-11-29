import Mathlib

/-!
# A139394: a(n) = A024899(n) - A024898(n)

Source: https://oeis.org/A139394
Credit: @gaudinfrederic

Conjecture (Zak Seidov, in the comments of A139394): "a(n) > 0, except
n=1,2,3,6,24, when a(n)=0."

## Encoding

* A024898 is the increasing sequence of positive integers `k` with `6k-1`
  prime, and A024899 the same with `6k+1` prime; `p898 n` and `p899 n` are
  their `n`-th terms (`Nat.nth` at `n - 1`, offset `1`).
* `a n = p899 n - p898 n` is taken over `ℤ` (the conjectured positivity is
  not part of the definition).
* The conjecture states: `a n = 0` exactly on `{1,2,3,6,24}` and `a n > 0`
  elsewhere. Verified against the OEIS data (`a 24 = 0`, `a 26 = 5`).
-/

namespace OMA.S_oeis_a139394

/-- The `n`-th positive `k` with `6 * k - 1` prime (offset `1`). -/
noncomputable def p898 (n : ℕ) : ℕ := Nat.nth (fun k => 0 < k ∧ Nat.Prime (6 * k - 1)) (n - 1)

/-- The `n`-th positive `k` with `6 * k + 1` prime (offset `1`). -/
noncomputable def p899 (n : ℕ) : ℕ := Nat.nth (fun k => 0 < k ∧ Nat.Prime (6 * k + 1)) (n - 1)

/-- `a n = p899 n - p898 n` over `ℤ`. -/
noncomputable def a (n : ℕ) : ℤ := (p899 n : ℤ) - (p898 n : ℤ)

/-- The exceptional indices where the conjecture places the zeros. -/
def zeros : Finset ℕ := {1, 2, 3, 6, 24}

/-- The conjecture on A139394. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ((n ∈ zeros → a n = 0) ∧ (n ∉ zeros → 0 < a n)) := by
  sorry

end OMA.S_oeis_a139394
