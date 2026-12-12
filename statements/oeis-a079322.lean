import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Prime.Defs

/-!
# A079322: Composite numbers of the form 1^1 * 2^2 * ... * n^n + 11.

Source: https://oeis.org/A079322
Credit: @eltociear

The entry asks whether adding 11 to the product gives a composite number for
every positive n. The first index is 1, where the product is 1 and the term is 12.
The conjecture about adding 1 for n > 3 is separately listed in A079321.
-/

namespace OMA.S_oeis_a079322

theorem main : ∀ n : ℕ, 1 ≤ n →
    ¬ Nat.Prime ((Finset.prod (Finset.Icc 1 n) (fun k : ℕ => k ^ k)) + 11) := by
  sorry

end OMA.S_oeis_a079322
