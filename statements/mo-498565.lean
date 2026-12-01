import Mathlib

/-!
Partial result. The question asks for the largest and the smallest number of ways
to extend a k x n Latin rectangle (entries 1..n, k < n) by one more row, and for
good estimates in general. This statement settles only the case k = 1: a row is a
permutation sigma of Fin n, an extending row is a permutation tau that differs from
sigma in every column, and the number of such tau is the derangement number of n
for every sigma. So for k = 1 the most and the least number of extensions coincide.

Source: https://mathoverflow.net/questions/498565
-/

namespace OMA.S_mo_498565

theorem main : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), Fintype.card {τ : Equiv.Perm (Fin n) // ∀ i, τ i ≠ σ i} = numDerangements n := by sorry

end OMA.S_mo_498565
