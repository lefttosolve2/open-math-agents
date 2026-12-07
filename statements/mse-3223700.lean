import Mathlib

/-!
# If a has prime order p, then a^m = e or a^m has order p

The question (Arnold, Abel's Theorem in Problems and Solutions): if an element `a` of a group has prime order `p`, then either `a^m = e` or `a^m` has order `p`. `m` is any integer. `(a^m)^p = (a^p)^m = e`, so the order of `a^m` divides `p` and is `1` or `p`.

Source: https://math.stackexchange.com/questions/3223700
-/

namespace OMA.S_mse_3223700

theorem main : ∀ (G : Type*) [Group G] (a : G) (p : ℕ), p.Prime → orderOf a = p → ∀ m : ℤ, a ^ m = 1 ∨ orderOf (a ^ m) = p := by
  sorry

end OMA.S_mse_3223700
