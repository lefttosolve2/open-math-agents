import Mathlib

/-!
# A nonzero homomorphism from a ring with identity into a ring without zero divisors sends 1 to an identity

The question (Hungerford): `f : R → S` is a ring homomorphism with `f(r) ≠ 0` for some `r`, `R` has an identity and `S` has no zero divisors; show that `f(1_R)` is an identity of `S`. Stated with `S` a possibly non-unital ring and `f` a homomorphism of non-unital rings: `f(1)·s = s` and `s·f(1) = s` for every `s ∈ S`. Here `e = f(1)` satisfies `e² = e` and `e ≠ 0`, and then `e(es − s) = 0` and `(se − s)e = 0`.

Source: https://math.stackexchange.com/questions/40784
-/

namespace OMA.S_mse_40784

theorem main : ∀ (R S : Type) [Ring R] [NonUnitalRing S] [NoZeroDivisors S] (f : R →ₙ+* S), (∃ r : R, f r ≠ 0) → ∀ s : S, f 1 * s = s ∧ s * f 1 = s := by
  sorry

end OMA.S_mse_40784
