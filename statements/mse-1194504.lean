import Mathlib

/-!
# Every group with 3 elements is isomorphic to ℤ₃

The question: prove that any group with `3` elements is isomorphic to `ℤ₃`. Stated with `ℤ₃` written multiplicatively. Both groups have prime order `3`, so both are cyclic of order `3`, hence isomorphic.

Source: https://math.stackexchange.com/questions/1194504
-/

namespace OMA.S_mse_1194504

theorem main : ∀ (G : Type) [Group G], Nat.card G = 3 → Nonempty (G ≃* Multiplicative (ZMod 3)) := by
  sorry

end OMA.S_mse_1194504
