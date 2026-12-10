import Mathlib

namespace OMA.S_mo_21782

/-- Chinese Remainder Theorem for `ZMod`: if `m` and `n` are coprime natural numbers,
then `ZMod (m * n)` is ring-isomorphic to `ZMod m × ZMod n`. -/
theorem main :
    ∀ {m n : ℕ}, m.Coprime n → Nonempty (ZMod (m * n) ≃+* ZMod m × ZMod n) := by
  sorry

end OMA.S_mo_21782
