import Mathlib

namespace OMA.S_mo_65841

/-!
MathOverflow 65841: Homomorphism from ℤ̂ to ℤ
https://mathoverflow.net/questions/65841

Every additive group homomorphism from the profinite completion `ℤ̂` of `ℤ`
to `ℤ` (without any continuity assumption) is identically zero.
-/

def ZHat : AddSubgroup (∀ n : ℕ+, ZMod n) where
  carrier := {x | ∀ (m n : ℕ+) (h : (m : ℕ) ∣ (n : ℕ)),
    ZMod.castHom h (ZMod m) (x n) = x m}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := fun hx hy m n h => by rw [Pi.add_apply, map_add, hx m n h, hy m n h, Pi.add_apply]
  neg_mem' := fun hx m n h => by rw [Pi.neg_apply, map_neg, hx m n h, Pi.neg_apply]

theorem main :
    ∀ (φ : ZHat →+ ℤ), φ = 0 := by
  sorry

end OMA.S_mo_65841
