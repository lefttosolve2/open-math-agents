import OMAStatements.S_mse_1972373
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1972373.main := by
  intro x y z _ _ _
  have six : ∀ a b : ℤ, (6 : ℤ) ∣ a ^ 3 * b - a * b ^ 3 := by
    intro a b
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 3 * b - a * b ^ 3) 6).1
    push_cast at this
    apply this
    generalize (a : ZMod 6) = p
    generalize (b : ZMod 6) = q
    revert p q
    decide
  have five : ((x : ZMod 5) ^ 3 * (y : ZMod 5) - (x : ZMod 5) * (y : ZMod 5) ^ 3 = 0 ∨ (y : ZMod 5) ^ 3 * (z : ZMod 5) - (y : ZMod 5) * (z : ZMod 5) ^ 3 = 0 ∨ (x : ZMod 5) ^ 3 * (z : ZMod 5) - (x : ZMod 5) * (z : ZMod 5) ^ 3 = 0) := by
    generalize (x : ZMod 5) = p
    generalize (y : ZMod 5) = q
    generalize (z : ZMod 5) = r
    revert p q r
    decide
  have cast5 : ∀ a b : ℤ, ((a : ZMod 5) ^ 3 * (b : ZMod 5) - (a : ZMod 5) * (b : ZMod 5) ^ 3 = 0) → (5 : ℤ) ∣ a ^ 3 * b - a * b ^ 3 := by
    intro a b h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 3 * b - a * b ^ 3) 5).1
    push_cast
    exact h
  have h6xy := six x y
  have h6yz := six y z
  have h6xz := six x z
  rcases five with h | h | h
  · left
    have h5 := cast5 x y h
    generalize x ^ 3 * y - x * y ^ 3 = t at h5 h6xy ⊢
    omega
  · right
    left
    have h5 := cast5 y z h
    generalize y ^ 3 * z - y * z ^ 3 = t at h5 h6yz ⊢
    omega
  · right
    right
    have h5 := cast5 x z h
    generalize x ^ 3 * z - x * z ^ 3 = t at h5 h6xz ⊢
    omega
