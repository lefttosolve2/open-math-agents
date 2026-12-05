import OMAStatements.S_mo_282457
import Mathlib
open OMA.S_mo_282457
namespace OMAAux_S_mo_282457

theorem main_aux :
    ∀ (a b c r : ℤ) (p : ℕ), p.Prime → a ≠ 0 → ¬ (p : ℤ) ∣ 6 * a →
      (p : ℤ) ∣ a ^ 2 * r ^ 2 - (b ^ 2 - 4 * a * c) →
        ∃ n : ℤ, (p : ℤ) ∣ a * n ^ 2 + b * n + c ∧
          (p : ℤ) ∣ a * (n + r) ^ 2 + b * (n + r) + c  := by
  intro a b c r p hp ha h6 hD
  haveI : Fact p.Prime := ⟨hp⟩
  have z : ∀ m : ℤ, ((m : ZMod p) = 0 ↔ (p : ℤ) ∣ m) := fun m => ZMod.intCast_zmod_eq_zero_iff_dvd m p
  have h2a : (2 * (a : ZMod p)) ≠ 0 := by
    intro h
    have h' : ((2 * a : ℤ) : ZMod p) = 0 := by push_cast; exact h
    rw [z] at h'
    apply h6
    have : (6 : ℤ) * a = 3 * (2 * a) := by ring
    rw [this]
    exact h'.mul_left 3
  have D : (a : ZMod p) ^ 2 * r ^ 2 - (b ^ 2 - 4 * a * c) = 0 := by
    have := (z _).mpr hD
    push_cast at this
    exact this
  have two : (2 : ZMod p) ≠ 0 := left_ne_zero_of_mul h2a
  have a0 : (a : ZMod p) ≠ 0 := right_ne_zero_of_mul h2a
  have four : (4 : ZMod p) * a ≠ 0 := by
    have : (4 : ZMod p) * a = 2 * (2 * a) := by ring
    rw [this]
    exact mul_ne_zero two h2a
  set x : ZMod p := (-(b : ZMod p) - a * r) / (2 * a) with hx
  have hx' : 2 * (a : ZMod p) * x = -b - a * r := by
    rw [hx, mul_div_cancel₀ _ h2a]
  refine ⟨(x.val : ℤ), ?_, ?_⟩
  · rw [← z]
    push_cast
    rw [ZMod.natCast_zmod_val]
    refine (mul_eq_zero.mp (?_ : 4 * (a : ZMod p) * _ = 0)).resolve_left four
    linear_combination (2 * (a : ZMod p) * x + b - a * r) * hx' + D
  · rw [← z]
    push_cast
    rw [ZMod.natCast_zmod_val]
    refine (mul_eq_zero.mp (?_ : 4 * (a : ZMod p) * _ = 0)).resolve_left four
    linear_combination (2 * (a : ZMod p) * x + b + 3 * a * r) * hx' + D
end OMAAux_S_mo_282457

theorem OMA.solution : type_of% @OMA.S_mo_282457.main := by exact @OMAAux_S_mo_282457.main_aux
