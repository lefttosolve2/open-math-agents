import OMAStatements.S_mo_282457
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282457.main := by
  intro a b c r p hp ha hp6 hdisc
  have : Fact p.Prime := ⟨hp⟩
  have key : ∀ z : ℤ, (p : ℤ) ∣ z ↔ ((z : ZMod p) = 0) := fun z =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd z p).symm
  have h6 : ((6 * a : ℤ) : ZMod p) ≠ 0 := fun h => hp6 ((key _).2 h)
  push_cast at h6
  have h2a : (2 : ZMod p) * a ≠ 0 := by
    intro h
    apply h6
    rw [show (6 : ZMod p) * a = 3 * (2 * a) by ring, h, mul_zero]
  have hA : (a : ZMod p) ≠ 0 := by
    intro h; apply h2a; rw [h, mul_zero]
  have hd := (key _).1 hdisc
  push_cast at hd
  set N : ZMod p := -((a : ZMod p) * r + b) / (2 * a) with hN
  have h2 : (2 : ZMod p) ≠ 0 := left_ne_zero_of_mul h2a
  have h2AN : 2 * (a : ZMod p) * N = -((a : ZMod p) * r + b) := by
    rw [hN]; field_simp
  have hX : (a : ZMod p) * N ^ 2 + b * N + c = 0 := by
    have h4 : 4 * (a : ZMod p) * ((a : ZMod p) * N ^ 2 + b * N + c) = 0 := by
      linear_combination hd + (2 * (a : ZMod p) * N - ((a : ZMod p) * r + b) + 2 * b) * h2AN
    have h4a : 4 * (a : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) * a = 2 * (2 * a) by ring]; exact mul_ne_zero h2 h2a
    rcases mul_eq_zero.1 h4 with h | h
    · exact absurd h h4a
    · exact h
  refine ⟨(N.val : ℤ), ?_, ?_⟩
  · rw [key]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hX
  · rw [key]
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination hX + (r : ZMod p) * h2AN
