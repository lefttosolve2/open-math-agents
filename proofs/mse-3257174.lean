import OMAStatements.S_mse_3257174
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3257174.main := by
  intro a b c
  have h : (6 : ℤ) ∣ (a ^ 3 + b ^ 3 + c ^ 3) - (a + b + c) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp
    push_cast
    have key : ∀ x y z : ZMod 6, x ^ 3 + y ^ 3 + z ^ 3 - (x + y + z) = 0 := by decide
    exact key _ _ _
  constructor
  · intro h1
    have h2 := dvd_add h h1
    rwa [sub_add_cancel] at h2
  · intro h1
    have h2 := dvd_sub h1 h
    rwa [sub_sub_cancel] at h2
