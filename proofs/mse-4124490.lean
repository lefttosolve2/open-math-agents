import OMAStatements.S_mse_4124490
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4124490.main := by
  intro m n
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp
  push_cast
  have h3 : ∀ a : ZMod 6, a ^ 3 = a := by decide
  rw [sub_eq_zero]
  induction n with
  | zero => simp
  | succ k ih =>
    have e : (m : ZMod 6) ^ (2 * (k + 1) + 1) = (m : ZMod 6) ^ (2 * k + 1) * (m : ZMod 6) ^ 2 := by ring
    rw [e, ih]
    calc (m : ZMod 6) * (m : ZMod 6) ^ 2 = (m : ZMod 6) ^ 3 := by ring
      _ = (m : ZMod 6) := h3 _
