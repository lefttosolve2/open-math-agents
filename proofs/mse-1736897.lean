import OMAStatements.S_mse_1736897
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1736897.main := by
  intro n k _ hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e : 12 * (j + 1) - 6 = 6 + 12 * j := by omega
  rw [e, pow_add, pow_mul]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 36).mp
  push_cast
  have key : ∀ a : ZMod 36, a ^ 6 * a ^ 12 = a ^ 6 := by decide
  have hall : ∀ a : ZMod 36, ∀ i : ℕ, a ^ 6 * (a ^ 12) ^ i = a ^ 6 := by
    intro a i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ (a ^ 12) i, ← mul_assoc, ih, key]
  rw [hall, sub_self]
