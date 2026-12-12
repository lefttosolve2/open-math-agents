import OMAStatements.S_mse_2112666
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2112666.main := by
  intro a
  have h7 : a ^ 61 ≡ a [MOD 7] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have key : ∀ b : ZMod 7, b ^ 61 = b := by decide
    exact key _
  have h11 : a ^ 61 ≡ a [MOD 11] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have key : ∀ b : ZMod 11, b ^ 61 = b := by decide
    exact key _
  have h13 : a ^ 61 ≡ a [MOD 13] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have key : ∀ b : ZMod 13, b ^ 61 = b := by decide
    exact key _
  have h77 := (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 7 11)).mp ⟨h7, h11⟩
  have h1001 := (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime (7 * 11) 13)).mp ⟨h77, h13⟩
  exact h1001
