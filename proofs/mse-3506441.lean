import OMAStatements.S_mse_3506441
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3506441.main := by
  intro n
  have h : 10 ^ (18 * n + 12) ≡ 7 [MOD 57] := by
    rw [pow_add, pow_mul]
    have h1 : (10 ^ 18) ^ n ≡ 1 ^ n [MOD 57] := Nat.ModEq.pow n (by norm_num [Nat.ModEq])
    rw [one_pow] at h1
    have h2 : 10 ^ 12 ≡ 7 [MOD 57] := by norm_num [Nat.ModEq]
    have h3 := h1.mul h2
    rwa [one_mul] at h3
  unfold Nat.ModEq at h
  generalize 10 ^ (18 * n + 12) = X at h ⊢
  omega
