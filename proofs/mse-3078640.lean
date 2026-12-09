import OMAStatements.S_mse_3078640
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3078640.main := by
  intro a m n ha hm
  have hM : a ^ m ≡ 1 [MOD a ^ m - 1] := Nat.modEq_sub (Nat.one_le_pow _ _ (by omega))
  have h2 : a ^ n = (a ^ m) ^ (n / m) * a ^ (n % m) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have hc : a ^ n ≡ a ^ (n % m) [MOD a ^ m - 1] := by
    rw [h2]
    have h3 := (hM.pow (n / m)).mul_right (a ^ (n % m))
    rwa [one_pow, one_mul] at h3
  have h1n : 1 ≤ a ^ n := Nat.one_le_pow _ _ (by omega)
  have h1r : 1 ≤ a ^ (n % m) := Nat.one_le_pow _ _ (by omega)
  have hc' : a ^ n - 1 ≡ a ^ (n % m) - 1 [MOD a ^ m - 1] := by
    apply Nat.ModEq.add_right_cancel' 1
    rwa [Nat.sub_add_cancel h1n, Nat.sub_add_cancel h1r]
  have hlt : a ^ (n % m) < a ^ m := Nat.pow_lt_pow_right ha (Nat.mod_lt _ hm)
  unfold Nat.ModEq at hc'
  rw [hc', Nat.mod_eq_of_lt (by omega)]
