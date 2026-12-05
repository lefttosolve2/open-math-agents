import OMAStatements.S_mse_339122
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_339122.main := by
  intro a n ha hn
  have hpow : ∀ k : ℕ, 1 ≤ k → 2 ≤ a ^ k := fun k hk =>
    calc 2 ≤ a := ha
      _ = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ k := Nat.pow_le_pow_right (by omega) hk
  have h2 := hpow n hn
  set m := a ^ n - 1 with hm
  have hx : ((a : ZMod m)) ^ n = 1 := by
    rw [← Nat.cast_pow, show a ^ n = m + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  have hu : IsUnit (a : ZMod m) := IsUnit.of_pow_eq_one hx (by omega)
  have hφ : ((a : ZMod m)) ^ Nat.totient m = 1 := by
    have h1 := congrArg Units.val (ZMod.pow_totient hu.unit)
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at h1
    exact h1
  have hord : orderOf (a : ZMod m) = n := by
    rw [orderOf_eq_iff (by omega)]
    refine ⟨hx, fun k hkn hk0 hk1 => ?_⟩
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at hk1
    have hak := hpow k hk0
    have hsplit : a ^ n = a ^ k * a ^ (n - k) := by
      rw [← pow_add]
      congr 1
      omega
    have hnk := hpow (n - k) (by omega)
    have hlt : a ^ k + 2 ≤ a ^ n := by nlinarith
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hk1
    omega
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one hφ
