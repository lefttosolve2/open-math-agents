import OMAStatements.S_mo_400612
import Mathlib

/-!
# Finite verification of `(2^n - 1) ∤ (3^m - 1)` for `2 ≤ n ≤ 25` and `1 ≤ m ≤ n` (MathOverflow 400612)

Uses fast modular exponentiation modulo `2^n - 1` (proved equivalent to `3^m % (2^n - 1)`)
to rule out `m ≤ n` across `2 ≤ n ≤ 25` by pure kernel `rfl`.
-/

private def modPow (b e m : ℕ) : ℕ :=
  match e with
  | 0 => 1 % m
  | e + 1 => (b * modPow b e m) % m

private lemma modPow_eq (b e m : ℕ) : modPow b e m = b ^ e % m := by
  induction e with
  | zero => simp [modPow]
  | succ e ih =>
    rw [modPow, ih, pow_succ', Nat.mul_mod_mod]

private def checkN (n : ℕ) : Bool :=
  (List.range (n + 1)).all fun m =>
    if m < 1 then true else modPow 3 m (2 ^ n - 1) != 1

private def checkRange : Bool :=
  (List.range 26).all fun n =>
    if n < 2 then true else checkN n

private lemma checkRange_eq : checkRange = true := rfl

theorem OMA.solution : type_of% @OMA.S_mo_400612.main := by
  intro n m hn2 hn25 hm1 hdvd
  by_contra! hle
  have hc := checkRange_eq
  simp only [checkRange, List.all_eq_true, List.mem_range] at hc
  have hcn := hc n (by omega)
  simp only [if_neg (by omega : ¬ n < 2), checkN, List.all_eq_true, List.mem_range] at hcn
  have hcm := hcn m (by omega)
  simp only [if_neg (by omega : ¬ m < 1), bne_iff_ne, ne_eq] at hcm
  rw [modPow_eq] at hcm
  have hgt1 : 1 < 2 ^ n - 1 := by
    have : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn2
    omega
  have h3pos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
  obtain ⟨q, hq⟩ := hdvd
  have h3eq : 3 ^ m = (2 ^ n - 1) * q + 1 := by omega
  have hmod1 : 3 ^ m % (2 ^ n - 1) = 1 := by
    rw [h3eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hgt1]
  exact hcm hmod1
