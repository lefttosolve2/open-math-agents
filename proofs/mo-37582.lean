import OMAStatements.S_mo_37582
import Mathlib

open OMA.S_mo_37582

theorem OMA.P37582.key : ∀ n ∈ Finset.range 61, Even n → ∀ j ∈ Finset.range (n + 1),
    s n (v n j) * Cmax n < v n j * 2 ^ n := by
  decide +kernel

theorem OMA.P37582.cpos (n : ℕ) : 0 < Cmax n := by
  have hmem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have h1 := Finset.le_sup (f := v n) hmem
  have h2 : v n 0 = 1 := by
    simp only [v, Nat.factorial_zero, one_mul, Nat.sub_zero]
    exact Nat.div_self (Nat.factorial_pos n)
  unfold Cmax
  omega

theorem OMA.solution : type_of% @OMA.S_mo_37582.main := by
  intro n hn he j hj
  have hC : (0 : ℚ) < (Cmax n : ℚ) := by exact_mod_cast OMA.P37582.cpos n
  have hk := OMA.P37582.key n hn he j hj
  rw [div_mul_eq_mul_div, lt_div_iff₀ hC]
  exact_mod_cast hk
