import OMAReductions.R_Erdos852_erdos_852_parts_ii_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos852_erdos_852_parts_ii_R2.H1 := by
  intro h ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (4 / ε)
  have hjpos : (0 : ℝ) < j := lt_trans (by positivity) hj
  have hj0 : (j : ℝ) ≠ 0 := hjpos.ne'
  have hj1 : 1 ≤ j := Nat.cast_pos.mp hjpos
  obtain ⟨X, hX⟩ := h j hj1
  rw [Filter.eventually_atTop]
  refine ⟨max (X : ℝ) 3, fun x hx n hn H hH => ?_⟩
  have hxX : (X : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hXm : X ≤ ⌈x⌉₊ := by exact_mod_cast hxX.trans (Nat.le_ceil x)
  have hnm : n < ⌈x⌉₊ := Nat.lt_ceil.mpr hn
  have hjH := hX ⌈x⌉₊ hXm n hnm H hH
  have hm0 : ⌈x⌉₊ ≠ 0 := (Nat.ceil_pos.mpr (by linarith)).ne'
  have hpow : 2 ^ Nat.log 2 ⌈x⌉₊ ≤ ⌈x⌉₊ := Nat.pow_log_le_self 2 hm0
  have hmx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hL : (Nat.log 2 ⌈x⌉₊ : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_pow, ← Real.log_mul two_ne_zero (by linarith)]
    apply Real.log_le_log (by positivity)
    calc ((2 : ℝ) ^ Nat.log 2 ⌈x⌉₊) ≤ (⌈x⌉₊ : ℝ) := by exact_mod_cast hpow
      _ ≤ 2 * x := by linarith
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog2' : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlogx : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hLnn : (0 : ℝ) ≤ Nat.log 2 ⌈x⌉₊ := Nat.cast_nonneg _
  have hL4 : (Nat.log 2 ⌈x⌉₊ : ℝ) ≤ 4 * Real.log x := by nlinarith
  have hjH' : (j : ℝ) * H ≤ Nat.log 2 ⌈x⌉₊ := by exact_mod_cast hjH
  have h4 : 4 < ε * j := by
    rw [div_lt_iff₀ hε] at hj; linarith
  have key : (j : ℝ) * H ≤ (ε * j) * Real.log x :=
    calc (j : ℝ) * H ≤ 4 * Real.log x := hjH'.trans hL4
      _ ≤ (ε * j) * Real.log x := mul_le_mul_of_nonneg_right h4.le (by linarith)
  have key' : (j : ℝ) * H ≤ j * (ε * Real.log x) := by linarith [key]
  exact le_of_mul_le_mul_left key' hjpos
