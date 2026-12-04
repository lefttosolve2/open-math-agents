import OMAStatements.S_oeis_a218851
import Mathlib

namespace OMA.P_oeis_a218851
open OMA.S_oeis_a218851

noncomputable def g (x : ℝ) : ℝ := (x + Real.sin x / (2 * Real.sin (1 / 2))) * Real.log x

theorem seq_eq (n : ℕ) : sequence n = 2 * ⌊g n⌋ + 1 := rfl

theorem key_trig (x : ℝ) : Real.sin (x + 2) - Real.sin x = 2 * Real.sin 1 * Real.cos (x + 1) := by
  have h1 : Real.sin (x + 2) = Real.sin ((x + 1) + 1) := by ring_nf
  have h2 : Real.sin x = Real.sin ((x + 1) - 1) := by ring_nf
  rw [h1, h2, Real.sin_add, Real.sin_sub]; ring

theorem sin_one_eq : Real.sin 1 = 2 * Real.sin (1 / 2) * Real.cos (1 / 2) := by
  rw [← Real.sin_two_mul]; norm_num

theorem cos_half_le : Real.cos (1 / 2) ≤ 0.88 := by
  have := Real.cos_bound (x := 1 / 2) (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [abs_le] at this; norm_num at this; linarith [this.2]

theorem cos_half_nonneg : 0 ≤ Real.cos (1 / 2) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

theorem sin_half_ge : 0.47 ≤ Real.sin (1 / 2) := by
  have := Real.sin_bound (x := 1 / 2) (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [abs_le] at this; norm_num at this; linarith [this.1]

theorem diff_ge (x : ℝ) (hx : 2 ≤ x) : 0.24 * Real.log (x + 2) ≤ g (x + 2) - g x := by
  have hs := sin_half_ge
  have hsp : 0 < Real.sin (1 / 2) := by linarith
  have hc := cos_half_le
  have hc0 := cos_half_nonneg
  have hcos := Real.neg_one_le_cos (x + 1)
  have hsin := Real.neg_one_le_sin x
  have ht := key_trig x
  rw [sin_one_eq] at ht
  have hq : Real.sin (x + 2) / (2 * Real.sin (1 / 2)) =
      Real.sin x / (2 * Real.sin (1 / 2)) + 2 * Real.cos (1 / 2) * Real.cos (x + 1) := by
    field_simp
    linear_combination ht
  have hH : -1 / (2 * Real.sin (1 / 2)) ≤ Real.sin x / (2 * Real.sin (1 / 2)) :=
    div_le_div_of_nonneg_right hsin (by linarith)
  have hinv : 1 / (2 * Real.sin (1 / 2)) ≤ 1.07 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hH0 : 0 ≤ x + Real.sin x / (2 * Real.sin (1 / 2)) := by
    have : -1 / (2 * Real.sin (1 / 2)) = -(1 / (2 * Real.sin (1 / 2))) := by ring
    linarith
  have hL : Real.log x ≤ Real.log (x + 2) := Real.log_le_log (by linarith) (by linarith)
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hcc : -Real.cos (1 / 2) ≤ Real.cos (1 / 2) * Real.cos (x + 1) := by nlinarith
  unfold g
  rw [hq]
  have e : (x + 2 + (Real.sin x / (2 * Real.sin (1 / 2)) +
      2 * Real.cos (1 / 2) * Real.cos (x + 1))) * Real.log (x + 2) -
      (x + Real.sin x / (2 * Real.sin (1 / 2))) * Real.log x =
      (x + Real.sin x / (2 * Real.sin (1 / 2))) * (Real.log (x + 2) - Real.log x) +
      (2 + 2 * (Real.cos (1 / 2) * Real.cos (x + 1))) * Real.log (x + 2) := by ring
  rw [e]
  have h1 : 0 ≤ (x + Real.sin x / (2 * Real.sin (1 / 2))) * (Real.log (x + 2) - Real.log x) :=
    mul_nonneg hH0 (by linarith)
  have h2 : 0.24 * Real.log (x + 2) ≤
      (2 + 2 * (Real.cos (1 / 2) * Real.cos (x + 1))) * Real.log (x + 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

theorem log_big (x : ℝ) (hx : 500000 ≤ x) : 13 ≤ Real.log (x + 2) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h1 := Real.exp_one_lt_d9
  have h13 : Real.exp 13 = Real.exp 1 ^ 13 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 13 ≤ (2.7182818286 : ℝ) ^ 13 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 13
  rw [h13]
  norm_num at h2
  linarith

theorem smono : StrictMono (![1, 2] : Fin 2 → ℕ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

end OMA.P_oeis_a218851

open OMA.S_oeis_a218851 OMA.P_oeis_a218851 in
theorem OMA.solution : type_of% @OMA.S_oeis_a218851.main := by
  intro h
  have hinf := h 2 ![1, 2] (by norm_num) smono (by intro i; fin_cases i <;> simp)
  apply hinf
  apply (Set.finite_Iio 500000).subset
  rintro n ⟨hn1, hn⟩
  simp only [Set.mem_Iio]
  by_contra hge
  push Not at hge
  have e := hn 1
  simp only [Fin.val_one, Matrix.cons_val_one, Matrix.cons_val_zero] at e
  rw [seq_eq, seq_eq] at e
  have hfl : ⌊g ((n + (1 + 1) : ℕ) : ℝ)⌋ = ⌊g (n : ℝ)⌋ + 2 := by push_cast at e ⊢; omega
  have a1 := Int.floor_le (g (n : ℝ))
  have a2 := Int.lt_floor_add_one (g ((n + (1 + 1) : ℕ) : ℝ))
  rw [hfl] at a2
  push_cast at a2
  have hx : (500000 : ℝ) ≤ n := by exact_mod_cast hge
  have d := diff_ge (n : ℝ) (by linarith)
  have l := log_big (n : ℝ) hx
  linarith
