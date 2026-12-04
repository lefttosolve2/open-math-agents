import OMAStatements.S_mo_361276
import Mathlib

def OMA.E361276 (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | (k + 1) => c * (OMA.E361276 c k + 1)

theorem OMA.E361276_nonneg (c : ℝ) (hc : 0 ≤ c) (k : ℕ) : 0 ≤ OMA.E361276 c k := by
  induction k with
  | zero => simp [OMA.E361276]
  | succ k ih =>
    simp only [OMA.E361276]
    positivity

theorem OMA.iter361276 (a c : ℝ) (ha : 0 < a) (x : ℝ) (hx : 0 < x) (k : ℕ) :
    (fun y : ℝ => (y / a) ^ c)^[k] x = a ^ (-OMA.E361276 c k) * x ^ (c ^ k) := by
  induction k with
  | zero => simp [OMA.E361276]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [OMA.E361276]
    have h1 : a ^ (-OMA.E361276 c k) * x ^ (c ^ k) / a
        = a ^ (-OMA.E361276 c k - 1) * x ^ (c ^ k) := by
      rw [Real.rpow_sub_one ha.ne']
      ring
    rw [h1, Real.mul_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul ha.le, ← Real.rpow_mul hx.le]
    congr 2 <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_361276.main := by
  intro n hn
  have hcont : Continuous (fun t : ℝ => t ^ (n + 1) - t ^ n - 1) := by fun_prop
  have h1 : (fun t : ℝ => t ^ (n + 1) - t ^ n - 1) 1 ≤ 0 := by simp
  have h2 : 0 ≤ (fun t : ℝ => t ^ (n + 1) - t ^ n - 1) 2 := by
    have h : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    simp only [pow_succ]
    linarith
  obtain ⟨b, ⟨hb1, hb2⟩, hb⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont.continuousOn ⟨h1, h2⟩
  simp only at hb
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < 1 / b := by positivity
  have hE : 0 ≤ OMA.E361276 (1 / b) n := OMA.E361276_nonneg (1 / b) hc0.le n
  have hs0 : 0 < 1 + OMA.E361276 (1 / b) n := by linarith
  have ha0 : 0 < (1 / b) ^ (1 / (1 + OMA.E361276 (1 / b) n)) := Real.rpow_pos_of_pos hc0 _
  have has : ((1 / b) ^ (1 / (1 + OMA.E361276 (1 / b) n))) ^ (1 + OMA.E361276 (1 / b) n)
      = 1 / b := by
    rw [← Real.rpow_mul hc0.le, one_div_mul_cancel hs0.ne', Real.rpow_one]
  have hbc : b - 1 = (1 / b) ^ n := by
    have hbn : b ^ n * (b - 1) = 1 := by
      rw [pow_succ] at hb
      linarith
    rw [one_div_pow]
    field_simp
    linarith
  refine ⟨(1 / b) ^ (1 / (1 + OMA.E361276 (1 / b) n)), b, ha0, hb0, hb, ?_, ?_, ?_⟩
  · intro x hx
    rw [mul_div_cancel_left₀ _ ha0.ne', ← Real.rpow_mul hx.le, mul_one_div_cancel hb0.ne',
      Real.rpow_one]
  · intro y hy
    rw [← Real.rpow_mul (div_nonneg hy.le ha0.le), one_div_mul_cancel hb0.ne', Real.rpow_one,
      mul_div_cancel₀ _ ha0.ne']
  · intro x hx
    rw [OMA.iter361276 _ (1 / b) ha0 x hx n]
    have hd : HasDerivAt (fun t : ℝ => (1 / b) ^ (1 / (1 + OMA.E361276 (1 / b) n)) * t ^ b)
        ((1 / b) ^ (1 / (1 + OMA.E361276 (1 / b) n)) * (b * x ^ (b - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _
    convert hd using 1
    rw [hbc]
    have hneg : -OMA.E361276 (1 / b) n = 1 - (1 + OMA.E361276 (1 / b) n) := by ring
    rw [hneg, Real.rpow_sub ha0, Real.rpow_one, has]
    field_simp
