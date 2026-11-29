import OMAStatements.S_mo_219163
import Mathlib

open OMA.S_mo_219163

namespace OMA.P219163

lemma log_approx (q : ℝ) (hq : |1 - q| < 1) (n : ℕ) :
    |Real.log q + ∑ i ∈ Finset.range n, (1 - q) ^ (i + 1) / (i + 1)| ≤
      |1 - q| ^ (n + 1) / (1 - |1 - q|) := by
  have := Real.abs_log_sub_add_sum_range_le hq n
  have h2 : (1 : ℝ) - (1 - q) = q := by ring
  rw [h2] at this
  rwa [add_comm] at this

end OMA.P219163

theorem OMA.solution : type_of% @OMA.S_mo_219163.main := by
  have hpl := Real.pi_gt_d20
  have hpu := Real.pi_lt_d20
  have hl2 := Real.log_two_near_10
  rw [abs_le] at hl2
  set c : ℝ := ((2 : ℝ) / 3) ^ ((2 : ℝ) / 3) with hc
  have hc3 : c ^ 3 = 4 / 9 := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hcpos : 0 < c := by rw [hc]; positivity
  have hclo : (0.76314282836 : ℝ) < c := by
    by_contra h
    push Not at h
    have : c ^ 3 ≤ (0.76314282836 : ℝ) ^ 3 := pow_le_pow_left₀ hcpos.le h 3
    rw [hc3] at this
    norm_num at this
  have hchi : c < (0.76314282838 : ℝ) := by
    by_contra h
    push Not at h
    have : (0.76314282838 : ℝ) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    rw [hc3] at this
    norm_num at this
  have hlogl : Real.log (8 * (3.14159265358979323846 : ℝ)) ≤ Real.log (8 * Real.pi) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlogu : Real.log (8 * Real.pi) ≤ Real.log (8 * (3.14159265358979323847 : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have e1 : Real.log (8 * (3.14159265358979323846 : ℝ)) =
      5 * Real.log 2 + Real.log ((3.14159265358979323846 : ℝ) / 4) := by
    have h : (8 * (3.14159265358979323846 : ℝ)) = 2 ^ 5 * (3.14159265358979323846 / 4) := by norm_num
    rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have e2 : Real.log (8 * (3.14159265358979323847 : ℝ)) =
      5 * Real.log 2 + Real.log ((3.14159265358979323847 : ℝ) / 4) := by
    have h : (8 * (3.14159265358979323847 : ℝ)) = 2 ^ 5 * (3.14159265358979323847 / 4) := by norm_num
    rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have a1 := OMA.P219163.log_approx ((3.14159265358979323846 : ℝ) / 4) (by norm_num [abs_lt]) 16
  have a2 := OMA.P219163.log_approx ((3.14159265358979323847 : ℝ) / 4) (by norm_num [abs_lt]) 16
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at a1 a2
  rw [abs_le] at a1 a2
  norm_num at a1 a2
  have hv1 : Real.pi * (2 * c - 1 / 2) ≤ 3.14159265358979323847 * (2 * 0.76314282838 - 1 / 2) := by
    apply mul_le_mul hpu.le (by linarith) (by linarith) (by norm_num)
  have hv2 : 3.14159265358979323846 * (2 * 0.76314282836 - 1 / 2) ≤ Real.pi * (2 * c - 1 / 2) := by
    apply mul_le_mul hpl.le (by linarith) (by norm_num) (by linarith)
  rw [e1] at hlogl
  rw [e2] at hlogu
  have hL : 3.2 < Real.log (8 * Real.pi) := by
    norm_num at hl2 hlogl
    linarith [hl2.1, hl2.2, a1.1, a1.2]
  rw [abs_lt]
  norm_num at hl2 hv1 hv2 ⊢
  constructor <;> nlinarith [hl2.1, hl2.2, a1.1, a1.2, a2.1, a2.2]
