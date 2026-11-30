import OMAStatements.S_mo_272122
import Mathlib

open OMA.S_mo_272122

theorem OMA.solution : type_of% @OMA.S_mo_272122.main := by
  intro r ε μ hr hε
  have hrm : 0 < r ^ μ := Real.rpow_pos_of_pos hr μ
  have h1 : Real.log r ≤ r ^ ε / ε := Real.log_le_rpow_div hr.le hε
  have h2 : -Real.log r ≤ r ^ (-ε) / ε := by
    have := Real.log_le_rpow_div (inv_pos.mpr hr).le hε
    rwa [Real.log_inv, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le] at this
  have hp1 : 0 ≤ r ^ ε := (Real.rpow_pos_of_pos hr ε).le
  have hp2 : 0 ≤ r ^ (-ε) := (Real.rpow_pos_of_pos hr (-ε)).le
  have habs : |Real.log r| ≤ (r ^ ε + r ^ (-ε)) / ε := by
    rw [add_div]
    have : 0 ≤ r ^ ε / ε := div_nonneg hp1 hε.le
    have : 0 ≤ r ^ (-ε) / ε := div_nonneg hp2 hε.le
    rcases abs_cases (Real.log r) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  rw [div_le_div_iff₀ hrm (mul_pos hε hrm)]
  have := mul_le_mul_of_nonneg_right habs (mul_pos hε hrm).le
  calc |Real.log r| * (ε * r ^ μ) ≤ (r ^ ε + r ^ (-ε)) / ε * (ε * r ^ μ) := this
    _ = (r ^ ε + r ^ (-ε)) * r ^ μ := by field_simp
