import OMAStatements.S_arxiv_1801_01878
import Mathlib
open PowerSeries

theorem OMA.Ipow_mod (m : ℤ) : Complex.I ^ m = Complex.I ^ (m % 4) := by
  have hm : m = m % 4 + 4 * (m / 4) := by omega
  conv_lhs => rw [hm]
  rw [zpow_add₀ Complex.I_ne_zero, zpow_mul]
  simp [Complex.I_pow_four]

theorem OMA.term (α : ℤ) (n k : ℕ) :
    Complex.I ^ (-α * (k : ℤ)) / 4 * (Complex.I ^ k) ^ n
      = (Complex.I ^ ((n : ℤ) - α)) ^ k / 4 := by
  rw [div_mul_eq_mul_div, ← pow_mul, ← zpow_natCast Complex.I (k * n), ← zpow_add₀ Complex.I_ne_zero,
    ← zpow_natCast (Complex.I ^ ((n : ℤ) - α)) k, ← zpow_mul]
  congr 2
  push_cast; ring

theorem OMA.csum (α : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range 4, Complex.I ^ (-α * (k : ℤ)) / 4 * (Complex.I ^ k) ^ n)
      = if (n : ℤ) ≡ α [ZMOD 4] then 1 else 0 := by
  simp only [OMA.term]
  rw [OMA.Ipow_mod]
  have hc : (n : ℤ) ≡ α [ZMOD 4] ↔ ((n : ℤ) - α) % 4 = 0 := by
    rw [Int.modEq_comm, Int.modEq_iff_dvd, Int.dvd_iff_emod_eq_zero]
  rw [if_congr hc rfl rfl]
  have h0 : 0 ≤ ((n : ℤ) - α) % 4 := Int.emod_nonneg _ (by norm_num)
  have h1 : ((n : ℤ) - α) % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
  generalize ((n : ℤ) - α) % 4 = r at h0 h1 ⊢
  interval_cases r <;> simp [Finset.sum_range_succ, pow_succ, Complex.ext_iff] <;> norm_num

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_01878.main := by
  intro R _ _ ψ α
  ext n
  simp only [map_sum, coeff_C_mul, coeff_rescale, coeff_mk]
  have : ∀ k ∈ Finset.range 4, algebraMap ℂ R (Complex.I ^ (-α * (k : ℤ)) / 4) *
      ((algebraMap ℂ R (Complex.I ^ k)) ^ n * coeff n ψ)
      = algebraMap ℂ R (Complex.I ^ (-α * (k : ℤ)) / 4 * (Complex.I ^ k) ^ n) * coeff n ψ := by
    intro k _
    simp only [map_mul, map_pow, mul_assoc]
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← map_sum, OMA.csum]
  split_ifs <;> simp
