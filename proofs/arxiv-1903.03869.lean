import OMAStatements.S_arxiv_1903_03869
import Mathlib

lemma OMA.aux_filter (m : ℕ) :
    (1 + Complex.I ^ m + Complex.I ^ (2 * m) + Complex.I ^ (3 * m) : ℂ) =
      if m % 4 = 0 then 4 else 0 := by
  have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have hm : Complex.I ^ m = Complex.I ^ (m % 4) := by
    conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, h4, one_pow, one_mul]
  rw [mul_comm 2 m, mul_comm 3 m, pow_mul, pow_mul, hm]
  have hlt : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases (m % 4)
  · norm_num
  · simp [pow_succ, Complex.I_mul_I]
  · simp [pow_succ, Complex.I_mul_I]
  · simp [pow_succ, Complex.I_mul_I]

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03869.main := by
  intro f r
  ext n
  have hs0 : 0 ≤ r % 4 := Int.emod_nonneg _ (by norm_num)
  have hs : ((r % 4).toNat : ℤ) = r % 4 := Int.toNat_of_nonneg hs0
  generalize (r % 4).toNat = s at hs
  simp only [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have key := OMA.aux_filter (s + n)
  have hiff : ((n : ℤ) + r) % 4 = 0 ↔ (s + n) % 4 = 0 := by omega
  have hL : Complex.I ^ (0 * s) / 4 * ((Complex.I ^ 0) ^ n * (PowerSeries.coeff n) f) +
      Complex.I ^ (1 * s) / 4 * ((Complex.I ^ 1) ^ n * (PowerSeries.coeff n) f) +
      Complex.I ^ (2 * s) / 4 * ((Complex.I ^ 2) ^ n * (PowerSeries.coeff n) f) +
      Complex.I ^ (3 * s) / 4 * ((Complex.I ^ 3) ^ n * (PowerSeries.coeff n) f) =
      (PowerSeries.coeff n) f / 4 *
        (1 + Complex.I ^ (s + n) + Complex.I ^ (2 * (s + n)) + Complex.I ^ (3 * (s + n))) := by
    ring
  rw [hL, key]
  by_cases h : (s + n) % 4 = 0
  · rw [if_pos h, if_pos (hiff.mpr h)]
    ring
  · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]
    ring
