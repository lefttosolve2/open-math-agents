import OMAStatements.S_oeis_a280580
import Mathlib

namespace OMA.S_oeis_a280580

open PowerSeries

noncomputable def Bt : PowerSeries ℚ :=
  PowerSeries.mk fun m => (-1 : ℚ) ^ m / (((m).factorial : ℚ) * ((m + 1).factorial : ℚ))

noncomputable def Ct : PowerSeries ℚ :=
  PowerSeries.mk fun m => 1 / (((m).factorial : ℚ) * ((m + 1).factorial : ℚ))

lemma Bt_const : constantCoeff Bt = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [Bt]

lemma inv_expand : (besselJ1Div)⁻¹ = expand 2 (by norm_num) (Bt⁻¹) := by
  rw [show besselJ1Div = expand 2 (by norm_num) Bt by
    ext i; simp [besselJ1Div, Bt, coeff_expand, even_iff_two_dvd], eq_comm, PowerSeries.eq_inv_iff_mul_eq_one]
  · rw [← map_mul, PowerSeries.inv_mul_cancel _ (by rw [Bt_const]; norm_num), map_one]
  · rw [constantCoeff_expand, Bt_const]; norm_num

lemma term_eq (n k : ℕ) (hk : k ≤ n) :
    T n k * A238390 k = ((2 * n).factorial : ℚ) * coeff k (Bt⁻¹) *
      (1 / (((n - k).factorial : ℚ) * ((n - k + 1).factorial : ℚ))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  have e1 : 2 * (k + m) - 2 * k = 2 * m := by omega
  have e2 : k + m - k = m := by omega
  rw [A238390, inv_expand, coeff_expand_mul, T, e1, e2]
  push_cast
  rw [Nat.cast_choose ℚ (by omega), Nat.cast_choose ℚ (by omega), e1,
    show 2*m-m=m by omega, Nat.factorial_succ]
  push_cast
  rw [show ((k : ℚ) + m + 1 - k) = m + 1 by ring]
  field_simp

end OMA.S_oeis_a280580

open OMA.S_oeis_a280580 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a280580.main := by
  intro n
  have hprod : rescale (-1 : ℚ) (Bt⁻¹) * Ct = 1 := by
    rw [show Ct = rescale (-1 : ℚ) Bt by ext m; simp [Bt, Ct, ← mul_div_assoc, ← pow_add, ← two_mul, pow_mul],
      ← map_mul, PowerSeries.inv_mul_cancel _ (by rw [Bt_const]; norm_num), map_one]
  have hc := congrArg (coeff n) hprod
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one] at hc
  have : ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * T n k * A238390 k =
      ((2 * n).factorial : ℚ) * ∑ k ∈ Finset.range n.succ,
        (coeff k (rescale (-1 : ℚ) (Bt⁻¹)) * coeff (n - k) Ct) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mul_assoc, term_eq n k (by grind), coeff_rescale]
    simp only [Ct, coeff_mk]
    ring
  rw [this, hc]
  by_cases hn : n = 0 <;> simp [hn]
