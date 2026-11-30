import OMAStatements.S_mo_210266
import Mathlib

namespace OMA.P210266
open OMA.S_mo_210266 PowerSeries
open scoped PowerSeries.WithPiTopology

theorem coeff_pow_lt (g : PowerSeries ℚ) (hg : constantCoeff g = 0) (k m : ℕ) (h : m < k) :
    coeff m (g ^ k) = 0 := by
  have hX : (X : PowerSeries ℚ) ∣ g := X_dvd_iff.mpr hg
  have := pow_dvd_pow_of_dvd hX k
  exact X_pow_dvd_iff.mp this m h

theorem coeff_term (f g : PowerSeries ℚ) (hg : constantCoeff g = 0) (n j : ℕ) :
    coeff n (C (coeff (j+1) f / (j+1).factorial) *
        (X^j * ((derivative ℚ)^[j]) (g^(j+1)))) =
      if j < n then coeff (j+1) f * (n.choose j : ℚ) / (j+1 : ℚ) * coeff n (g^(j+1)) else 0 := by
  rw [coeff_C_mul, coeff_X_pow_mul']
  by_cases hjn : j < n
  · rw [if_pos hjn.le, if_pos hjn]
    have := coeff_iterate_derivative (g ^ (j+1)) j (n - j)
    have h2 : n - j + j = n := by omega
    rw [this, h2, Nat.ascFactorial_eq_factorial_mul_choose, h2]
    push_cast
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  · rw [if_neg hjn]
    by_cases h : j = n
    · subst h
      simp
      right
      rw [constantCoeff_iterate_derivative, coeff_pow_lt g hg (j+1) j (by omega), mul_zero]
    · rw [if_neg (by omega)]; simp

end OMA.P210266

theorem OMA.solution : type_of% @OMA.S_mo_210266.main := by
  intro f g hg
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  have hsum : HasSum (fun j : ℕ => PowerSeries.coeff n
    (PowerSeries.C (PowerSeries.coeff (j+1) f / (j+1).factorial) *
      (PowerSeries.X^j * ((PowerSeries.derivative ℚ)^[j]) (g^(j+1)))))
    (∑ j ∈ Finset.range n, PowerSeries.coeff n
    (PowerSeries.C (PowerSeries.coeff (j+1) f / (j+1).factorial) *
      (PowerSeries.X^j * ((PowerSeries.derivative ℚ)^[j]) (g^(j+1))))) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    rw [OMA.P210266.coeff_term f g hg, if_neg]
    simpa using hj
  have hval : PowerSeries.coeff n (OMA.S_mo_210266.krewerasOGF f g - PowerSeries.C (PowerSeries.coeff 0 f)) =
      ∑ j ∈ Finset.range n, PowerSeries.coeff n
    (PowerSeries.C (PowerSeries.coeff (j+1) f / (j+1).factorial) *
      (PowerSeries.X^j * ((PowerSeries.derivative ℚ)^[j]) (g^(j+1)))) := by
    simp only [OMA.P210266.coeff_term f g hg]
    simp [OMA.S_mo_210266.krewerasOGF]
    apply Finset.sum_congr rfl
    intro x hx
    rw [if_pos (Finset.mem_range.mp hx)]
  rw [hval]
  exact hsum
