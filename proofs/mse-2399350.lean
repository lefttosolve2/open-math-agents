import OMAStatements.S_mse_2399350
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2399350.main := by
  intro r hr
  constructor
  · rintro ⟨n, hn⟩
    have h1 : r ^ 2 + 1 = n * r := by
      rw [← hn, add_mul, one_div, inv_mul_cancel₀ hr]
      ring
    have hm : r * r.den = r.num := Rat.mul_den_eq_num r
    have h2 : (r.num : ℚ) ^ 2 + (r.den : ℚ) ^ 2 = n * r.num * r.den := by
      rw [← hm]
      linear_combination (r.den : ℚ) ^ 2 * h1
    have h3 : r.num ^ 2 + (r.den : ℤ) ^ 2 = n * r.num * r.den := by exact_mod_cast h2
    have hcop : IsCoprime r.num (r.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr r.reduced
    have hd1 : (r.den : ℤ) = 1 := by
      have hdv : (r.den : ℤ) ∣ r.num ^ 2 := ⟨n * r.num - r.den, by linear_combination h3⟩
      have hu := (hcop.symm.pow_right (n := 2)).isUnit_of_dvd' dvd_rfl hdv
      rcases Int.isUnit_iff.mp hu with h | h
      · exact h
      · have := r.den_pos
        omega
    have hn1 : r.num = 1 ∨ r.num = -1 := by
      have hdv : r.num ∣ 1 := ⟨n - r.num, by rw [hd1] at h3; linear_combination h3⟩
      exact Int.isUnit_iff.mp (isUnit_of_dvd_one hdv)
    have hdq : (r.den : ℚ) = 1 := by exact_mod_cast hd1
    have hr' : r = r.num / r.den := (Rat.num_div_den r).symm
    rcases hn1 with h | h
    · left
      rw [hr', hdq, h]
      norm_num
    · right
      rw [hr', hdq, h]
      norm_num
  · rintro (rfl | rfl)
    · exact ⟨2, by norm_num⟩
    · exact ⟨-2, by norm_num⟩
