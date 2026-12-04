import OMAStatements.S_mo_277864
import Mathlib

namespace OMA.X_mo_277864

private theorem norm_exp_double_sub (t : ℝ) :
    ‖Complex.exp (2 * (t : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin t| := by
  let z := (t : ℂ) * Complex.I
  have hz : ‖Complex.exp z‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hprod : Complex.exp z * (Complex.exp z - Complex.exp (-z)) =
      Complex.exp (2 * (t : ℂ) * Complex.I) - 1 := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    congr 1
    congr 1
    dsimp [z]
    ring
  have hdiff : Complex.exp z - Complex.exp (-z) = (2 : ℂ) * (Real.sin t : ℂ) * Complex.I := by
    rw [show -z = (-(t : ℂ)) * Complex.I by simp [z]]
    change Complex.exp ((t : ℂ) * Complex.I) - Complex.exp (-(t : ℂ) * Complex.I) = _
    simp only [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
  rw [← hprod, norm_mul, hz, one_mul, hdiff, norm_mul, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real]
  norm_num

end OMA.X_mo_277864

open OMA.X_mo_277864

theorem OMA.solution : type_of% @OMA.S_mo_277864.main := by
  intro n k ℓ hk hkn
  let t : ℝ := Real.pi * k / n
  have hn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hknR : (k : ℝ) < n := by exact_mod_cast hkn
  have ht : 0 < t := by dsimp [t]; positivity
  have htπ : t < Real.pi := by
    apply (div_lt_iff₀ hn).mpr
    exact mul_lt_mul_of_pos_left hknR Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi ht htπ
  let z : ℂ := Complex.exp (2 * (t : ℂ) * Complex.I)
  have hz : z ≠ 1 := by
    intro he
    have h := norm_exp_double_sub t
    change ‖z - 1‖ = _ at h
    rw [he, sub_self, norm_zero, abs_of_pos hs] at h
    linarith
  have hbase : Complex.exp (2 * Real.pi * Complex.I / n) ^ k = z := by
    rw [← Complex.exp_nat_mul]
    unfold z t
    push_cast
    ring_nf
  have hpower : z ^ ℓ = Complex.exp (2 * ((t * ℓ : ℝ) : ℂ) * Complex.I) := by
    unfold z
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  simp_rw [Nat.mul_comm _ k, pow_mul, hbase]
  rw [geom_sum_eq hz, norm_div, hpower, norm_exp_double_sub, norm_exp_double_sub]
  rw [show t * ℓ = Real.pi * ℓ * k / n by dsimp [t]; ring]
  rw [abs_of_pos hs]
  have hratio (a b : ℝ) (hb : b ≠ 0) : (2 * |a| / (2 * b)) ^ 2 = (a / b) ^ 2 := by
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), div_pow, div_pow, sq_abs]
  exact hratio _ _ hs.ne'
