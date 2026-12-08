import OMAReductions.R_oeis_a225053_R1
import Mathlib

namespace OMA.Aux_a225053

lemma e_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
lemma e_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9

lemma ee_lo : (15 : ℝ) < Real.exp (Real.exp 1) := by
  have h1 : Real.exp (2.7182818283 : ℝ) < Real.exp (Real.exp 1) := Real.exp_lt_exp.2 e_lo
  have h2 : Real.exp (2.7182818283 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp 0.7182818283 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h3 : (1 : ℝ) + 0.7182818283 + 0.7182818283^2/2 + 0.7182818283^3/6 + 0.7182818283^4/24
      ≤ Real.exp 0.7182818283 := by
    have := Real.sum_le_exp_of_nonneg (x := (0.7182818283:ℝ)) (by norm_num) 5
    simpa [Finset.sum_range_succ, Nat.factorial] using this
  have h4 : (7.389 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith [e_lo]
  nlinarith

lemma ee_hi : Real.exp (Real.exp 1) < (16 : ℝ) := by
  have h1 : Real.exp (Real.exp 1) < Real.exp (2.7182818286 : ℝ) := Real.exp_lt_exp.2 e_hi
  have h2 : Real.exp (2.7182818286 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp 0.7182818286 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h5 : Real.exp 0.7182818286 = (Real.exp 0.0897852285750) ^ 8 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h6 : Real.exp 0.0897852285750 < 1 / (1 - 0.0897852285750) :=
    Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
  have h7 : Real.exp 0.0897852285750 < 1.1 := by
    refine h6.trans ?_; norm_num
  have h8 : (Real.exp 0.0897852285750) ^ 8 < 1.1 ^ 8 :=
    pow_lt_pow_left₀ h7 (Real.exp_pos _).le (by norm_num)
  have h9 : Real.exp 1 * Real.exp 1 < 7.3891 := by nlinarith [e_hi, Real.exp_pos 1]
  have h10 : (0:ℝ) < Real.exp 0.7182818286 := Real.exp_pos _
  rw [h5] at h2
  nlinarith [Real.exp_pos 1, Real.exp_pos 0.0897852285750]

end OMA.Aux_a225053

theorem OMA.solution : OMA.R_oeis_a225053_R1.H1 := by
  intro z
  have a := OMA.Aux_a225053.e_lo
  have b := OMA.Aux_a225053.e_hi
  have c := OMA.Aux_a225053.ee_lo
  have d := OMA.Aux_a225053.ee_hi
  simp only [OMA.S_oeis_a225053.tower]
  constructor
  · intro h
    have h1 : (2:ℝ) < z := by rw [← h]; simpa using (by linarith : (2:ℝ) < Real.exp 1)
    have h2 : (z:ℝ) < 3 := by rw [← h]; linarith
    have h1' : (2:ℤ) < z := by exact_mod_cast h1
    have h2' : z < (3:ℤ) := by exact_mod_cast h2
    omega
  · intro h
    have h1 : (15:ℝ) < z := by rw [← h]; simpa using c
    have h2 : (z:ℝ) < 16 := by rw [← h]; simpa using d
    have h1' : (15:ℤ) < z := by exact_mod_cast h1
    have h2' : z < (16:ℤ) := by exact_mod_cast h2
    omega
