import OMAStatements.S_mse_2659991
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2659991.main := by
  intro n x h1 h3 h5
  have hP : ∀ y : ℤ, (5040 : ℤ) ∣ y ^ 7 - 14 * y ^ 5 + 49 * y ^ 3 - 36 * y := by
    intro y
    have d16 : (16 : ℤ) ∣ y ^ 7 - 14 * y ^ 5 + 49 * y ^ 3 - 36 * y := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mp
      push_cast
      generalize (y : ZMod 16) = r
      revert r
      decide
    have d9 : (9 : ℤ) ∣ y ^ 7 - 14 * y ^ 5 + 49 * y ^ 3 - 36 * y := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
      push_cast
      generalize (y : ZMod 9) = r
      revert r
      decide
    have d5 : (5 : ℤ) ∣ y ^ 7 - 14 * y ^ 5 + 49 * y ^ 3 - 36 * y := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      generalize (y : ZMod 5) = r
      revert r
      decide
    have d7 : (7 : ℤ) ∣ y ^ 7 - 14 * y ^ 5 + 49 * y ^ 3 - 36 * y := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
      push_cast
      generalize (y : ZMod 7) = r
      revert r
      decide
    omega
  have key : ∑ i, x i ^ 7 = ∑ i, (x i ^ 7 - 14 * x i ^ 5 + 49 * x i ^ 3 - 36 * x i)
      + 14 * ∑ i, x i ^ 5 - 49 * ∑ i, x i ^ 3 + 36 * ∑ i, x i := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [key]
  exact dvd_add (dvd_sub (dvd_add (Finset.dvd_sum fun i _ => hP (x i)) (dvd_mul_of_dvd_right h5 _))
    (dvd_mul_of_dvd_right h3 _)) (dvd_mul_of_dvd_right h1 _)
