import OMAStatements.S_mo_424042
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424042.main := by
  intro n u v w hu hv hw hsum
  have hzero :
      ∑ i : Fin n, ((u i - v i) ^ 2 + (v i - w i) ^ 2 + (w i - u i) ^ 2) = 0 := by
    have hident :
        ∀ i : Fin n,
          (u i - v i) ^ 2 + (v i - w i) ^ 2 + (w i - u i) ^ 2 =
            3 * (u i ^ 2 + v i ^ 2 + w i ^ 2) - (u i + v i + w i) ^ 2 := by
      intro i; ring
    simp_rw [hident, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hu, hv, hw, hsum]
    norm_num
  have hterm :
      ∀ i : Fin n, (u i - v i) ^ 2 + (v i - w i) ^ 2 + (w i - u i) ^ 2 = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).mp hzero i (Finset.mem_univ i)
  constructor
  · funext i
    have hi := hterm i
    have h1 : (u i - v i) ^ 2 = 0 := by nlinarith [sq_nonneg (v i - w i), sq_nonneg (w i - u i)]
    nlinarith [sq_nonneg (u i - v i)]
  · funext i
    have hi := hterm i
    have h1 : (v i - w i) ^ 2 = 0 := by nlinarith [sq_nonneg (u i - v i), sq_nonneg (w i - u i)]
    nlinarith [sq_nonneg (v i - w i)]
