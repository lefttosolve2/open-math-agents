import OMAStatements.S_mo_424042
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424042.main := by
  intro n u v w hu hv hw hs
  have hsum : ∑ i, ((u i - v i) ^ 2 + (v i - w i) ^ 2 + (w i - u i) ^ 2) = 0 := by
    calc ∑ i, ((u i - v i) ^ 2 + (v i - w i) ^ 2 + (w i - u i) ^ 2)
        = ∑ i, (3 * ((u i) ^ 2 + (v i) ^ 2 + (w i) ^ 2) - (u i + v i + w i) ^ 2) := by
          apply Finset.sum_congr rfl; intro i _; ring
      _ = 3 * ((∑ i, (u i) ^ 2) + (∑ i, (v i) ^ 2) + (∑ i, (w i) ^ 2))
            - ∑ i, (u i + v i + w i) ^ 2 := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
            Finset.sum_add_distrib]
      _ = 0 := by rw [hu, hv, hw, hs]; norm_num
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hsum
  have each : ∀ i, u i = v i ∧ v i = w i := by
    intro i
    have := hz i (Finset.mem_univ i)
    have a1 : (u i - v i) ^ 2 = 0 := by nlinarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i), sq_nonneg (w i - u i)]
    have a2 : (v i - w i) ^ 2 = 0 := by nlinarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i), sq_nonneg (w i - u i)]
    constructor
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp a1; linarith
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp a2; linarith
  exact ⟨funext fun i => (each i).1, funext fun i => (each i).2⟩
