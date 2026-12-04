import OMAStatements.S_mo_424042
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424042.main := by
  intro n u v w hu hv hw hs
  have key : ∑ i, ((u i - v i)^2 + (v i - w i)^2 + (u i - w i)^2) = 0 := by
    have h : ∑ i, ((u i - v i)^2 + (v i - w i)^2 + (u i - w i)^2)
        = 3 * (∑ i, (u i)^2 + ∑ i, (v i)^2 + ∑ i, (w i)^2)
          - ∑ i, (u i + v i + w i)^2 := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [h, hu, hv, hw, hs]
    norm_num
  have h0 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (u i - v i)^2 + (v i - w i)^2 + (u i - w i)^2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 key
  constructor
  · funext i
    have hi := h0 i (Finset.mem_univ i)
    have h1 : (u i - v i)^2 = 0 := by
      linarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i), sq_nonneg (u i - w i)]
    have h2 : u i - v i = 0 := by
      rcases pow_eq_zero_iff (two_ne_zero) |>.1 h1 with h
      exact h
    linarith
  · funext i
    have hi := h0 i (Finset.mem_univ i)
    have h1 : (v i - w i)^2 = 0 := by
      linarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i), sq_nonneg (u i - w i)]
    have h2 : v i - w i = 0 := by
      rcases pow_eq_zero_iff (two_ne_zero) |>.1 h1 with h
      exact h
    linarith
