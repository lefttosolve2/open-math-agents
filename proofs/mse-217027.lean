import OMAStatements.S_mse_217027
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_217027.main := by
  intro G _ _ _
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun g : G => g ^ 2 = 1)]
  have h : ∏ g ∈ Finset.univ.filter (fun g : G => ¬ g ^ 2 = 1), g = 1 := by
    refine Finset.prod_involution (fun g _ => g⁻¹) ?_ ?_ ?_ ?_
    · intro g _
      exact mul_inv_cancel g
    · intro g hg _ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      apply hg
      rw [sq]
      nth_rw 2 [← heq]
      exact mul_inv_cancel g
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rwa [inv_pow, inv_eq_one]
    · intro g _
      exact inv_inv g
  rw [h, mul_one]
