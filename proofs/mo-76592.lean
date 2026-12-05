import OMAStatements.S_mo_76592
open OMA.S_mo_76592
namespace OMAAux_S_mo_76592

theorem main_aux : ∀ (α : Type) [DecidableEq α] (S : Finset α) (θ : α → ℝ),
    (S.card : ℝ) - ∑ i ∈ S, |θ i| ≤ ‖∑ i ∈ S, Complex.exp (Complex.I * θ i)‖  := by
  intro α _ S θ
  have h1 : (S.card : ℂ) = ∑ i ∈ S, Complex.exp (Complex.I * θ i)
      - ∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1) := by
    rw [Finset.sum_sub_distrib]
    simp
  have h2 : ‖(S.card : ℂ)‖ ≤ ‖∑ i ∈ S, Complex.exp (Complex.I * θ i)‖ + ∑ i ∈ S, |θ i| := by
    rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
    refine Finset.sum_le_sum fun i _ => ?_
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ i)
    simpa [Real.norm_eq_abs] using this
  rw [Complex.norm_natCast] at h2
  linarith
end OMAAux_S_mo_76592

theorem OMA.solution : type_of% @OMA.S_mo_76592.main := by exact @OMAAux_S_mo_76592.main_aux
