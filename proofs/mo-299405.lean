import OMAStatements.S_mo_299405

namespace OMA.P_mo_299405
open OMA.S_mo_299405

theorem solution : ∀ (n : ℕ) (x : ℕ → ℝ),
  (∑ i ∈ Finset.range n, Real.log (density (x i))) =
  -(n:ℝ)*Real.log (Real.sqrt (2*Real.pi)) - (∑ i ∈ Finset.range n, (x i)^2)/2 := by
  intro n x
  have hpt : ∀ i : ℕ, Real.log (density (x i)) =
      -(x i) ^ 2 / 2 - Real.log (Real.sqrt (2 * Real.pi)) := by
    intro i
    dsimp only [density]
    rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt (Real.sqrt_pos.mpr (by positivity))),
        Real.log_exp]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
  ring

end OMA.P_mo_299405

theorem OMA.solution : type_of% @OMA.S_mo_299405.main := OMA.P_mo_299405.solution
