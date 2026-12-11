import OMAStatements.S_mse_1263991
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1263991.main := by
  intro f hf hd a b ha hb
  by_contra hne
  have key : ∀ u v : ℝ, u < v → f u = u → f v = v → False := by
    intro u v huv hu hv
    obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f huv hf.continuous.continuousOn hf.differentiableOn
    rw [hu, hv, div_self (sub_ne_zero.mpr huv.ne')] at hc
    exact hd c hc
  rcases lt_or_gt_of_ne hne with h | h
  · exact key a b h ha hb
  · exact key b a h hb ha
