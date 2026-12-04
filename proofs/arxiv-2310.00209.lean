import OMAStatements.S_arxiv_2310_00209
import Mathlib

/-!
The two pressures are the same function, so they have the same derivative `D`. The hypothesis
gives `D v / ρ₊ = D v / ρ₋`, i.e. `D v (ρ₋ - ρ₊) = 0`, and `ρ₊ ≠ ρ₋`, so `D = 0` everywhere. A
differentiable function on the plane with zero derivative is constant.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_00209.main := by
  intro pP pM rP rM hdiff heq hrho hfd
  have hfun : pP = pM := funext heq
  have h0 : ∀ x, fderiv ℝ pP x = 0 := by
    intro x
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨hp, hm, hne⟩ := hrho x
    have h := hfd x v
    rw [← hfun, div_eq_div_iff hp.ne' hm.ne'] at h
    have h2 : fderiv ℝ pP x v * (rM x - rP x) = 0 := by linear_combination h
    rw [zero_apply]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd (sub_eq_zero.mp h3).symm hne
  have hconst : ∀ x, pP x = pP 0 := fun x => is_const_of_fderiv_eq_zero hdiff h0 x 0
  exact ⟨h0, pP 0, fun x => ⟨hconst x, (heq x).symm.trans (hconst x)⟩⟩
