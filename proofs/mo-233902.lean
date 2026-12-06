import OMAStatements.S_mo_233902
import Mathlib


-- Problem: Robust weighted estimator of location
-- Upstream: formal-conjectures statements/mo-233902.lean:0 (declaration OMA.S_mo_233902.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_233902.main := by
  intro x y w v t hxy hw hv
  have hm0 : 0 ≤ min w v := le_min hw hv
  have hm1 : min w v ≤ w := min_le_left w v
  have hm2 : min w v ≤ v := min_le_right w v
  have ha : y - x ≤ |t - x| + |t - y| := by
    have h1 := le_abs_self (t - x)
    have h2 := neg_abs_le (t - y)
    linarith
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left ha hm0, mul_le_mul_of_nonneg_right hm1 (abs_nonneg (t - x)),
      mul_le_mul_of_nonneg_right hm2 (abs_nonneg (t - y))]
  · rw [sub_self, abs_zero, abs_of_nonpos (by linarith), min_eq_right h]
    ring
  · rw [sub_self, abs_zero, abs_of_nonneg (by linarith), min_eq_left h]
    ring

