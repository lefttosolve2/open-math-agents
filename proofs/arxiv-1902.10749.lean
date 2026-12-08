import OMAStatements.S_arxiv_1902_10749
import Mathlib

-- Problem: arxiv-1902.10749
-- Upstream: https://arxiv.org/abs/1902.10749
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_arxiv_1902_10749 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_10749.main := by
  intro a s ha hs
  have ha0 : a ≠ 0 := ha.ne'
  have has : 2 ≤ a * s := by rw [div_le_iff₀ ha] at hs; linarith
  have e : a * (perim a s - a * area a s) = Real.pi - (a * s - 2) ^ 2 := by
    unfold perim area; field_simp; ring
  have fwd : perim a s = a * area a s → a * s - 2 = Real.sqrt Real.pi := by
    intro h
    have h2 : (a * s - 2) ^ 2 = Real.pi := by rw [h, sub_self, mul_zero] at e; linarith
    rw [← h2, Real.sqrt_sq (by linarith)]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · rw [eq_div_iff ha0]; linear_combination fwd h
  · have h3 : a * s - 2 = Real.sqrt Real.pi := by
      rw [h, mul_div_assoc', mul_comm, mul_div_assoc, div_self ha0]; ring
    have h2 : (a * s - 2) ^ 2 = Real.pi := by rw [h3, Real.sq_sqrt Real.pi_pos.le]
    rw [h2, sub_self] at e
    have := (mul_eq_zero.mp e).resolve_left ha0
    linarith
  · rw [eq_div_iff ha0, sub_mul, div_mul_cancel₀ _ ha0]; linear_combination fwd h
