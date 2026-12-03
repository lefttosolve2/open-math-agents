import OMAReductions.R_opg_the_crossing_number_of_the_hypercube_R2
import Mathlib

-- READY step opg-the-crossing-number-of-the-hypercube.R2.H1 | PR 116775 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3s13x

lemma key (f X a c k : ℝ) (hk : 0 ≤ k) (hX : 0 < X) (hc : 0 < c)
    (h : (k + 1) * |c * f - a * X| < c * X) : |f / X - a / c| < 1 / (k + 1) := by
  have hk1 : 0 < k + 1 := by linarith
  have e : f / X - a / c = (c * f - a * X) / (c * X) := by field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hc hX), div_lt_div_iff₀ (mul_pos hc hX) hk1]
  linarith

lemma choose_k (ε : ℝ) (hε : 0 < ε) : ∃ k : ℕ, 1 / ((k : ℝ) + 1) < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  refine ⟨m, ?_⟩
  have hm0 : 0 < (m : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hm0]
  rw [div_lt_iff₀ hε] at hm
  nlinarith

end LB3s13x
theorem OMA.solution : OMA.R_opg_the_crossing_number_of_the_hypercube_R2.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := LB3s13x.choose_k ε hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun d hd => ?_⟩
  have hz := hN d hd
  have hz' : ((k : ℝ) + 1) * |32 * ((OMA.S_opg_the_crossing_number_of_the_hypercube.cr
      (OMA.S_opg_the_crossing_number_of_the_hypercube.hypercube d) : ℕ) : ℝ) - 5 * 4 ^ d|
      < 32 * 4 ^ d := by exact_mod_cast hz
  have hn4 : (0 : ℝ) < 4 ^ d := by positivity
  rw [Real.dist_eq]
  exact lt_trans (LB3s13x.key _ _ 5 32 k (by positivity) hn4 (by norm_num) hz') hk
