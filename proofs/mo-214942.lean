import OMAStatements.S_mo_214942
import Mathlib
open Filter
open scoped Topology
private lemma absLim : Tendsto (fun x : ℝ => |x|) (cocompact ℝ) atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [isCompact_Icc.compl_mem_cocompact (s := Set.Icc (-b) b)] with x hx
  simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with h | h
  · exact le_trans (by linarith : b ≤ -x) (neg_le_abs x)
  · exact h.le.trans (le_abs_self x)
 theorem OMA.solution : type_of% @OMA.S_mo_214942.main := by
  intro t ht m
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
  have h1 := h.comp absLim
  have h2 : Tendsto (fun x : ℝ => |x| ^ m * Real.exp (-x ^ 2 / (4*t))) (cocompact ℝ) (𝓝 0) := by
    apply squeeze_zero' _ _ h1
    · filter_upwards with x using by positivity
    · filter_upwards [(tendsto_atTop.mp absLim) (4*t)] with x hx
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      apply (div_le_iff₀ (by positivity : 0 < 4*t)).2
      have hh := mul_le_mul_of_nonneg_left hx (abs_nonneg x)
      nlinarith [sq_abs x]
  simpa [← mul_div_assoc] using h2.div_const (Real.sqrt (4*Real.pi*t))
