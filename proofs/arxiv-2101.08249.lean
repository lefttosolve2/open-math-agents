import OMAStatements.S_arxiv_2101_08249
import Mathlib

-- Lemma 26 of arXiv:2101.08249. By convexity the tangent line at x lies below f, so the supremum
-- defining f*(f'(x)) is attained at x and equals x f'(x) - f(x). Evaluating the tangent line at
-- 2x and at x/2 squeezes x f'(x) between 2 (f(x) - f(x/2)) and f(2x) - f(x), both o(x^2).

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08249.main := by
  intro f hc hd hlim
  have tang : ∀ x z : ℝ, f x + deriv f x * (z - x) ≤ f z := by
    intro x z
    rcases lt_trichotomy x z with h | h | h
    · have h1 := hc.le_slope_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ z) h (hd x).hasDerivAt
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at h1
      linarith
    · subst h
      simp
    · have h1 := hc.slope_le_of_hasDerivAt (Set.mem_univ z) (Set.mem_univ x) h (hd x).hasDerivAt
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at h1
      linarith
  have key : ∀ x : ℝ, OMA.S_arxiv_2101_08249.legendre f (deriv f x)
      = ((x * deriv f x - f x : ℝ) : EReal) := by
    intro x
    apply le_antisymm
    · apply iSup_le
      intro z
      have := tang x z
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    · exact le_iSup (fun z : ℝ => ((z * deriv f x - f z : ℝ) : EReal)) x
  have hreal : Tendsto (fun x : ℝ => (x * deriv f x - f x) / x ^ 2) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => f (2 * x) / (2 * x) ^ 2) atTop (𝓝 0) :=
      hlim.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have hhalf : Tendsto (fun x : ℝ => f (x / 2) / (x / 2) ^ 2) atTop (𝓝 0) :=
      hlim.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have hlo : Tendsto (fun x : ℝ => f x / x ^ 2 - (1 / 2) * (f (x / 2) / (x / 2) ^ 2))
        atTop (𝓝 0) := by
      have h := hlim.sub (hhalf.const_mul (1 / 2))
      simp only [mul_zero, sub_zero] at h
      exact h
    have hhi : Tendsto (fun x : ℝ => 4 * (f (2 * x) / (2 * x) ^ 2) - 2 * (f x / x ^ 2))
        atTop (𝓝 0) := by
      simpa using (h2.const_mul 4).sub (hlim.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have h1 := tang x (x / 2)
      have hx2 : (0 : ℝ) < x ^ 2 := by positivity
      have e : f x / x ^ 2 - (1 / 2) * (f (x / 2) / (x / 2) ^ 2)
          = (2 * f x - 2 * f (x / 2) - f x) / x ^ 2 := by
        field_simp
        ring
      rw [e]
      apply div_le_div_of_nonneg_right _ hx2.le
      nlinarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have h1 := tang x (2 * x)
      have hx2 : (0 : ℝ) < x ^ 2 := by positivity
      have e : 4 * (f (2 * x) / (2 * x) ^ 2) - 2 * (f x / x ^ 2)
          = (f (2 * x) - 2 * f x) / x ^ 2 := by
        field_simp
        ring
      rw [e]
      apply div_le_div_of_nonneg_right _ hx2.le
      nlinarith
  have hfun : (fun x : ℝ => OMA.S_arxiv_2101_08249.legendre f (deriv f x) / ((x ^ 2 : ℝ) : EReal))
      = fun x : ℝ => (((x * deriv f x - f x) / x ^ 2 : ℝ) : EReal) := by
    funext x
    rw [key x, EReal.coe_div]
  rw [hfun]
  have := (continuous_coe_real_ereal.tendsto 0).comp hreal
  rw [EReal.coe_zero] at this
  exact this
