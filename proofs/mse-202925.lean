import OMAStatements.S_mse_202925
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_202925.main := by
  intro a b ha hab hb
  have hr0 : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg a)
  have hr : max |a| |b| < 1 := max_lt (abs_lt.mpr ⟨ha, by linarith⟩) (abs_lt.mpr ⟨by linarith, hb⟩)
  have hq : Filter.Tendsto (fun n : ℕ => (max |a| |b|) ^ n / (1 - b)) Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).div_const (1 - b)
    rwa [zero_div] at h
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hq) ε hε
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn x hx => ?_⟩
  have hxb : x ≤ b := hx.2
  have hxa : a ≤ x := hx.1
  have h1x : 0 < 1 - x := by linarith
  have hx1 : x ≠ 1 := by
    intro h
    linarith
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have habs : |x| ≤ max |a| |b| := abs_le_max_abs_abs hxa hxb
  rw [geom_sum_eq hx1, Real.dist_eq]
  have e : 1 / (1 - x) - (x ^ n - 1) / (x - 1) = x ^ n / (1 - x) := by
    have h1x' := h1x.ne'
    rw [div_sub_div _ _ h1x' hx1', div_eq_div_iff (mul_ne_zero h1x' hx1') h1x']
    ring
  rw [e, abs_div, abs_pow, abs_of_pos h1x]
  have hNn := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (pow_nonneg hr0 n) (by linarith))] at hNn
  calc |x| ^ n / (1 - x) ≤ (max |a| |b|) ^ n / (1 - b) :=
        div_le_div₀ (pow_nonneg hr0 n) (pow_le_pow_left₀ (abs_nonneg x) habs n) (by linarith) (by linarith)
    _ < ε := hNn
