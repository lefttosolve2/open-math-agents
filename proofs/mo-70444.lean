import OMAStatements.S_mo_70444
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_70444.main := by
  classical
  intro lam α hlam _hα hnonint n c hc heq
  have hlog_atTop : Tendsto (fun s : ℝ => Real.log s) atTop atTop :=
    Real.tendsto_log_atTop
  have hinv : Tendsto (fun s : ℝ => (Real.log s)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog_atTop
  have hconst (b : ℝ) :
      Tendsto (fun s : ℝ => b / Real.log s) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds.mul hinv :
        Tendsto (fun s : ℝ => b * (Real.log s)⁻¹) atTop (𝓝 (b * 0)))
  have hlog (a : ℝ) (ha : 0 < a) :
      Tendsto (fun s : ℝ => Real.log (a + s) / Real.log s) atTop (𝓝 1) := by
    have ha_div : Tendsto (fun s : ℝ => a / s) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds.mul tendsto_inv_atTop_zero :
          Tendsto (fun s : ℝ => a * s⁻¹) atTop (𝓝 (a * 0)))
    have hone : Tendsto (fun s : ℝ => 1 + a / s) atTop (𝓝 1) := by
      simpa using
        (tendsto_const_nhds.add ha_div :
          Tendsto (fun s : ℝ => (1 : ℝ) + a / s) atTop (𝓝 (1 + 0)))
    have hsmall :
        Tendsto (fun s : ℝ => Real.log (1 + a / s)) atTop (𝓝 0) := by
      have hcont : Tendsto Real.log (𝓝 (1 : ℝ)) (𝓝 0) := by
        simpa using
          (Real.continuousAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto
      exact hcont.comp hone
    have hquot :
        Tendsto (fun s : ℝ => Real.log (1 + a / s) / Real.log s) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (hsmall.mul hinv :
          Tendsto (fun s : ℝ => Real.log (1 + a / s) * (Real.log s)⁻¹) atTop
            (𝓝 (0 * 0)))
    have hid :
        (fun s : ℝ => Real.log (a + s) / Real.log s) =ᶠ[atTop]
          (fun s : ℝ => 1 + Real.log (1 + a / s) / Real.log s) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
      have hs0 : 0 < s := by linarith
      have hpos : 0 < 1 + a / s := by positivity
      have hlogs : Real.log s ≠ 0 := ne_of_gt (Real.log_pos hs)
      have hrewrite : a + s = s * (1 + a / s) := by
        field_simp [hs0.ne']
        <;> ring
      rw [hrewrite, Real.log_mul hs0.ne' hpos.ne', add_div, div_self hlogs]
    have hlim :
        Tendsto (fun s : ℝ => 1 + Real.log (1 + a / s) / Real.log s) atTop (𝓝 1) := by
      simpa using
        (tendsto_const_nhds.add hquot :
          Tendsto (fun s : ℝ => (1 : ℝ) + Real.log (1 + a / s) / Real.log s) atTop
            (𝓝 (1 + 0)))
    exact hlim.congr' hid.symm
  have hterm (a : ℝ) (ha : 0 < a) :
      Tendsto (fun s : ℝ => Real.log (a / (a + s)) / Real.log s) atTop (𝓝 (-1)) := by
    have hlim :
        Tendsto
          (fun s : ℝ => Real.log a / Real.log s - Real.log (a + s) / Real.log s)
          atTop (𝓝 (-1 : ℝ)) := by
      simpa using (hconst (Real.log a)).sub (hlog a ha)
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have has : 0 < a + s := by linarith
    rw [Real.log_div ha.ne' has.ne']
    ring
  have hleft :
      Tendsto (fun s : ℝ => Real.log ((lam / (lam + s)) ^ α) / Real.log s)
        atTop (𝓝 (-α)) := by
    have hlim :
        Tendsto (fun s : ℝ => α * (Real.log (lam / (lam + s)) / Real.log s))
          atTop (𝓝 (-α)) := by
      simpa using
        (tendsto_const_nhds.mul (hterm lam hlam) :
          Tendsto (fun s : ℝ => α * (Real.log (lam / (lam + s)) / Real.log s))
            atTop (𝓝 (α * -1)))
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hden : 0 < lam + s := by linarith
    have hbase : 0 < lam / (lam + s) := div_pos hlam hden
    rw [Real.log_rpow hbase]
    ring
  have hright :
      Tendsto
        (fun s : ℝ => Real.log (∏ i : Fin n, c i / (c i + s)) / Real.log s)
        atTop (𝓝 (-(n : ℝ))) := by
    have hsum :
        Tendsto
          (fun s : ℝ => ∑ i : Fin n, Real.log (c i / (c i + s)) / Real.log s)
          atTop (𝓝 (∑ _i : Fin n, (-1 : ℝ))) := by
      apply tendsto_finset_sum
      intro i _
      exact hterm (c i) (hc i)
    have hsum' :
        Tendsto
          (fun s : ℝ => ∑ i : Fin n, Real.log (c i / (c i + s)) / Real.log s)
          atTop (𝓝 (-(n : ℝ))) := by
      simpa using hsum
    apply hsum'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hprod :
        Real.log (∏ i : Fin n, c i / (c i + s)) =
          ∑ i : Fin n, Real.log (c i / (c i + s)) := by
      apply Real.log_prod
      intro i _
      exact (div_pos (hc i) (by linarith [hc i])).ne'
    rw [hprod, Finset.sum_div]
  have hevent :
      (fun s : ℝ => Real.log ((lam / (lam + s)) ^ α) / Real.log s) =ᶠ[atTop]
        (fun s : ℝ => Real.log (∏ i : Fin n, c i / (c i + s)) / Real.log s) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [heq s hs]
  have hright' :
      Tendsto
        (fun s : ℝ => Real.log (∏ i : Fin n, c i / (c i + s)) / Real.log s)
        atTop (𝓝 (-α)) :=
    hleft.congr' hevent
  have hab : -α = -(n : ℝ) := tendsto_nhds_unique hright' hright
  apply hnonint
  exact ⟨n, by linarith⟩
