import OMAStatements.S_mo_84247
import Mathlib




open scoped Topology
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_84247.main := by
  let L : ℂ := Complex.log (2:ℂ)
  have hζ : Tendsto (fun z : ℂ => (z - 1) * riemannZeta z) (𝓝[≠] (1:ℂ)) (𝓝 1) :=
    riemannZeta_residue_one
  have hcont : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝 1) (𝓝 (1:ℂ)) :=
    (by continuity : Continuous (fun s : ℝ => (s : ℂ))).tendsto 1
  have h_ofReal : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs ⊢
      intro h
      apply hs
      exact_mod_cast h
  have hg : Tendsto (fun s : ℝ => ((s:ℂ) - 1) * riemannZeta (s:ℂ)) (𝓝[≠] (1:ℝ)) (𝓝 1) :=
    hζ.comp h_ofReal
  have hcpow : HasDerivAt (fun z : ℂ => Complex.cpow (2:ℂ) z) (2 * L) (1:ℂ) := by
    have h1 : HasDerivAt (fun z : ℂ => z * L) L (1:ℂ) := by
      simpa using (hasDerivAt_id (1:ℂ)).mul_const L
    have h2 : HasDerivAt (fun z : ℂ => Complex.exp (z * L)) (Complex.exp L * L) (1:ℂ) := by
      have hcomp := (Complex.hasDerivAt_exp (1 * L)).comp 1 h1
      simpa [Function.comp_def] using hcomp
    have h3 : Complex.exp L = 2 := by
      dsimp [L]
      exact Complex.exp_log (by norm_num : (2:ℂ) ≠ 0)
    have h2' : HasDerivAt (fun z : ℂ => Complex.exp (z * L)) (2 * L) (1:ℂ) := by
      simpa [h3] using h2
    have hfun : (fun z : ℂ => Complex.cpow (2:ℂ) z) = (fun z : ℂ => Complex.exp (z * L)) := by
      funext z
      dsimp [L]
      rw [Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0) z]
      congr 1
      ring
    rw [hfun]
    exact h2'
  have hF : HasDerivAt (fun z : ℂ => 2 - Complex.cpow (2:ℂ) z) (-(2 * L)) (1:ℂ) := by
    have hneg : HasDerivAt (fun z : ℂ => - Complex.cpow (2:ℂ) z) (-(2 * L)) (1:ℂ) := hcpow.neg
    simpa [sub_eq_add_neg] using hneg.const_add 2
  have hslope : Tendsto (fun z : ℂ => (2 - Complex.cpow (2:ℂ) z) / (z - 1)) (𝓝[≠] (1:ℂ)) (𝓝 (-(2 * L))) := by
    have h := hF.tendsto_slope
    convert h using 1
    ext z
    simp [slope, Complex.cpow_one, div_eq_mul_inv, mul_comm]
  have hh : Tendsto (fun s : ℝ => (2 - Complex.cpow (2:ℂ) (s:ℂ)) / ((s:ℂ) - 1)) (𝓝[≠] (1:ℝ)) (𝓝 (-(2 * L))) :=
    hslope.comp h_ofReal
  have hprod : Tendsto (fun s : ℝ => (((s:ℂ) - 1) * riemannZeta (s:ℂ)) * ((2 - Complex.cpow (2:ℂ) (s:ℂ)) / ((s:ℂ) - 1))) (𝓝[≠] (1:ℝ)) (𝓝 (1 * (-(2 * L)))) :=
    hg.mul hh
  have hprod' : Tendsto (fun s : ℝ => (((s:ℂ) - 1) * riemannZeta (s:ℂ)) * ((2 - Complex.cpow (2:ℂ) (s:ℂ)) / ((s:ℂ) - 1))) (𝓝[≠] (1:ℝ)) (𝓝 ((-2:ℂ) * L)) := by
    convert hprod using 1
    ring
  have h_eq : (fun s : ℝ => riemannZeta (s:ℂ) * (2 - Complex.cpow (2:ℂ) (s:ℂ))) =ᶠ[𝓝[≠] (1:ℝ)]
      (fun s : ℝ => (((s:ℂ) - 1) * riemannZeta (s:ℂ)) * ((2 - Complex.cpow (2:ℂ) (s:ℂ)) / ((s:ℂ) - 1))) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsc : (s:ℂ) - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      intro h
      apply hs
      exact_mod_cast h
    calc
      riemannZeta (s:ℂ) * (2 - Complex.cpow (2:ℂ) (s:ℂ))
          = riemannZeta (s:ℂ) * (2 - Complex.cpow (2:ℂ) (s:ℂ)) * 1 := by ring
      _ = riemannZeta (s:ℂ) * (2 - Complex.cpow (2:ℂ) (s:ℂ)) * (((s:ℂ) - 1) * ((s:ℂ) - 1)⁻¹) := by
            rw [mul_inv_cancel₀ hsc]
      _ = (((s:ℂ) - 1) * riemannZeta (s:ℂ)) * ((2 - Complex.cpow (2:ℂ) (s:ℂ)) / ((s:ℂ) - 1)) := by
            rw [div_eq_mul_inv]
            ring
  have hlog : L = (Real.log 2 : ℂ) := by
    dsimp [L]
    simp
  simpa [hlog] using hprod'.congr' h_eq.symm
