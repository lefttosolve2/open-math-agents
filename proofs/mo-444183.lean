import OMAStatements.S_mo_444183
import Mathlib

open Filter MeasureTheory
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444183.main) := by
  intro h
  let ψ : ℝ → ℂ := fun x => Real.exp x
  have hs : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp Real.contDiff_exp
  have hd : deriv ψ = ψ := by
    funext x
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (Real.hasDerivAt_exp x)).deriv
  have hne : ψ ≠ 0 := by
    intro hz
    have := congrFun hz 0
    norm_num [ψ] at this
  have hi := h 0 ψ (-1) contDiff_const hs tendsto_const_nhds tendsto_const_nhds hne
    (by intro x; simp [hd]) (by norm_num)
  have ho : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ici 0) := by
    refine hi.integrableOn.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0 : ℝ)))] with x hx
    have he : 1 ≤ Real.exp x := Real.one_le_exp_iff.mpr hx
    simp only [ψ, Complex.norm_real, Real.norm_eq_abs, abs_one, abs_of_nonneg (Real.exp_pos x).le]
    nlinarith
  have := (integrableOn_const_iff (C := (1 : ℝ))).mp ho
  simp [Real.volume_Ici] at this
