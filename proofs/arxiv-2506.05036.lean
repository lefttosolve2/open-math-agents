import OMAStatements.S_arxiv_2506_05036
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_05036.main := by
  intro Θ h0 hπ
  have hc : 0 < Real.tan (Θ / 2) := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hcosh : ∀ t, Real.cosh t ≠ 0 := fun t => (Real.cosh_pos t).ne'
  have hcd : ContDiff ℝ 1 (OMA.S_arxiv_2506_05036.equalRadiusAngle Θ) := by
    unfold OMA.S_arxiv_2506_05036.equalRadiusAngle
    exact Real.contDiff_arctan.comp (contDiff_const.div Real.contDiff_cosh hcosh)
  refine ⟨hcd.contDiffOn, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    unfold OMA.S_arxiv_2506_05036.equalRadiusAngle
    apply Real.arctan_strictMono
    have hx' : (0:ℝ) < x := hx
    have hy' : (0:ℝ) < y := hy
    have : Real.cosh x < Real.cosh y := by
      rw [Real.cosh_lt_cosh, abs_of_pos hx', abs_of_pos hy']; exact hxy
    exact div_lt_div_of_pos_left hc (Real.cosh_pos x) this
  · have h := hcd.continuous.tendsto 0
    have hv : OMA.S_arxiv_2506_05036.equalRadiusAngle Θ 0 = Θ / 2 := by
      unfold OMA.S_arxiv_2506_05036.equalRadiusAngle
      rw [Real.cosh_zero, div_one, Real.arctan_tan (by linarith) (by linarith)]
    rw [hv] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  · unfold OMA.S_arxiv_2506_05036.equalRadiusAngle
    have hct : Tendsto Real.cosh atTop atTop := by
      refine tendsto_atTop_mono (fun x => ?_) ((Real.tendsto_exp_atTop).atTop_div_const (by norm_num : (0:ℝ) < 2))
      rw [Real.cosh_eq]
      have := Real.exp_pos (-x)
      linarith
    have h2 : Tendsto (fun t => Real.tan (Θ / 2) / Real.cosh t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hct
    have h3 := (Real.continuous_arctan.tendsto 0).comp h2
    rw [Real.arctan_zero] at h3
    exact h3
