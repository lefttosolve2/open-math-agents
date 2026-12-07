import OMAStatements.S_mo_461197
import Mathlib
open Complex
open OMA.S_mo_461197 Filter MeasureTheory InnerProductSpace
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_461197.main := by
  let f : ℂ → ℂ := fun z => (1-z)⁻¹ + (1-z)⁻¹ - 1
  have ha (z : ℂ) (hz : z ≠ 1) : AnalyticAt ℂ f z := by
    dsimp [f]
    fun_prop (disch := exact sub_ne_zero.2 hz.symm)
  have hb (p : ℂ) (hp : ‖p‖ = 1) (hn : p ≠ 1) : Upper (fun z => (f z).re) p := by
    have hs := Complex.sq_norm p
    rw [hp, normSq_apply] at hs
    have hd : normSq (1-p) ≠ 0 := normSq_eq_zero.not.2 (sub_ne_zero.2 hn.symm)
    have he : (f p).re = 0 := by
      simp only [f, sub_re, add_re, inv_re, one_re]
      field_simp [hd]
      simp [normSq_apply] <;> nlinarith
    intro ε hε
    have hc := continuous_re.continuousAt.comp (ha p hn).continuousAt
    exact ((hc.tendsto.eventually (gt_mem_nhds (by simpa [Function.comp_def, he] using hε : (re ∘ f) p < ε)))).filter_mono nhdsWithin_le_nhds
  refine ⟨fun z => (f z).re, ?_, hb, ?_, ?_⟩
  · intro z hz
    apply (ha z ?_).harmonicAt_re
    rintro rfl
    simp at hz
  · intro μ inst
    have hn : ∀ᵐ p ∂μ, p ≠ (1 : ℂ) := by
      rw [ae_iff]
      simpa using (measure_singleton (μ := μ) (1 : ℂ))
    filter_upwards [hn] with p hp using fun h => hb p h hp
  · norm_num [f]
