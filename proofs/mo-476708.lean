import OMAStatements.S_mo_476708
import Mathlib

open Metric Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_476708.main := by
  intro Ext
  refine ⟨⟨(Homeomorph.unitBall (E := ℂ)).symm.trans (Homeomorph.Set.univ ℂ).symm⟩, ?_, ?_⟩
  · intro g hd hg
    have hball : ball (0:ℂ) 1 ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ one_pos
    have hb : BddAbove (norm ∘ g '' (ball (0:ℂ) 1 \ {0})) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have := hg z hz
      exact (mem_ball_zero_iff.mp this).le
    have hD := Complex.differentiableOn_update_limUnder_of_bddAbove hball hd hb
    set G := Function.update g 0 (limUnder (𝓝[≠] (0:ℂ)) g) with hG
    have hGg : ∀ z ∈ ball (0:ℂ) 1 \ {0}, G z = g z := fun z hz => by
      simp [hG, Function.update_of_ne hz.2]
    have hcont : ContinuousAt G 0 := (hD.continuousOn).continuousAt hball
    have hle : ‖G 0‖ ≤ 1 := by
      have ht : Tendsto G (𝓝[≠] (0:ℂ)) (𝓝 (G 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
      have : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖G z‖ ≤ 1 := by
        have h1 : ball (0:ℂ) 1 ∈ 𝓝[≠] (0:ℂ) := mem_nhdsWithin_of_mem_nhds hball
        filter_upwards [h1, self_mem_nhdsWithin] with z hz hz0
        rw [hGg z ⟨hz, hz0⟩]
        exact (mem_ball_zero_iff.mp (hg z ⟨hz, hz0⟩)).le
      exact le_of_tendsto ht.norm this
    have hmem : ∀ z ∈ ball (0:ℂ) 1, ‖G z‖ ≤ 1 := by
      intro z hz
      by_cases h0 : z = 0
      · subst h0; exact hle
      · rw [hGg z ⟨hz, h0⟩]; exact (mem_ball_zero_iff.mp (hg z ⟨hz, h0⟩)).le
    refine ⟨G, hD, ?_, hGg⟩
    intro z hz
    have hlt : ‖G 0‖ < 1 := by
      by_contra hcon
      have h1 : ‖G 0‖ = 1 := le_antisymm hle (not_lt.mp hcon)
      have hmax : IsMaxOn (norm ∘ G) (ball (0:ℂ) 1) 0 := by
        intro w hw
        simpa [h1] using hmem w hw
      have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball _ _).isPreconnected
        isOpen_ball hD (mem_ball_self one_pos) hmax
      have hz : ((1/2:ℝ):ℂ) ∈ ball (0:ℂ) 1 \ {0} := by
        refine ⟨?_, ?_⟩ <;> simp [norm_div] <;> norm_num
      have := heq hz.1
      have h2 := hGg _ hz
      have h3 := hg _ hz
      rw [← h2, this] at h3
      simp [h1] at h3
    by_cases h0 : z = 0
    · subst h0; simpa using hlt
    · rw [hGg z ⟨hz, h0⟩]; exact hg z ⟨hz, h0⟩
  · intro H
    obtain ⟨G, hD, -, hGg⟩ := H (fun z => Complex.exp (1 / z))
      (by
        intro z hz
        exact ((differentiableAt_const _).div differentiableAt_id (by simpa using hz.2)).cexp.differentiableWithinAt)
      (fun _ _ => mem_univ _)
    have hball : ball (0:ℂ) 1 ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ one_pos
    have hcont : ContinuousAt G 0 := (hD.continuousOn).continuousAt hball
    have ht : Tendsto G (𝓝[≠] (0:ℂ)) (𝓝 (G 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖G z‖ < ‖G 0‖ + 1 :=
      ht.norm.eventually (gt_mem_nhds (lt_add_one _))
    have h1 : ball (0:ℂ) 1 ∈ 𝓝[≠] (0:ℂ) := mem_nhdsWithin_of_mem_nhds hball
    have hev2 : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖G z‖ < ‖G 0‖ + 1 ∧ z ∈ ball (0:ℂ) 1 ∧ z ≠ 0 :=
      by filter_upwards [hev, h1, self_mem_nhdsWithin] with z a b c using ⟨a, b, c⟩
    rw [Filter.Eventually, mem_nhdsWithin_iff_exists_mem_nhds_inter] at hev2
    obtain ⟨U, hU, hUs⟩ := hev2
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
    set M := ‖G 0‖ + 1
    set t : ℝ := max M (2/δ) + 1 with ht0
    have htM : M < t := by have := le_max_left M (2/δ); linarith
    have htδ : 2/δ < t := by have := le_max_right M (2/δ); linarith
    have htpos : 0 < t := by
      have : 0 < 2/δ := by positivity
      linarith
    have hzU : ((1/t : ℝ):ℂ) ∈ U ∩ {z | z ≠ 0} := by
      refine ⟨hδU ?_, ?_⟩
      · rw [mem_ball_zero_iff]
        simp only [Complex.norm_real, norm_div, norm_one, Real.norm_eq_abs, abs_of_pos htpos]
        rw [div_lt_iff₀ htpos]
        rw [div_lt_iff₀ hδ] at htδ
        nlinarith
      · simp; exact htpos.ne'
    have := hUs hzU
    obtain ⟨hlt, hb, hne⟩ := this
    rw [hGg _ ⟨hb, hne⟩] at hlt
    have : (1:ℂ) / ((1/t:ℝ):ℂ) = (t:ℂ) := by
      push_cast; field_simp
    rw [this, Complex.norm_exp] at hlt
    simp only [Complex.ofReal_re] at hlt
    have := Real.add_one_le_exp t
    linarith
