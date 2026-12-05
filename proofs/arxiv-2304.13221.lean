import OMAStatements.S_arxiv_2304_13221
import Mathlib

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13221.main := by
  intro E _ _ M _ ⟨C, hC⟩ hcont K hK δ hδ
  have hset : (⋃ t ∈ Icc 0 δ, M t '' K) = (fun p : ℝ × E => M p.1 p.2) '' (Icc 0 δ ×ˢ K) := by
    ext y
    simp only [mem_iUnion, mem_image, Prod.exists, mem_prod]
    constructor
    · rintro ⟨t, ht, u, hu, rfl⟩
      exact ⟨t, u, ⟨ht, hu⟩, rfl⟩
    · rintro ⟨t, u, ⟨ht, hu⟩, rfl⟩
      exact ⟨t, ht, u, hu, rfl⟩
  rw [hset]
  apply (isCompact_Icc.prod hK).image_of_continuousOn
  refine ContinuousOn.mono ?_ (prod_mono Icc_subset_Ici_self (subset_univ K))
  rintro ⟨t0, u0⟩ ⟨ht0, -⟩
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun p : ℝ × E => C * ‖p.2 - u0‖ + ‖M p.1 u0 - M t0 u0‖) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with p hp
    have : M p.1 p.2 - M t0 u0 = M p.1 (p.2 - u0) + (M p.1 u0 - M t0 u0) := by
      rw [map_sub]; abel
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact ((M p.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC _ hp.1) (norm_nonneg _))
  · have h1 : Tendsto (fun p : ℝ × E => C * ‖p.2 - u0‖) (𝓝[Ici 0 ×ˢ univ] (t0, u0)) (𝓝 0) := by
      have : Tendsto (fun p : ℝ × E => C * ‖p.2 - u0‖) (𝓝 (t0, u0)) (𝓝 (C * ‖u0 - u0‖)) :=
        ((continuous_const.mul ((continuous_snd.sub continuous_const).norm))).tendsto _
      simpa using this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun p : ℝ × E => ‖M p.1 u0 - M t0 u0‖) (𝓝[Ici 0 ×ˢ univ] (t0, u0))
        (𝓝 0) := by
      have := hcont u0 t0 ht0
      rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero] at this
      have hfst : Tendsto Prod.fst (𝓝[Ici 0 ×ˢ univ] (t0, u0)) (𝓝[Ici (0 : ℝ)] t0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨((continuous_fst.tendsto _).mono_left
          nhdsWithin_le_nhds), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with p hp
        exact hp.1
      exact this.comp hfst
    simpa using h1.add h2
