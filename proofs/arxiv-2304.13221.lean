import OMAStatements.S_arxiv_2304_13221

-- Proof against a statement another account has sent (pull request 141732); not merged yet.

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13221.main := by
  intro E _ _ M _ hbd hcont K hK δ _
  obtain ⟨C, hC⟩ := hbd
  set F : ℝ × E → E := fun p => M p.1 p.2 with hF
  have hset : (⋃ t ∈ Icc 0 δ, M t '' K) = F '' (Icc 0 δ ×ˢ K) := by
    ext x
    simp only [mem_iUnion, mem_image, exists_prop, hF, mem_prod, Prod.exists]
    constructor
    · rintro ⟨t, ht, u, hu, rfl⟩
      exact ⟨t, u, ⟨ht, hu⟩, rfl⟩
    · rintro ⟨t, u, ⟨ht, hu⟩, rfl⟩
      exact ⟨t, ht, u, hu, rfl⟩
  rw [hset]
  refine (isCompact_Icc.prod hK).image_of_continuousOn ?_
  rintro ⟨t₀, u₀⟩ ⟨ht₀, _⟩
  have hsub : Icc (0 : ℝ) δ ×ˢ K ⊆ {p : ℝ × E | p.1 ∈ Ici 0} := by
    rintro p ⟨hp, _⟩; exact hp.1
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun p : ℝ × E => ‖p.2 - u₀‖) (𝓝[Icc 0 δ ×ˢ K] (t₀, u₀)) (𝓝 0) := by
    have : Tendsto (fun p : ℝ × E => p.2 - u₀) (𝓝 (t₀, u₀)) (𝓝 (u₀ - u₀)) :=
      (continuous_snd.tendsto (t₀, u₀)).sub tendsto_const_nhds
    rw [sub_self] at this
    have hn := this.norm
    rw [norm_zero] at hn
    exact hn.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun p : ℝ × E => ‖M p.1 u₀ - M t₀ u₀‖) (𝓝[Icc 0 δ ×ˢ K] (t₀, u₀)) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun t => M t u₀) (Ici 0) t₀ := hcont u₀ t₀ ht₀.1
    have hcomp : ContinuousWithinAt ((fun t => M t u₀) ∘ Prod.fst) (Icc 0 δ ×ˢ K) (t₀, u₀) :=
      hc.comp continuousWithinAt_fst (fun p hp => (hsub hp))
    exact tendsto_iff_norm_sub_tendsto_zero.mp hcomp.tendsto
  have h3 : Tendsto (fun p : ℝ × E => C * ‖p.2 - u₀‖ + ‖M p.1 u₀ - M t₀ u₀‖)
      (𝓝[Icc 0 δ ×ˢ K] (t₀, u₀)) (𝓝 0) := by
    simpa using (h1.const_mul C).add h2
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ h3
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp1 : p.1 ∈ Ici (0 : ℝ) := hsub hp
  have e : F p - F (t₀, u₀) = M p.1 (p.2 - u₀) + (M p.1 u₀ - M t₀ u₀) := by
    simp only [hF, map_sub]; abel
  rw [e]
  refine le_trans (norm_add_le _ _) ?_
  have := (M p.1).le_opNorm (p.2 - u₀)
  have hb := hC p.1 hp1
  have : ‖M p.1 (p.2 - u₀)‖ ≤ C * ‖p.2 - u₀‖ :=
    le_trans this (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  linarith
