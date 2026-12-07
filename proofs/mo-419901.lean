import OMAStatements.S_mo_419901

open Filter Topology
open scoped Manifold

namespace OMA.S_mo_419901_Proof

private lemma hasDerivAt_of_mdiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type} [TopologicalSpace P] [ChartedSpace E P]
    {f : P → ℝ} {γ : ℝ → P} {t : ℝ}
    (hf : MDiffAt f (γ t)) (hγ : MDiffAt γ t) :
    HasDerivAt (fun s => f (γ s)) (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) f (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t 1)) t := by
  have hcomp : MDiffAt (f ∘ γ) t := hf.comp t hγ
  have hdiff : DifferentiableAt ℝ (f ∘ γ) t := mdifferentiableAt_iff_differentiableAt.mp hcomp
  have hderiv : deriv (f ∘ γ) t =
      mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) f (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t 1) := by
    have hmf := mfderiv_comp t hf hγ
    have h1 : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (f ∘ γ) t 1 = deriv (f ∘ γ) t := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [← h1, hmf]
    rfl
  rw [← hderiv]
  exact hdiff.hasDerivAt

private lemma real_second_deriv_neg {g g' : ℝ → ℝ} {c : ℝ}
    (hg : ∀ᶠ t in 𝓝 0, HasDerivAt g (g' t) t)
    (hg' : HasDerivAt g' c 0)
    (hg0 : g 0 = 0) (hg'0 : g' 0 = 0) (hc : c < 0) :
    ∀ᶠ t in 𝓝[≠] 0, g t < 0 := by
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * g' t) (𝓝[≠] 0) (𝓝 c) := by
    have h := hg'.tendsto_slope_zero
    simpa [slope, hg'0, smul_eq_mul] using h
  have hneg_slope : ∀ᶠ t in 𝓝[≠] 0, t⁻¹ * g' t < 0 :=
    hslope.eventually (gt_mem_nhds hc)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hneg_slope
  rw [Metric.eventually_nhds_iff] at hg
  obtain ⟨δ₁, hδ₁, h1⟩ := hneg_slope
  obtain ⟨δ₂, hδ₂, h2⟩ := hg
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun t ht hne => ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hne) with hlt | hgt
  · -- t < 0: MVT on [t, 0]
    have hcont : ContinuousOn g (Set.Icc t 0) := by
      intro s hs
      have hs_ball : dist s (0 : ℝ) < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        have habs := abs_lt.mp ht
        exact ⟨by linarith [hs.1, min_le_right δ₁ δ₂], by linarith [hs.2, hδ₂]⟩
      exact (h2 hs_ball).continuousAt.continuousWithinAt
    have hdiff : ∀ s ∈ Set.Ioo t 0, HasDerivAt g (g' s) s := by
      intro s hs
      have hs_ball : dist s (0 : ℝ) < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        have habs := abs_lt.mp ht
        exact ⟨by linarith [hs.1, min_le_right δ₁ δ₂], by linarith [hs.2, hδ₂]⟩
      exact h2 hs_ball
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont hdiff
    have hξ_ball : dist ξ (0 : ℝ) < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      have habs := abs_lt.mp ht
      exact ⟨by linarith [hξ.1, min_le_left δ₁ δ₂], by linarith [hξ.2, hδ₁]⟩
    have hξ_ne : ξ ∈ ({0} : Set ℝ)ᶜ := Set.mem_compl_singleton_iff.mpr (ne_of_lt hξ.2)
    have hξ_slope : ξ⁻¹ * g' ξ < 0 := h1 hξ_ball hξ_ne
    have hg'ξ_pos : 0 < g' ξ := by
      have hξ_inv_neg : ξ⁻¹ < 0 := inv_lt_zero.mpr hξ.2
      nlinarith
    rw [hg0, zero_sub, zero_sub] at hmvt
    have hgt_neg : -g t / -t > 0 := by linarith
    have hneg_t_pos : 0 < -t := by linarith
    have hgt_pos : 0 < -g t := by
      have := mul_pos hgt_neg hneg_t_pos
      rwa [div_mul_cancel₀ _ (ne_of_gt hneg_t_pos)] at this
    linarith
  · -- 0 < t: MVT on [0, t]
    have hcont : ContinuousOn g (Set.Icc 0 t) := by
      intro s hs
      have hs_ball : dist s (0 : ℝ) < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        have habs := abs_lt.mp ht
        exact ⟨by linarith [hs.1, hδ₂], by linarith [hs.2, min_le_right δ₁ δ₂]⟩
      exact (h2 hs_ball).continuousAt.continuousWithinAt
    have hdiff : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g (g' s) s := by
      intro s hs
      have hs_ball : dist s (0 : ℝ) < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        have habs := abs_lt.mp ht
        exact ⟨by linarith [hs.1, hδ₂], by linarith [hs.2, min_le_right δ₁ δ₂]⟩
      exact h2 hs_ball
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope g g' hgt hcont hdiff
    have hξ_ball : dist ξ (0 : ℝ) < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      have habs := abs_lt.mp ht
      exact ⟨by linarith [hξ.1, hδ₁], by linarith [hξ.2, min_le_left δ₁ δ₂]⟩
    have hξ_ne : ξ ∈ ({0} : Set ℝ)ᶜ := Set.mem_compl_singleton_iff.mpr (ne_of_gt hξ.1)
    have hξ_slope : ξ⁻¹ * g' ξ < 0 := h1 hξ_ball hξ_ne
    have hg'ξ_neg : g' ξ < 0 := by
      have hξ_inv_pos : 0 < ξ⁻¹ := inv_pos.mpr hξ.1
      nlinarith
    rw [hg0, sub_zero, sub_zero] at hmvt
    have hdiv_neg : g t / t < 0 := by linarith
    have := mul_neg_of_neg_of_pos hdiv_neg hgt
    rwa [div_mul_cancel₀ _ (ne_of_gt hgt)] at this

private lemma main_proof : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Type) [TopologicalSpace P] [ChartedSpace E P] [IsManifold (𝓘(ℝ, E)) 1 P]
    (X : (p : P) → TangentSpace (𝓘(ℝ, E)) p) (rho : P → ℝ) (γ : ℝ → P),
    (∀ᶠ t in 𝓝 0, MDiffAt γ t ∧
      mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t 1 = X (γ t) ∧ MDiffAt rho (γ t)) →
    MDiffAt (OMA.S_mo_419901.lie X rho) (γ 0) →
    rho (γ 0) = 0 → OMA.S_mo_419901.lie X rho (γ 0) = 0 →
    OMA.S_mo_419901.lie X (OMA.S_mo_419901.lie X rho) (γ 0) < 0 →
    ∀ᶠ t in 𝓝[≠] 0, rho (γ t) < 0 := by
  intro E _ _ P _ _ _ X rho γ hγ hlie_mdiff h0 h1 h2
  have hg : ∀ᶠ t in 𝓝 0, HasDerivAt (fun s => rho (γ s)) (OMA.S_mo_419901.lie X rho (γ t)) t := by
    refine hγ.mono fun t ⟨hγt, hvel, hrho⟩ => ?_
    have h := hasDerivAt_of_mdiff hrho hγt
    rwa [hvel] at h
  have hγ0 := hγ.self_of_nhds
  have hg' : HasDerivAt (fun s => OMA.S_mo_419901.lie X rho (γ s))
      (OMA.S_mo_419901.lie X (OMA.S_mo_419901.lie X rho) (γ 0)) 0 := by
    have h := hasDerivAt_of_mdiff hlie_mdiff hγ0.1
    rwa [hγ0.2.1] at h
  exact real_second_deriv_neg hg hg' h0 h1 h2

end OMA.S_mo_419901_Proof

theorem OMA.solution : type_of% @OMA.S_mo_419901.main :=
  OMA.S_mo_419901_Proof.main_proof
