import OMAStatements.S_mo_393920
import Mathlib

namespace W393920
open Filter Topology Set

abbrev M := Multiplicative ℚ

theorem part2 (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] : Continuous (OMA.S_mo_393920.translation G) := by
  let L : C(G × G, G) := ⟨fun p => p.1⁻¹ * p.2, by fun_prop⟩
  have hL : Continuous (fun g : G => L.curry g) := L.curry.continuous
  have h : Continuous (fun p : G × C(G, ℂ) => p.2.comp (L.curry p.1)) :=
    Continuous.compCM continuous_snd (hL.comp continuous_fst)
  have e : OMA.S_mo_393920.translation G = fun p => p.2.comp (L.curry p.1) := by
    funext p; ext x; rfl
  rw [e]; exact h

theorem part1 : ¬ Continuous (OMA.S_mo_393920.translation M) := by
  intro hT
  have hE : Continuous (fun p : M × C(M, ℂ) => p.2 (p.1⁻¹)) := by
    have h1 : Continuous (fun f : C(M, ℂ) => f 1) := by fun_prop
    have := h1.comp hT
    have e : (fun p : M × C(M, ℂ) => p.2 (p.1⁻¹)) =
        (fun f : C(M, ℂ) => f 1) ∘ OMA.S_mo_393920.translation M := by
      funext p
      simp [OMA.S_mo_393920.translation]
    rw [e]; exact this
  let S : Set M → Set C(M, ℂ) := fun K => {f | ∀ x ∈ K, f x = 0}
  let F : Filter C(M, ℂ) := ⨅ K ∈ {K : Set M | IsCompact K}, 𝓟 (S K)
  have hFb : F.HasBasis (fun K : Set M => K ∈ {K : Set M | IsCompact K}) S := by
    apply hasBasis_biInf_principal
    · intro K hK K' hK'
      exact ⟨K ∪ K', hK.union hK', fun f hf x hx => hf x (Or.inl hx),
        fun f hf x hx => hf x (Or.inr hx)⟩
    · exact ⟨∅, isCompact_empty⟩
  have hF : Tendsto (fun f : C(M, ℂ) => f) F (𝓝 0) := by
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K hK u hu
    have hSK : S K ∈ F := hFb.mem_of_mem hK
    filter_upwards [hSK] with f hf x hx
    rw [hf x hx]
    exact refl_mem_uniformity hu
  have hE0 : Tendsto (fun p : M × C(M, ℂ) => p.2 (p.1⁻¹)) (𝓝 (1:M) ×ˢ F) (𝓝 0) := by
    have h1 := hE.tendsto ((1:M), (0 : C(M, ℂ)))
    rw [nhds_prod_eq] at h1
    simp only [ContinuousMap.zero_apply] at h1
    exact h1.mono_left (Filter.prod_mono le_rfl hF)
  have hev : ∀ᶠ p in 𝓝 (1:M) ×ˢ F, ‖p.2 (p.1⁻¹)‖ < 1 := by
    have := hE0.eventually (Metric.ball_mem_nhds (0:ℂ) one_pos)
    simpa [Metric.mem_ball, dist_zero_right] using this
  obtain ⟨pa, hpa, pb, hpb, H⟩ := Filter.eventually_prod_iff.1 hev
  obtain ⟨K, hK, hKs⟩ := hFb.eventually_iff.1 hpb
  have hK' : IsCompact K := hK
  have hex : ∃ g : M, pa g ∧ g⁻¹ ∉ K := by
    by_contra hcon
    push_neg at hcon
    have hKn : K ∈ 𝓝 (1 : M) := by
      have h2 : ∀ᶠ x in 𝓝 (1:M), pa x⁻¹ := by
        have := (continuous_inv (G := M)).tendsto 1
        rw [inv_one] at this
        exact this.eventually hpa
      refine mem_of_superset h2 ?_
      intro x hx
      have := hcon x⁻¹ hx
      simpa using this
    have hint : interior (K : Set ℚ) = ∅ := Rat.interior_compact_eq_empty hK'
    have h1 : (1 : M) ∈ interior K := mem_interior_iff_mem_nhds.2 hKn
    have h3 : (1 : M) ∈ (∅ : Set ℚ) := hint ▸ h1
    exact h3
  obtain ⟨g, hg, hgK⟩ := hex
  rcases K.eq_empty_or_nonempty with hKe | hne
  · have hfS : (1 : C(M, ℂ)) ∈ S K := by
      intro x hx; rw [hKe] at hx; exact absurd hx (Set.notMem_empty x)
    have := H hg (hKs hfS)
    simp at this
  · have hpos : 0 < Metric.infDist g⁻¹ K := (hK'.isClosed.notMem_iff_infDist_pos hne).1 hgK
    let f : C(M, ℂ) := ⟨fun x => ((Metric.infDist x K / Metric.infDist g⁻¹ K : ℝ) : ℂ),
      Complex.continuous_ofReal.comp ((Metric.continuous_infDist_pt K).div_const _)⟩
    have hfS : f ∈ S K := by
      intro x hx
      show ((Metric.infDist x K / Metric.infDist g⁻¹ K : ℝ) : ℂ) = 0
      rw [Metric.infDist_zero_of_mem hx]; simp
    have := H hg (hKs hfS)
    have e : f g⁻¹ = 1 := by
      show ((Metric.infDist g⁻¹ K / Metric.infDist g⁻¹ K : ℝ) : ℂ) = 1
      rw [div_self hpos.ne']; simp
    rw [e] at this
    simp at this

end W393920

theorem OMA.solution : type_of% @OMA.S_mo_393920.main := by
  refine ⟨fun h => W393920.part1 (h W393920.M), ?_⟩
  intro G _ _ _ _
  exact W393920.part2 G
