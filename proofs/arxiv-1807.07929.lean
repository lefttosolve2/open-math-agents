import OMAStatements.S_arxiv_1807_07929

open Filter Topology

namespace OMA.Aux

lemma subset_closed {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (Γ : Subgroup G) [DiscreteTopology Γ]
    (S : Set G) (hS : S ⊆ Γ) : IsClosed S := by
  have hfin : ∀ K, IsCompact K → (((↑) : Γ → G) ⁻¹' K).Finite :=
    tendsto_cofinite_cocompact_iff.mp
      (Γ.tendsto_coe_cofinite_of_discrete (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance))
  have hSe : S = ⋃ i : S, {i.1} := by ext; simp
  rw [hSe]
  refine LocallyFinite.isClosed_iUnion ?_ (fun _ => isClosed_singleton)
  intro x
  obtain ⟨N, hN, hNx⟩ := exists_compact_mem_nhds x
  refine ⟨N, hNx, ?_⟩
  have h2 := (hfin N hN).image (fun γ : Γ => (γ : G))
  apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
  apply h2.subset
  rintro _ ⟨i, ⟨y, hy1, hy2⟩, rfl⟩
  simp only [Set.mem_singleton_iff] at hy1
  subst hy1
  exact ⟨⟨i.1, hS i.2⟩, hy2, rfl⟩

lemma fund {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (Γ : Subgroup G) [CompactSpace (G ⧸ Γ)] :
    ∃ K : Set G, IsCompact K ∧ ∀ g : G, ∃ k ∈ K, ∃ γ ∈ Γ, g = k * γ := by
  obtain ⟨L, hL, hL1⟩ := exists_compact_mem_nhds (1 : G)
  let U : G ⧸ Γ → Set (G ⧸ Γ) := fun q =>
    (QuotientGroup.mk : G → G ⧸ Γ) '' ((fun l => q.out * l) '' L)
  have hU : ∀ q, U q ∈ 𝓝 q := by
    intro q
    have h1 : (fun l => q.out * l) '' L ∈ 𝓝 q.out := by
      have := (isOpenMap_mul_left q.out).image_mem_nhds hL1
      simpa using this
    have := (QuotientGroup.isOpenMap_coe : IsOpenMap ((↑) : G → G ⧸ Γ)).image_mem_nhds h1
    have e : ((q.out : G) : G ⧸ Γ) = q := QuotientGroup.out_eq' q
    rw [e] at this
    exact this
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U (fun q _ => hU q)
  refine ⟨⋃ q ∈ t, (fun l => q.out * l) '' L,
    t.isCompact_biUnion (fun q _ => hL.image (continuous_const.mul continuous_id)), ?_⟩
  intro g
  have := ht (Set.mem_univ (g : G ⧸ Γ))
  simp only [Set.mem_iUnion] at this
  obtain ⟨q, hq, _, ⟨l, hl, rfl⟩, hmk⟩ := this
  have h3 : (q.out * l)⁻¹ * g ∈ Γ := QuotientGroup.eq.mp hmk
  refine ⟨q.out * l, ?_, (q.out * l)⁻¹ * g, h3, by group⟩
  simp only [Set.mem_iUnion]
  exact ⟨q, hq, l, hl, rfl⟩

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_07929.main := by
  intro G _ _ _ _ _ Γ _ _ u
  obtain ⟨K, hK, hKcov⟩ := OMA.Aux.fund Γ
  let C : Set G := {x : G | ∃ γ ∈ Γ, x = γ * u * γ⁻¹}
  have hC : IsClosed C := OMA.Aux.subset_closed Γ C (by
    rintro _ ⟨γ, hγ, rfl⟩
    exact Γ.mul_mem (Γ.mul_mem hγ u.2) (Γ.inv_mem hγ))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hS : IsClosed {p : K × G | (p.1 : G)⁻¹ * p.2 * p.1 ∈ C} :=
    hC.preimage (by fun_prop)
  have heq : conjugatesOf (u : G) = Prod.snd '' {p : K × G | (p.1 : G)⁻¹ * p.2 * p.1 ∈ C} := by
    ext x
    constructor
    · intro hx
      obtain ⟨c, rfl⟩ := isConj_iff.mp hx
      obtain ⟨k, hk, γ, hγ, rfl⟩ := hKcov c
      exact ⟨(⟨k, hk⟩, k * γ * u * (k * γ)⁻¹), ⟨γ, hγ, by simp only; group⟩, rfl⟩
    · rintro ⟨⟨k, y⟩, ⟨γ, hγ, h⟩, rfl⟩
      refine isConj_iff.mpr ⟨k * γ, ?_⟩
      simp only at h ⊢
      calc (k : G) * γ * u * (k * γ)⁻¹ = k * ((k : G)⁻¹ * y * k) * (k : G)⁻¹ := by rw [h]; group
        _ = y := by group
  rw [heq]
  exact isClosedMap_snd_of_compactSpace _ hS
