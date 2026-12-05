import OMAStatements.S_arxiv_1807_07929
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_07929.main := by
  intro G _ _ _ _ _ Γ _ _ u
  set D : Set G := {x | ∃ γ : Γ, (γ : G) * (u : G) * (γ : G)⁻¹ = x} with hD
  have hDsub : D ⊆ (Γ : Set G) := by
    rintro x ⟨γ, rfl⟩
    exact Γ.mul_mem (Γ.mul_mem γ.2 u.2) (Γ.inv_mem γ.2)
  have hΓ : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discrete
  have hDc : IsClosed D := by
    have h1 : IsClosed ((Subtype.val : Γ → G) ⁻¹' D) := isClosed_discrete _
    have h2 : IsClosed ((Subtype.val : Γ → G) '' ((Subtype.val : Γ → G) ⁻¹' D)) :=
      hΓ.isClosedEmbedding_subtypeVal.isClosedMap _ h1
    have h3 : (Subtype.val : Γ → G) '' ((Subtype.val : Γ → G) ⁻¹' D) = D := by
      rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
      exact Set.inter_eq_left.mpr hDsub
    rwa [h3] at h2
  set S' : Set (G × G) := {p | p.1⁻¹ * p.2 * p.1 ∈ D} with hS'
  have hS'c : IsClosed S' := hDc.preimage (by fun_prop)
  set q : G × G → (G ⧸ Γ) × G := Prod.map QuotientGroup.mk id with hq
  have hqq : Topology.IsQuotientMap q :=
    (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
  have hsat : q ⁻¹' (q '' S') = S' := by
    apply Set.Subset.antisymm _ (Set.subset_preimage_image q S')
    rintro ⟨g, x⟩ ⟨⟨g', x'⟩, ⟨δ, hδ⟩, heq⟩
    simp only [hq, Prod.map_apply, id, Prod.mk.injEq] at heq
    obtain ⟨h1, rfl⟩ := heq
    have hγ : g'⁻¹ * g ∈ Γ := QuotientGroup.eq.mp h1
    refine ⟨⟨g'⁻¹ * g, hγ⟩⁻¹ * δ, ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hδ ⊢
    calc (g'⁻¹ * g)⁻¹ * (δ : G) * (u : G) * ((g'⁻¹ * g)⁻¹ * (δ : G))⁻¹
        = (g'⁻¹ * g)⁻¹ * ((δ : G) * (u : G) * (δ : G)⁻¹) * (g'⁻¹ * g) := by group
      _ = g⁻¹ * x' * g := by rw [hδ]; group
  have hSc : IsClosed (q '' S') := by
    rw [← hqq.isCoinducing.isClosed_preimage, hsat]; exact hS'c
  have hC : conjugatesOf (u : G) = Prod.snd '' (q '' S') := by
    ext x
    constructor
    · intro hx
      obtain ⟨c, rfl⟩ := isConj_iff.mp hx
      refine ⟨q (c, c * u * c⁻¹), ⟨(c, c * u * c⁻¹), ⟨1, ?_⟩, rfl⟩, rfl⟩
      simp only [OneMemClass.coe_one]
      group
    · rintro ⟨_, ⟨⟨g, y⟩, ⟨δ, hδ⟩, rfl⟩, rfl⟩
      apply isConj_iff.mpr
      refine ⟨g * δ, ?_⟩
      simp only at hδ
      calc g * (δ : G) * (u : G) * (g * (δ : G))⁻¹
          = g * ((δ : G) * (u : G) * (δ : G)⁻¹) * g⁻¹ := by group
        _ = y := by rw [hδ]; group
  rw [hC]
  exact isClosedMap_snd_of_compactSpace _ hSc
