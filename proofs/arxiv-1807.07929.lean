import OMAStatements.S_arxiv_1807_07929
import Mathlib

/-!
Γ is closed (discrete subgroup of a Hausdorff group), so the set S of Γ-conjugates of u, a subset
of Γ, is closed in G. Local compactness and compactness of G ⧸ Γ give a compact K with K Γ = G.
Then the conjugacy class of u is the projection to G of the closed set
{(k, b) ∈ K × G | k⁻¹ b k ∈ S}, closed since K is compact.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_07929.main := by
  intro G _ _ _ _ _ Γ _ _ u
  have hΓ : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discrete
  let S : Set G := Subtype.val '' (Set.range fun γ : Γ => γ * u * γ⁻¹)
  have hS : IsClosed S := hΓ.isClosedMap_subtype_val _ (isClosed_discrete _)
  have hg : ∀ x : G ⧸ Γ, ∃ g : G, (g : G ⧸ Γ) = x := fun x => QuotientGroup.mk_surjective x
  choose g hgx using hg
  have hC : ∀ x : G ⧸ Γ, ∃ C : Set G, IsCompact C ∧ C ∈ nhds (g x) :=
    fun x => exists_compact_mem_nhds (g x)
  choose C hCc hCn using hC
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover
    (fun x => ((↑) : G → G ⧸ Γ) '' C x) (fun x => by
      have := (QuotientGroup.isOpenMap_coe (N := Γ)).image_mem_nhds (hCn x)
      rwa [hgx x] at this)
  let K : Set G := ⋃ x ∈ t, C x
  have hK : IsCompact K := t.isCompact_biUnion fun x _ => hCc x
  have hKcov : ∀ a : G, ∃ k ∈ K, k⁻¹ * a ∈ Γ := by
    intro a
    have : (a : G ⧸ Γ) ∈ ⋃ x ∈ t, ((↑) : G → G ⧸ Γ) '' C x := by rw [ht]; trivial
    simp only [Set.mem_iUnion, Set.mem_image] at this
    obtain ⟨x, hx, k, hk, hka⟩ := this
    exact ⟨k, Set.mem_biUnion hx hk, QuotientGroup.eq.mp hka⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let T : Set (K × G) := {p | ((p.1 : G))⁻¹ * p.2 * (p.1 : G) ∈ S}
  have hT : IsClosed T := hS.preimage (by fun_prop)
  have hEq : conjugatesOf (u : G) = Prod.snd '' T := by
    ext b
    change IsConj (u : G) b ↔ _
    rw [isConj_iff]
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨k, hk, hkc⟩ := hKcov c
      refine ⟨(⟨k, hk⟩, c * u * c⁻¹), ?_, rfl⟩
      refine ⟨⟨k⁻¹ * c, hkc⟩ * u * (⟨k⁻¹ * c, hkc⟩)⁻¹, ⟨⟨k⁻¹ * c, hkc⟩, rfl⟩, ?_⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    · rintro ⟨⟨⟨k, hk⟩, b'⟩, ⟨_, ⟨γ, rfl⟩, hγ⟩, rfl⟩
      refine ⟨k * γ, ?_⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hγ
      have h : b' = k * (k⁻¹ * b' * k) * k⁻¹ := by group
      rw [h, ← hγ]
      group
  rw [hEq]
  exact isClosedMap_snd_of_compactSpace _ hT
