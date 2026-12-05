import OMAStatements.S_mo_45772

open scoped BigOperators
open OMA.S_mo_45772

private abbrev NormalSubgroup (G : Type) [Group G] := {N : Subgroup G // N.Normal}

private abbrev Factors (G H : Type) [Group G] [Group H] :=
  Σ N : NormalSubgroup G, Σ K : Subgroup H,
    letI := N.property
    (G ⧸ N.val) ≃* K

private def realize {G H : Type} [Group G] [Group H] (d : Factors G H) : G →* H := by
  rcases d with ⟨N, K, e⟩
  letI := N.property
  exact K.subtype.comp (e.toMonoidHom.comp (QuotientGroup.mk' N.val))

private lemma realize_ker {G H : Type} [Group G] [Group H] (d : Factors G H) :
    (realize d).ker = d.1.val := by
  rcases d with ⟨N, K, e⟩
  letI := N.property
  ext g
  change ((e (QuotientGroup.mk' N.val g) : K) : H) = 1 ↔ g ∈ N.val
  rw [← K.subtype_apply, ← map_one K.subtype, K.subtype_injective.eq_iff,
    ← e.map_one, e.injective.eq_iff]
  exact QuotientGroup.eq_one_iff _

private lemma realize_range {G H : Type} [Group G] [Group H] (d : Factors G H) :
    (realize d).range = d.2.1 := by
  rcases d with ⟨N, K, e⟩
  letI := N.property
  ext h
  constructor
  · rintro ⟨g, rfl⟩
    exact (e (QuotientGroup.mk' N.val g)).property
  · intro hh
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective N.val (e.symm ⟨h, hh⟩)
    exact ⟨g, by
      change (e (QuotientGroup.mk' N.val g) : H) = h
      rw [hg, e.apply_symm_apply]⟩

private lemma realize_bijective {G H : Type} [Group G] [Group H] :
    Function.Bijective (realize : Factors G H → (G →* H)) := by
  constructor
  · rintro ⟨N, K, e⟩ ⟨N', K', e'⟩ h
    have hN : N = N' := Subtype.ext (by
      rw [← realize_ker ⟨N, K, e⟩, ← realize_ker ⟨N', K', e'⟩, h])
    subst N'
    have hK : K = K' := by
      exact (realize_range ⟨N, K, e⟩).symm.trans
        ((congrArg MonoidHom.range h).trans (realize_range ⟨N, K', e'⟩))
    subst K'
    letI := N.property
    congr 2
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N.val x
    exact congrArg (fun f : G →* H => f g) h
  · intro f
    refine ⟨⟨⟨f.ker, inferInstance⟩, f.range, QuotientGroup.quotientKerEquivRange f⟩, ?_⟩
    ext g
    rfl

private lemma count {G H : Type} [Group G] [Group H] [Finite G] [Finite H] :
    Nat.card (G →* H) = quotientSubgroupCount G H := by
  classical
  letI := Fintype.ofFinite (NormalSubgroup G)
  letI := Fintype.ofFinite (Subgroup H)
  haveI (N : NormalSubgroup G) (K : Subgroup H) :
      Finite (letI := N.property; (G ⧸ N.val) ≃* K) := by
    letI := N.property
    exact Finite.of_injective (fun e : (G ⧸ N.val) ≃* K => e.toEquiv)
      fun a b h => MulEquiv.ext (fun x => congrFun (congrArg DFunLike.coe h) x)
  rw [← Nat.card_congr (Equiv.ofBijective _ (realize_bijective (G := G) (H := H)))]
  simp only [Factors, Nat.card_sigma]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_45772.main := by
  intro G H _ _ _ _
  rw [count (G := G) (H := H), count (G := H) (H := G)]
