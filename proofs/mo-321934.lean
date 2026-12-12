import OMAStatements.S_mo_321934

open OMA.S_mo_321934
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

namespace OMA.P_mo_321934

universe u

lemma finite_closed {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : s.Finite) (h : ∀ x ∈ s, IsClosed ({x} : Set X)) : IsClosed s := by
  have eq : (⋃ x ∈ s, ({x} : Set X)) = s := by ext; simp
  rw [← eq]
  exact hs.isClosed_biUnion h

end OMA.P_mo_321934

open OMA.P_mo_321934

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_321934.main := by
  classical
  intro k _ _ X C D f _ c d _ _ hfin hclosed
  let s : Set X := Set.range c ∩ Set.range d
  letI : Fintype s := hfin.fintype
  let K : CommRingCat := CommRingCat.of k
  let A : s → Scheme := fun _ => Spec K
  let Z : Scheme := ∐ A
  let p (x : s) : A x ⟶ X := pointOfClosedPoint f x.1 (hclosed x.1 x.2)
  let i : Z ⟶ X := Sigma.desc p
  have hi (x : s) : Sigma.ι A x ≫ i = p x := Sigma.ι_desc p x
  have hp (x : s) (y : A x) : i (sigmaMk A ⟨x, y⟩) = x.1 := by
    rw [sigmaMk_mk, ← Scheme.Hom.comp_apply, hi]
    exact pointOfClosedPoint_apply f x.1 (hclosed x.1 x.2) y
  have hr : Set.range i = s := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := (sigmaMk A).surjective y
      rw [hp]
      exact a.2
    · intro hx
      exact ⟨sigmaMk A ⟨⟨x, hx⟩, IsLocalRing.closedPoint k⟩, hp _ _⟩
  have hci : IsClosedImmersion i := by
    refine { stalkMap_surjective := ?_, isClosedEmbedding := ?_ }
    · intro z
      obtain ⟨⟨a, b⟩, rfl⟩ := (sigmaMk A).surjective z
      rw [sigmaMk_mk]
      have : IsClosedImmersion (p a) :=
        isClosedImmersion_of_comp_eq_id _ _ (pointOfClosedPoint_comp f a.1 (hclosed a.1 a.2))
      have h := (p a).stalkMap_surjective b
      rw [← hi, Scheme.Hom.stalkMap_comp] at h
      exact Function.Surjective.of_comp_left (f := (Sigma.ι A a).stalkMap b)
        h (ConcreteCategory.bijective_of_isIso ((Sigma.ι A a).stalkMap b)).1
    · apply IsClosedEmbedding.of_continuous_injective_isClosedMap i.continuous
      · intro y z hyz
        obtain ⟨⟨a, b⟩, rfl⟩ := (sigmaMk A).surjective y
        obtain ⟨⟨a', b'⟩, rfl⟩ := (sigmaMk A).surjective z
        rw [hp, hp] at hyz
        have e : a = a' := Subtype.ext hyz
        subst a'
        rw [Subsingleton.elim b b']
      · intro t _
        have hsub : i '' t ⊆ s := hr ▸ Set.image_subset_range i t
        exact finite_closed (hfin.subset hsub) (fun x hx => hclosed x (hsub hx))
  let P : CommRingCat := CommRingCat.of (s → k)
  let q : Z ⟶ Spec P := sigmaSpec (fun _ : s => K)
  haveI : IsIso q := inferInstanceAs (IsIso (sigmaSpec (fun _ : s => K)))
  have hred : AlgebraicGeometry.IsReduced Z := isReduced_of_isOpenImmersion q
  refine ⟨Z, i, hci, hred, hr, ?_, ?_⟩
  · haveI := LocallyOfFiniteType.isLocallyNoetherian f
    intro U
    haveI := IsLocallyNoetherian.component_noetherian U
    exact Ideal.fg_of_isNoetherianRing _
  · letI : Algebra k Γ(Z, ⊤) :=
      ((Scheme.ΓSpecIso K).inv ≫ (i ≫ f).appTop).hom.toAlgebra
    let δ : K ⟶ P := CommRingCat.ofHom (Pi.constRingHom s k)
    have hq : q ≫ Spec.map δ = i ≫ f := by
      apply Sigma.hom_ext
      intro a
      rw [← Category.assoc, ← Category.assoc, hi]
      change (Sigma.ι A a ≫ sigmaSpec (fun _ : s => K)) ≫ Spec.map δ = p a ≫ f
      rw [ι_sigmaSpec, ← Spec.map_comp, pointOfClosedPoint_comp]
      have hδ : δ ≫ CommRingCat.ofHom (Pi.evalRingHom (fun _ : s => k) a) = 𝟙 K := by
        ext x
        rfl
      rw [hδ, Spec.map_id]
    haveI : IsIso q.appTop := inferInstanceAs (IsIso (Scheme.Γ.map q.op))
    let e : P ≅ Γ(Z, ⊤) := (Scheme.ΓSpecIso P).symm ≪≫ asIso q.appTop
    have he : δ ≫ e.hom = (Scheme.ΓSpecIso K).inv ≫ (i ≫ f).appTop := by
      simp only [e, Iso.trans_hom, Iso.symm_hom, asIso_hom]
      rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
        ← Scheme.Hom.comp_appTop, hq]
    let E : (s → k) ≃ₐ[k] Γ(Z, ⊤) :=
      AlgEquiv.ofRingEquiv (f := e.commRingCatIsoToRingEquiv) fun x =>
        DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) x
    exact E.toLinearEquiv.finrank_eq.symm.trans
      ((Module.finrank_pi k).trans (Nat.card_eq_fintype_card).symm)
