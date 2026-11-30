import OMAStatements.S_mo_388698

namespace OMA.P_mo_388698

open OMA.S_mo_388698 CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

private lemma isPullback_component {S X : Scheme.{u}} (π : X ⟶ S) {G : Type u} (g : G) :
    IsPullback (component π g) π (pullback.snd π (structureMap S G))
      (Sigma.ι (fun _ : G => S) g) := by
  have houter : IsPullback (component π g ≫ pullback.fst π (structureMap S G)) π π
      (Sigma.ι (fun _ : G => S) g ≫ structureMap S G) := by
    have htop : component π g ≫ pullback.fst π (structureMap S G) = 𝟙 X :=
      pullback.lift_fst _ _ _
    have hbot : Sigma.ι (fun _ : G => S) g ≫ structureMap S G = 𝟙 S := by
      simp [structureMap]
    rw [htop, hbot]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  have hright : IsPullback (pullback.fst π (structureMap S G))
      (pullback.snd π (structureMap S G)) π (structureMap S G) :=
    IsPullback.of_hasPullback π (structureMap S G)
  have hcomm : component π g ≫ pullback.snd π (structureMap S G) =
      π ≫ Sigma.ι (fun _ : G => S) g :=
    pullback.lift_snd _ _ _
  exact IsPullback.of_right houter hcomm hright

private lemma isOpenImmersion_component {S X : Scheme.{u}} (π : X ⟶ S) {G : Type u} (g : G) :
    IsOpenImmersion (component π g) := by
  have hpb := isPullback_component π g
  have hcomp : hpb.isoPullback.hom ≫
      pullback.fst (pullback.snd π (structureMap S G)) (Sigma.ι (fun _ : G => S) g) =
      component π g := by
    simp
  rw [← hcomp]
  infer_instance

private lemma opensRange_component {S X : Scheme.{u}} (π : X ⟶ S) {G : Type u} (g : G)
    [IsOpenImmersion (component π g)] :
    (component π g).opensRange =
      (pullback.snd π (structureMap S G)) ⁻¹ᵁ (Sigma.ι (fun _ : G => S) g).opensRange := by
  have hpb := isPullback_component π g
  have hcomp : hpb.isoPullback.hom ≫
      pullback.fst (pullback.snd π (structureMap S G)) (Sigma.ι (fun _ : G => S) g) =
      component π g := by
    simp
  have hcomp_range :
      (hpb.isoPullback.hom ≫
        pullback.fst (pullback.snd π (structureMap S G)) (Sigma.ι (fun _ : G => S) g)).opensRange =
      (component π g).opensRange := by
    apply TopologicalSpace.Opens.ext
    simp [hcomp]
  rw [← hcomp_range, Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_pullbackFst]

private noncomputable def isColimit_component {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u) :
    IsColimit (Cofan.mk (pullback π (structureMap S G)) (component π)) := by
  haveI : ∀ g : G, IsOpenImmersion (component π g) := fun g => isOpenImmersion_component π g
  have hcov : ⨆ g : G, (component π g).opensRange = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨⟨g, s⟩, hs⟩ := (sigmaMk (fun _ : G => S)).surjective
      (pullback.snd π (structureMap S G) z)
    rw [sigmaMk_mk] at hs
    have hz : z ∈ (component π g).opensRange := by
      rw [opensRange_component]
      exact ⟨s, hs⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨g, hz⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun g : G => (component π g).opensRange) := by
    intro g h hne
    rw [Function.onFun_apply, opensRange_component, opensRange_component,
      disjoint_iff, TopologicalSpace.Opens.ext_iff]
    ext z
    simp only [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot,
      Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hg hh
    have hdj := disjoint_opensRange_sigmaι (fun _ : G => S) g h hne
    have hbot : ((Sigma.ι (fun _ : G => S) g).opensRange ⊓
        (Sigma.ι (fun _ : G => S) h).opensRange : TopologicalSpace.Opens _) = ⊥ :=
      disjoint_iff.mp hdj
    have hmem : pullback.snd π (structureMap S G) z ∈
        ((Sigma.ι (fun _ : G => S) g).opensRange ⊓
          (Sigma.ι (fun _ : G => S) h).opensRange : TopologicalSpace.Opens _) := ⟨hg, hh⟩
    rw [hbot] at hmem
    exact hmem
  exact Classical.choice (nonempty_isColimit_cofanMk_of (component π) hcov hdisj)

end OMA.P_mo_388698

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_388698.main := by
  intro S X π G _ _
  let hc := OMA.P_mo_388698.isColimit_component π G
  have hfac : ∀ (f : G → (X ⟶ X)) (g : G),
      OMA.S_mo_388698.component π g ≫ hc.desc (CategoryTheory.Limits.Cofan.mk X f) = f g :=
    fun f g => hc.fac (CategoryTheory.Limits.Cofan.mk X f) ⟨g⟩
  have hhom_ext : ∀ {Y : AlgebraicGeometry.Scheme} {u v : CategoryTheory.Limits.pullback π
      (OMA.S_mo_388698.structureMap S G) ⟶ Y},
      (∀ g : G, OMA.S_mo_388698.component π g ≫ u = OMA.S_mo_388698.component π g ≫ v) → u = v := by
    intro Y u v h
    exact hc.hom_ext fun ⟨g⟩ => h g
  have hcf : ∀ g : G, OMA.S_mo_388698.component π g ≫
      pullback.fst π (OMA.S_mo_388698.structureMap S G) = 𝟙 X :=
    fun g => pullback.lift_fst _ _ _
  let toAct : (G →* CategoryTheory.Aut (CategoryTheory.Over.mk π)) →
      OMA.S_mo_388698.SchemeAction π G := fun ρ =>
    let a := hc.desc (CategoryTheory.Limits.Cofan.mk X (fun g => (ρ g).hom.left))
    ⟨a,
      hhom_ext fun g => by
        have hw : (ρ g).hom.left ≫ π = π := CategoryTheory.Over.w (ρ g).hom
        rw [← CategoryTheory.Category.assoc, hfac, hw, ← CategoryTheory.Category.assoc,
            hcf g, CategoryTheory.Category.id_comp],
      by
        rw [hfac, map_one]
        rfl,
      fun g h => by
        rw [hfac, hfac, hfac, map_mul]
        rfl⟩
  let ofAct : OMA.S_mo_388698.SchemeAction π G →
      (G →* CategoryTheory.Aut (CategoryTheory.Over.mk π)) := fun act =>
    let mor : G → (CategoryTheory.Over.mk π ⟶ CategoryTheory.Over.mk π) := fun g =>
      CategoryTheory.Over.homMk (OMA.S_mo_388698.component π g ≫ act.val) (by
        change (OMA.S_mo_388698.component π g ≫ act.val) ≫ π = π
        rw [CategoryTheory.Category.assoc, act.2.1, ← CategoryTheory.Category.assoc,
            hcf g, CategoryTheory.Category.id_comp])
    { toFun := fun g =>
        { hom := mor g
          inv := mor g⁻¹
          hom_inv_id := by
            ext
            change (OMA.S_mo_388698.component π g ≫ act.val) ≫
              (OMA.S_mo_388698.component π g⁻¹ ≫ act.val) = 𝟙 X
            rw [← act.2.2.2 g⁻¹ g, inv_mul_cancel, act.2.2.1]
          inv_hom_id := by
            ext
            change (OMA.S_mo_388698.component π g⁻¹ ≫ act.val) ≫
              (OMA.S_mo_388698.component π g ≫ act.val) = 𝟙 X
            rw [← act.2.2.2 g g⁻¹, mul_inv_cancel, act.2.2.1] }
      map_one' := by
        apply CategoryTheory.Iso.ext
        ext
        exact act.2.2.1
      map_mul' := fun g h => by
        apply CategoryTheory.Iso.ext
        ext
        exact act.2.2.2 g h }
  refine ⟨{
    toFun := toAct
    invFun := ofAct
    left_inv := fun ρ => by
      ext g
      exact hfac (fun g => (ρ g).hom.left) g
    right_inv := fun act => by
      apply Subtype.ext
      exact hhom_ext fun g => hfac (fun g => (ofAct act g).hom.left) g }, fun ρ g => ?_⟩
  exact hfac (fun g => (ρ g).hom.left) g
