import OMAStatements.S_mo_388698

namespace OMA.P_mo_388698

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OMA.S_mo_388698

universe u

private noncomputable abbrev coverPB {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u) :
    (pullback π (structureMap S G)).OpenCover :=
  Scheme.Pullback.openCoverOfRight (sigmaOpenCover (fun _ : G => S)) π (structureMap S G)

private def toG {S X : Scheme.{u}} {π : X ⟶ S} {G : Type u} (i : (coverPB π G).I₀) : G := i

private def fromG {S X : Scheme.{u}} (π : X ⟶ S) {G : Type u} (g : G) : (coverPB π G).I₀ := g

private lemma sigma_f_eq {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u)
    (i : (coverPB π G).I₀) :
    (sigmaOpenCover (fun _ : G => S)).f i = Sigma.ι (fun _ : G => S) (toG i) :=
  sigmaOpenCover_f (fun _ : G => S) (toG i)

private lemma sigma_f_comp {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u)
    (i : (coverPB π G).I₀) :
    (sigmaOpenCover (fun _ : G => S)).f i ≫ structureMap S G = 𝟙 S :=
  (congrArg (· ≫ structureMap S G) (sigma_f_eq π G i)).trans
    (Sigma.ι_desc (fun _ : G => 𝟙 S) (toG i))

private lemma coverPB_f_eq {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u)
    (i : (coverPB π G).I₀) :
    (coverPB π G).f i =
      pullback.map π ((sigmaOpenCover (fun _ : G => S)).f i ≫ structureMap S G)
        π (structureMap S G) (𝟙 X) ((sigmaOpenCover (fun _ : G => S)).f i) (𝟙 S)
        (by simp) (by simp) := by
  dsimp only [coverPB]
  erw [Scheme.Pullback.openCoverOfRight_f]

private lemma coverPB_f_fst {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u)
    (i : (coverPB π G).I₀) :
    (coverPB π G).f i ≫ pullback.fst π (structureMap S G) =
      pullback.fst π ((sigmaOpenCover (fun _ : G => S)).f i ≫ structureMap S G) := by
  erw [coverPB_f_eq π G i]
  dsimp only [pullback.map]
  erw [pullback.lift_fst, Category.comp_id]

private lemma coverPB_f_snd {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u)
    (i : (coverPB π G).I₀) :
    (coverPB π G).f i ≫ pullback.snd π (structureMap S G) =
      pullback.snd π ((sigmaOpenCover (fun _ : G => S)).f i ≫ structureMap S G) ≫
        (sigmaOpenCover (fun _ : G => S)).f i := by
  erw [coverPB_f_eq π G i]
  dsimp only [pullback.map]
  erw [pullback.lift_snd]

private noncomputable def toPiece {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u)
    (i : (coverPB π G).I₀) : (coverPB π G).X i ⟶ X :=
  (coverPB π G).f i ≫ pullback.fst π (structureMap S G)

private noncomputable def fromPiece {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u)
    (i : (coverPB π G).I₀) : X ⟶ (coverPB π G).X i :=
  pullback.lift (𝟙 X) π
    ((Category.id_comp π).trans
      ((Category.comp_id π).symm.trans (congrArg (π ≫ ·) (sigma_f_comp π G i).symm)))

private lemma fromPiece_coverPB_f {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u)
    (i : (coverPB π G).I₀) :
    fromPiece π G i ≫ (coverPB π G).f i = component π (toG i) := by
  apply pullback.hom_ext
  · erw [Category.assoc, coverPB_f_fst π G i, fromPiece, pullback.lift_fst, component,
      pullback.lift_fst]
  · erw [Category.assoc, coverPB_f_snd π G i, ← Category.assoc, fromPiece, pullback.lift_snd,
      component, pullback.lift_snd, sigma_f_eq π G i]
    rfl

private lemma toPiece_fromPiece {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u)
    (i : (coverPB π G).I₀) :
    toPiece π G i ≫ fromPiece π G i = 𝟙 ((coverPB π G).X i) := by
  apply pullback.hom_ext
  · erw [Category.assoc, fromPiece, pullback.lift_fst, Category.comp_id, Category.id_comp]
    exact coverPB_f_fst π G i
  · erw [Category.assoc, fromPiece, pullback.lift_snd, Category.id_comp, toPiece, Category.assoc,
      pullback.condition]
    erw [← Category.assoc, coverPB_f_snd π G i, Category.assoc]
    exact (congrArg (pullback.snd π
      ((sigmaOpenCover (fun _ : G => S)).f i ≫ structureMap S G) ≫ ·)
      (sigma_f_comp π G i)).trans (Category.comp_id _)

private lemma fromPiece_toPiece {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u)
    (i : (coverPB π G).I₀) :
    fromPiece π G i ≫ toPiece π G i = 𝟙 X := by
  rw [toPiece, ← Category.assoc, fromPiece_coverPB_f π G i, component, pullback.lift_fst]

private lemma coverPB_f_pullback_eq {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u)
    (i : (coverPB π G).I₀) :
    pullback.fst ((coverPB π G).f i) ((coverPB π G).f i) =
      pullback.snd ((coverPB π G).f i) ((coverPB π G).f i) := by
  have hret : (coverPB π G).f i ≫ (pullback.fst π (structureMap S G) ≫ fromPiece π G i) = 𝟙 _ := by
    rw [← Category.assoc]
    exact toPiece_fromPiece π G i
  have hc := pullback.condition (f := (coverPB π G).f i) (g := (coverPB π G).f i)
  have h1 := congrArg (· ≫ (pullback.fst π (structureMap S G) ≫ fromPiece π G i)) hc
  simpa [Category.assoc, hret] using h1

private lemma isEmpty_overlap {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u)
    (i₁ i₂ : (coverPB π G).I₀) (hne : i₁ ≠ i₂) :
    IsEmpty ↥(pullback ((coverPB π G).f i₁) ((coverPB π G).f i₂)) := by
  classical
  refine ⟨fun x => ?_⟩
  have hneG : toG i₁ ≠ toG i₂ := hne
  let P := pullback ((coverPB π G).f i₁) ((coverPB π G).f i₂)
  let R₁ : CommRingCat.{u} := CommRingCat.of (ULift.{u} ℤ)
  let R₂ : CommRingCat.{u} := CommRingCat.of (ULift.{u} ℤ × ULift.{u} ℤ)
  let toGamma : R₁ ⟶ Scheme.Γ.obj (Opposite.op S) :=
    CommRingCat.ofHom
      { toFun := fun n => (n.down : Scheme.Γ.obj (Opposite.op S))
        map_one' := Int.cast_one
        map_mul' := fun _ _ => Int.cast_mul _ _
        map_zero' := Int.cast_zero
        map_add' := fun _ _ => Int.cast_add _ _ }
  let toR₁ : S ⟶ Scheme.Spec.obj (Opposite.op R₁) :=
    S.toSpecΓ ≫ Scheme.Spec.map (Quiver.Hom.op toGamma)
  let fstHom : R₂ ⟶ R₁ :=
    CommRingCat.ofHom
      { toFun := Prod.fst
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  let sndHom : R₂ ⟶ R₁ :=
    CommRingCat.ofHom
      { toFun := Prod.snd
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  let u₁ : S ⟶ Scheme.Spec.obj (Opposite.op R₂) :=
    toR₁ ≫ Scheme.Spec.map (Quiver.Hom.op fstHom)
  let u₂ : S ⟶ Scheme.Spec.obj (Opposite.op R₂) :=
    toR₁ ≫ Scheme.Spec.map (Quiver.Hom.op sndHom)
  let χ : (∐ fun _ : G => S) ⟶ Scheme.Spec.obj (Opposite.op R₂) :=
    Sigma.desc (fun g => if g = toG i₁ then u₁ else u₂)
  let k₁ : P ⟶ S :=
    pullback.fst ((coverPB π G).f i₁) ((coverPB π G).f i₂) ≫
      pullback.snd π ((sigmaOpenCover (fun _ : G => S)).f i₁ ≫ structureMap S G)
  let k₂ : P ⟶ S :=
    pullback.snd ((coverPB π G).f i₁) ((coverPB π G).f i₂) ≫
      pullback.snd π ((sigmaOpenCover (fun _ : G => S)).f i₂ ≫ structureMap S G)
  have hk : k₁ ≫ Sigma.ι (fun _ : G => S) (toG i₁) =
      k₂ ≫ Sigma.ι (fun _ : G => S) (toG i₂) := by
    have h1 : k₁ ≫ Sigma.ι (fun _ : G => S) (toG i₁) =
        pullback.fst ((coverPB π G).f i₁) ((coverPB π G).f i₂) ≫
          (coverPB π G).f i₁ ≫ pullback.snd π (structureMap S G) := by
      dsimp only [k₁]
      erw [coverPB_f_snd π G i₁, Category.assoc]
    have h2 : k₂ ≫ Sigma.ι (fun _ : G => S) (toG i₂) =
        pullback.snd ((coverPB π G).f i₁) ((coverPB π G).f i₂) ≫
          (coverPB π G).f i₂ ≫ pullback.snd π (structureMap S G) := by
      dsimp only [k₂]
      erw [coverPB_f_snd π G i₂, Category.assoc]
    rw [h1, h2, ← Category.assoc, ← Category.assoc, pullback.condition]
  have hχ₁ : Sigma.ι (fun _ : G => S) (toG i₁) ≫ χ = u₁ := by
    simp [χ]
  have hχ₂ : Sigma.ι (fun _ : G => S) (toG i₂) ≫ χ = u₂ := by
    simp [χ, hneG.symm]
  have hspec : (k₁ ≫ toR₁) ≫ Scheme.Spec.map (Quiver.Hom.op fstHom) =
      (k₂ ≫ toR₁) ≫ Scheme.Spec.map (Quiver.Hom.op sndHom) := by
    calc
      (k₁ ≫ toR₁) ≫ Scheme.Spec.map (Quiver.Hom.op fstHom)
          = k₁ ≫ u₁ := by rw [Category.assoc]
      _ = k₁ ≫ (Sigma.ι (fun _ : G => S) (toG i₁) ≫ χ) := by rw [hχ₁]
      _ = (k₁ ≫ Sigma.ι (fun _ : G => S) (toG i₁)) ≫ χ := by rw [Category.assoc]
      _ = (k₂ ≫ Sigma.ι (fun _ : G => S) (toG i₂)) ≫ χ := by rw [hk]
      _ = k₂ ≫ (Sigma.ι (fun _ : G => S) (toG i₂) ≫ χ) := by rw [Category.assoc]
      _ = k₂ ≫ u₂ := by rw [hχ₂]
      _ = (k₂ ≫ toR₁) ≫ Scheme.Spec.map (Quiver.Hom.op sndHom) := by rw [Category.assoc]
  have hbase : ((k₁ ≫ toR₁) ≫ Scheme.Spec.map (Quiver.Hom.op fstHom)).base x =
      ((k₂ ≫ toR₁) ≫ Scheme.Spec.map (Quiver.Hom.op sndHom)).base x :=
    congrArg (fun φ => φ.base x) hspec
  let p₁ : PrimeSpectrum R₁ := (k₁ ≫ toR₁).base x
  let p₂ : PrimeSpectrum R₁ := (k₂ ≫ toR₁).base x
  have hmem₂ : ((⟨1⟩ : ULift.{u} ℤ), (⟨0⟩ : ULift.{u} ℤ)) ∈
      (((k₂ ≫ toR₁) ≫ Scheme.Spec.map (Quiver.Hom.op sndHom)).base x).asIdeal := by
    change sndHom ((⟨1⟩ : ULift.{u} ℤ), (⟨0⟩ : ULift.{u} ℤ)) ∈ p₂.asIdeal
    change (⟨0⟩ : ULift.{u} ℤ) ∈ p₂.asIdeal
    exact p₂.asIdeal.zero_mem
  rw [← hbase] at hmem₂
  have hmem₁ : (1 : R₁) ∈ p₁.asIdeal := by
    change fstHom ((⟨1⟩ : ULift.{u} ℤ), (⟨0⟩ : ULift.{u} ℤ)) ∈ p₁.asIdeal at hmem₂
    exact hmem₂
  exact p₁.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem₁ isUnit_one)

private noncomputable def glueMap {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u)
    (f : G → (X ⟶ X)) : pullback π (structureMap S G) ⟶ X :=
  Scheme.Cover.glueMorphisms (coverPB π G) (fun i => toPiece π G i ≫ f (toG i)) (by
    intro i₁ i₂
    by_cases h : i₁ = i₂
    · subst h
      rw [coverPB_f_pullback_eq π G i₁]
    · obtain ⟨hinit⟩ :=
        AlgebraicGeometry.isInitial_iff_isEmpty.mpr (isEmpty_overlap π G i₁ i₂ h)
      exact hinit.hom_ext _ _)

private lemma coverPB_f_glueMap {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u)
    (f : G → (X ⟶ X)) (i : (coverPB π G).I₀) :
    (coverPB π G).f i ≫ glueMap π G f = toPiece π G i ≫ f (toG i) := by
  dsimp only [glueMap]
  apply Scheme.Cover.ι_glueMorphisms

private lemma component_glueMap {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u)
    (f : G → (X ⟶ X)) (g : G) :
    component π g ≫ glueMap π G f = f g := by
  change component π (toG (fromG π g)) ≫ glueMap π G f = f (toG (fromG π g))
  rw [← fromPiece_coverPB_f π G (fromG π g), Category.assoc, coverPB_f_glueMap π G f (fromG π g),
    ← Category.assoc, fromPiece_toPiece π G (fromG π g), Category.id_comp]

private lemma coverPB_hom_ext {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u)
    {Y : Scheme.{u}} (φ₁ φ₂ : pullback π (structureMap S G) ⟶ Y)
    (h : ∀ i : (coverPB π G).I₀, (coverPB π G).f i ≫ φ₁ = (coverPB π G).f i ≫ φ₂) : φ₁ = φ₂ :=
  Scheme.Cover.hom_ext (coverPB π G) φ₁ φ₂ h

private lemma aut_mul_hom_left {C : Type*} [Category C] {S : C} {X : Over S}
    (α β : CategoryTheory.Aut X) : (α * β).hom.left = β.hom.left ≫ α.hom.left := rfl

private noncomputable def toAction {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u) [Group G]
    (ρ : G →* CategoryTheory.Aut (Over.mk π)) : SchemeAction π G :=
  ⟨glueMap π G (fun g => (ρ g).hom.left),
    by
      apply coverPB_hom_ext π G
      intro i
      rw [← Category.assoc, coverPB_f_glueMap π G _ i, Category.assoc]
      have hw : (ρ (toG i)).hom.left ≫ π = π := (ρ (toG i)).hom.w
      rw [hw]
      rfl,
    by
      rw [component_glueMap, ρ.map_one]
      rfl,
    by
      intro g h
      rw [component_glueMap, component_glueMap, component_glueMap, ρ.map_mul, aut_mul_hom_left]⟩

private noncomputable def ofAction {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u) [Group G]
    (act : SchemeAction π G) : G →* CategoryTheory.Aut (Over.mk π) where
  toFun g :=
    { hom := Over.homMk (component π g ≫ act.1) (by
        dsimp only [Over.mk_hom]
        rw [Category.assoc, act.2.1, ← Category.assoc, component, pullback.lift_fst]
        simp)
      inv := Over.homMk (component π g⁻¹ ≫ act.1) (by
        dsimp only [Over.mk_hom]
        rw [Category.assoc, act.2.1, ← Category.assoc, component, pullback.lift_fst]
        simp)
      hom_inv_id := by
        ext
        simp only [Over.comp_left, Over.homMk_left, Over.id_left, Over.mk_left]
        rw [← act.2.2.2 g⁻¹ g, inv_mul_cancel, act.2.2.1]
      inv_hom_id := by
        ext
        simp only [Over.comp_left, Over.homMk_left, Over.id_left, Over.mk_left]
        rw [← act.2.2.2 g g⁻¹, mul_inv_cancel, act.2.2.1] }
  map_one' := by
    ext
    exact act.2.2.1
  map_mul' g h := by
    ext
    exact act.2.2.2 g h

private lemma right_inv_eq {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u) [Group G]
    (act : SchemeAction π G) : toAction π G (ofAction π G act) = act := by
  apply Subtype.ext
  apply coverPB_hom_ext π G
  intro i
  dsimp only [toAction]
  rw [coverPB_f_glueMap]
  change toPiece π G i ≫ (component π (toG i) ≫ act.1) = (coverPB π G).f i ≫ act.1
  rw [← Category.assoc, ← fromPiece_coverPB_f π G i, ← Category.assoc, toPiece_fromPiece π G i,
    Category.id_comp]

end OMA.P_mo_388698

/-- Constructs the canonical equivalence between group homomorphisms `G →* Aut(X/S)` and
scheme action morphisms `X ×_S (∐_{g ∈ G} S) ⟶ X`. -/
theorem OMA.solution : type_of% @OMA.S_mo_388698.main := by
  intro S X π G _ _
  refine
    ⟨{ toFun := OMA.P_mo_388698.toAction π G
       invFun := OMA.P_mo_388698.ofAction π G
       left_inv := by
         intro ρ
         ext g
         exact OMA.P_mo_388698.component_glueMap π G (fun k => (ρ k).hom.left) g
       right_inv := OMA.P_mo_388698.right_inv_eq π G },
     by
       intro ρ g
       exact OMA.P_mo_388698.component_glueMap π G (fun k => (ρ k).hom.left) g⟩
