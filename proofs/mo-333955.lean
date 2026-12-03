import OMAStatements.S_mo_333955
import Mathlib

namespace OMA.S_mo_333955.Proof

open CategoryTheory Opposite Limits MonoidalCategory CartesianMonoidalCategory MonObj

section Helpers

variable {D : Type} [SmallCategory D] (J : GrothendieckTopology D)

private noncomputable instance instBraidedSheaf :
    @BraidedCategory (Sheaf J Type) _
      (inferInstance : CartesianMonoidalCategory (Sheaf J Type)).toMonoidalCategory :=
  @BraidedCategory.ofCartesianMonoidalCategory (Sheaf J Type) _ _

private noncomputable abbrev constZ : Dᵒᵖ ⥤ AddCommGrpCat.{0} :=
  (Functor.const Dᵒᵖ).obj (AddCommGrpCat.of ℤ)

private noncomputable abbrev sheavedZ : Dᵒᵖ ⥤ AddCommGrpCat.{0} :=
  sheafify J (constZ (D := D))

private lemma sheavedZ_isSheaf :
    Presheaf.IsSheaf J (sheavedZ J ⋙ forget AddCommGrpCat.{0}) := by
  rw [← Presheaf.isSheaf_iff_isSheaf_forget]
  exact ((presheafToSheaf J AddCommGrpCat.{0}).obj (constZ (D := D))).property

private noncomputable def sheavedZSheaf : Sheaf J Type :=
  ⟨sheavedZ J ⋙ forget AddCommGrpCat.{0}, sheavedZ_isSheaf J⟩

private noncomputable instance instGrpSheavedZ : GrpObj (sheavedZSheaf J) where
  one := ⟨{
    app := fun X => TypeCat.ofHom (fun (_ : PUnit) => (0 : (sheavedZ J).obj X))
    naturality := fun X Y f => by
      ext p
      change (0 : (sheavedZ J).obj Y) = ((sheavedZ J).map f) (0 : (sheavedZ J).obj X)
      exact (map_zero _).symm }⟩
  mul := ⟨{
    app := fun X => TypeCat.ofHom (fun (p : (sheavedZ J).obj X × (sheavedZ J).obj X) => p.1 + p.2)
    naturality := fun X Y f => by
      ext p
      let a : (sheavedZ J).obj X := p.1
      let b : (sheavedZ J).obj X := p.2
      change ((sheavedZ J).map f) a + ((sheavedZ J).map f) b = ((sheavedZ J).map f) (a + b)
      exact (map_add _ a b).symm }⟩
  inv := ⟨{
    app := fun X => TypeCat.ofHom (fun (x : (sheavedZ J).obj X) => -x)
    naturality := fun X Y f => by
      ext x
      let a : (sheavedZ J).obj X := x
      change -((sheavedZ J).map f) a = ((sheavedZ J).map f) (-a)
      exact (map_neg _ a).symm }⟩
  one_mul := by
    apply Sheaf.hom_ext
    ext X p
    let b : (sheavedZ J).obj X := p.2
    change (0 : (sheavedZ J).obj X) + b = b
    exact zero_add b
  mul_one := by
    apply Sheaf.hom_ext
    ext X p
    let a : (sheavedZ J).obj X := p.1
    change a + (0 : (sheavedZ J).obj X) = a
    exact add_zero a
  mul_assoc := by
    apply Sheaf.hom_ext
    ext X p
    let a : (sheavedZ J).obj X := p.1.1
    let b : (sheavedZ J).obj X := p.1.2
    let c : (sheavedZ J).obj X := p.2
    change a + b + c = a + (b + c)
    exact add_assoc a b c
  left_inv := by
    apply Sheaf.hom_ext
    ext X x
    let a : (sheavedZ J).obj X := x
    change -a + a = (0 : (sheavedZ J).obj X)
    exact neg_add_cancel a
  right_inv := by
    apply Sheaf.hom_ext
    ext X x
    let a : (sheavedZ J).obj X := x
    change a + -a = (0 : (sheavedZ J).obj X)
    exact add_neg_cancel a

private noncomputable instance instCommMonSheavedZ :
    @IsCommMonObj (Sheaf J Type) _
      (inferInstance : CartesianMonoidalCategory (Sheaf J Type)).toMonoidalCategory
      (instBraidedSheaf J) (sheavedZSheaf J) (instGrpSheavedZ J).toMonObj where
  mul_comm := by
    apply Sheaf.hom_ext
    ext X p
    let a : (sheavedZ J).obj X := p.1
    let b : (sheavedZ J).obj X := p.2
    change b + a = a + b
    exact add_comm b a

private lemma exponent_two_of_equiv
    (e : ModuleCat.{0} (ZMod 2) ≌ CommGrp (Sheaf J Type)) :
    ∀ (U : D) (x : (sheavedZ J).obj (op U)), x + x = 0 := by
  let S : Sheaf J Type := sheavedZSheaf J
  let A : CommGrp (Sheaf J Type) := ⟨S⟩
  let A2 : CommGrp (Sheaf J Type) := ⟨S ⊗ S⟩
  let p₁ : A2 ⟶ A := InducedCategory.homMk (Grp.homMk'' (fst S S))
  let p₂ : A2 ⟶ A := InducedCategory.homMk (Grp.homMk'' (snd S S))
  let ηS : 𝟙_ (Sheaf J Type) ⟶ S := (instGrpSheavedZ J).one
  let μS : S ⊗ S ⟶ S := (instGrpSheavedZ J).mul
  let z : A ⟶ A := InducedCategory.homMk (Grp.homMk'' (toUnit S ≫ ηS)
    (by apply Sheaf.hom_ext; ext X _; rfl)
    (by
      apply Sheaf.hom_ext; ext X _
      change (0 : (sheavedZ J).obj X) = (0 : (sheavedZ J).obj X) + 0
      exact (add_zero 0).symm))
  let i₁ : A ⟶ A2 := InducedCategory.homMk (Grp.homMk'' (lift (𝟙 S) (toUnit S ≫ ηS))
    (by apply Sheaf.hom_ext; ext X _; rfl)
    (by
      apply Sheaf.hom_ext; ext X p
      let a : (sheavedZ J).obj X := p.1
      let b : (sheavedZ J).obj X := p.2
      change (a + b, (0 : (sheavedZ J).obj X)) = (a + b, (0 : (sheavedZ J).obj X) + 0)
      rw [add_zero]))
  let i₂ : A ⟶ A2 := InducedCategory.homMk (Grp.homMk'' (lift (toUnit S ≫ ηS) (𝟙 S))
    (by apply Sheaf.hom_ext; ext X _; rfl)
    (by
      apply Sheaf.hom_ext; ext X p
      let a : (sheavedZ J).obj X := p.1
      let b : (sheavedZ J).obj X := p.2
      change ((0 : (sheavedZ J).obj X), a + b) = ((0 : (sheavedZ J).obj X) + 0, a + b)
      rw [add_zero]))
  let d : A ⟶ A2 := InducedCategory.homMk (Grp.homMk'' (lift (𝟙 S) (𝟙 S))
    (by apply Sheaf.hom_ext; ext X _; rfl)
    (by apply Sheaf.hom_ext; ext X _; rfl))
  let m : A2 ⟶ A := InducedCategory.homMk (Grp.homMk'' μS
    (by
      apply Sheaf.hom_ext; ext X _
      change (0 : (sheavedZ J).obj X) + 0 = 0
      exact add_zero 0)
    (by
      apply Sheaf.hom_ext; ext X p
      let a : (sheavedZ J).obj X := p.1.1
      let b : (sheavedZ J).obj X := p.1.2
      let c : (sheavedZ J).obj X := p.2.1
      let e' : (sheavedZ J).obj X := p.2.2
      change (a + c) + (b + e') = (a + b) + (c + e')
      exact add_add_add_comm a c b e'))
  have hfan : IsLimit (BinaryFan.mk p₁ p₂) :=
    BinaryFan.IsLimit.mk _
      (fun {T} f g => InducedCategory.homMk (Grp.homMk'' (lift f.hom.hom.hom g.hom.hom.hom)))
      (fun f g => by apply CommGrp.hom_ext; exact lift_fst _ _)
      (fun f g => by apply CommGrp.hom_ext; exact lift_snd _ _)
      (fun f g h h1 h2 => by
        apply CommGrp.hom_ext
        apply CartesianMonoidalCategory.hom_ext
        · simpa [p₁] using congrArg (fun k : _ ⟶ A => k.hom.hom.hom) h1
        · simpa [p₂] using congrArg (fun k : _ ⟶ A => k.hom.hom.hom) h2)
  have hterm : IsTerminal (CommGrp.trivial (Sheaf J Type)) :=
    IsTerminal.ofUniqueHom (fun B => InducedCategory.homMk (Grp.homMk'' (toUnit B.X)))
      (fun B f => by apply CommGrp.hom_ext; exact toUnit_unique _ _)
  let z₁ : A ⟶ CommGrp.trivial (Sheaf J Type) := InducedCategory.homMk (Grp.homMk'' (toUnit S))
  let z₂ : CommGrp.trivial (Sheaf J Type) ⟶ A := InducedCategory.homMk (Grp.homMk'' ηS
    (by apply Sheaf.hom_ext; ext X _; rfl)
    (by
      apply Sheaf.hom_ext; ext X _
      change (0 : (sheavedZ J).obj X) = (0 : (sheavedZ J).obj X) + 0
      exact (add_zero 0).symm))
  have hz_fac : z = z₁ ≫ z₂ := by
    apply CommGrp.hom_ext; rfl
  have hz_zero : e.inverse.map z = 0 := by
    rw [hz_fac, Functor.map_comp]
    have hlimT := isLimitOfPreserves e.inverse hterm
    have ht : IsTerminal (e.inverse.obj (CommGrp.trivial (Sheaf J Type))) :=
      IsTerminal.ofUniqueHom
        (fun Y => hlimT.lift ⟨Y, { app := fun j => j.as.elim, naturality := fun j => j.as.elim }⟩)
        (fun Y f => hlimT.uniq ⟨Y, { app := fun j => j.as.elim, naturality := fun j => j.as.elim }⟩
          f (fun j => j.as.elim))
    have h0 : IsZero (e.inverse.obj (CommGrp.trivial (Sheaf J Type))) :=
      (Limits.isZero_zero _).of_iso (ht.uniqueUpToIso (Limits.isZero_zero _).isTerminal)
    have hz1 : e.inverse.map z₁ = 0 := h0.eq_of_tgt _ _
    rw [hz1, zero_comp]
  have hlim := isLimitOfPreserves e.inverse hfan
  have hd_eq : e.inverse.map d = e.inverse.map i₁ + e.inverse.map i₂ := by
    apply hlim.hom_ext
    rintro ⟨j⟩
    cases j with
    | left =>
      change e.inverse.map d ≫ e.inverse.map p₁ =
        (e.inverse.map i₁ + e.inverse.map i₂) ≫ e.inverse.map p₁
      rw [Preadditive.add_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      have h1 : d ≫ p₁ = 𝟙 A := by apply CommGrp.hom_ext; exact lift_fst _ _
      have h2 : i₁ ≫ p₁ = 𝟙 A := by apply CommGrp.hom_ext; exact lift_fst _ _
      have h3 : i₂ ≫ p₁ = z := by apply CommGrp.hom_ext; exact lift_fst _ _
      rw [h1, h2, h3, hz_zero, add_zero]
    | right =>
      change e.inverse.map d ≫ e.inverse.map p₂ =
        (e.inverse.map i₁ + e.inverse.map i₂) ≫ e.inverse.map p₂
      rw [Preadditive.add_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      have h1 : d ≫ p₂ = 𝟙 A := by apply CommGrp.hom_ext; exact lift_snd _ _
      have h2 : i₁ ≫ p₂ = z := by apply CommGrp.hom_ext; exact lift_snd _ _
      have h3 : i₂ ≫ p₂ = 𝟙 A := by apply CommGrp.hom_ext; exact lift_snd _ _
      rw [h1, h2, h3, hz_zero, zero_add]
  have hdm : e.inverse.map (d ≫ m) = e.inverse.map z := by
    rw [Functor.map_comp, hd_eq, Preadditive.add_comp, ← Functor.map_comp, ← Functor.map_comp]
    have h1 : i₁ ≫ m = 𝟙 A := by
      apply CommGrp.hom_ext
      apply Sheaf.hom_ext
      ext X x
      let a : (sheavedZ J).obj X := x
      change a + (0 : (sheavedZ J).obj X) = a
      exact add_zero a
    have h2 : i₂ ≫ m = 𝟙 A := by
      apply CommGrp.hom_ext
      apply Sheaf.hom_ext
      ext X x
      let a : (sheavedZ J).obj X := x
      change (0 : (sheavedZ J).obj X) + a = a
      exact zero_add a
    rw [h1, h2, CategoryTheory.Functor.map_id, hz_zero]
    ext v
    change v + v = 0
    have h2v : (2 : ZMod 2) • v = 0 := by
      have h20 : (2 : ZMod 2) = 0 := rfl
      rw [h20, zero_smul]
    simpa [two_smul] using h2v
  have hdm' : d ≫ m = z := e.inverse.map_injective hdm
  intro U x
  have hx := congrArg (fun k : A ⟶ A => k.hom.hom.hom.hom.app (op U) x) hdm'
  exact hx

private lemma bot_mem_of_equiv
    (e : ModuleCat.{0} (ZMod 2) ≌ CommGrp (Sheaf J Type))
    (U : D) : (⊥ : Sieve U) ∈ J U := by
  let P : Dᵒᵖ ⥤ AddCommGrpCat.{0} := constZ (D := D)
  let x1 : P.obj (op U) := (1 : ℤ)
  let x2 : P.obj (op U) := (2 : ℤ)
  let x0 : P.obj (op U) := (0 : ℤ)
  have h20 : (CategoryTheory.toSheafify J P).app (op U) x2 =
      (CategoryTheory.toSheafify J P).app (op U) x0 := by
    have h1 := exponent_two_of_equiv J e U ((CategoryTheory.toSheafify J P).app (op U) x1)
    have hadd : ((CategoryTheory.toSheafify J P).app (op U)) (x1 + x1) =
        ((CategoryTheory.toSheafify J P).app (op U)) x1 +
        ((CategoryTheory.toSheafify J P).app (op U)) x1 :=
      map_add _ x1 x1
    have hzero : ((CategoryTheory.toSheafify J P).app (op U)) x0 = 0 :=
      map_zero _
    have hx2 : x2 = x1 + x1 := rfl
    rw [hx2, hadd, h1, ← hzero]
  have hmem : Presheaf.equalizerSieve (F := P) (X := op U) x2 x0 ∈ J U :=
    Presheaf.IsLocallyInjective.equalizerSieve_mem (J := J) (φ := CategoryTheory.toSheafify J P)
      (X := op U) x2 x0 h20
  have heq : Presheaf.equalizerSieve (F := P) (X := op U) x2 x0 = ⊥ := by
    ext Y f
    simp [Presheaf.equalizerSieve_apply, P, constZ, x2, x0]
  rwa [heq] at hmem

private lemma sheaf_subsingleton_of_bot_mem (hbot : ∀ U : D, (⊥ : Sieve U) ∈ J U)
    (F : Sheaf J Type) (U : D) : Subsingleton (F.obj.obj (op U)) := by
  constructor
  intro a b
  have hsep := (isSheaf_iff_isSheaf_of_type J F.obj).mp F.property
  exact ((hsep.isSeparated (⊥ : Sieve U) (hbot U)).ext (fun Y f hf => False.elim hf))

private lemma main_false
    (e : ModuleCat.{0} (ZMod 2) ≌ CommGrp (Sheaf J Type)) :
    False := by
  have hbot : ∀ U : D, (⊥ : Sieve U) ∈ J U := bot_mem_of_equiv J e
  let M : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)
  have hsub : Subsingleton (e.functor.obj M ⟶ e.functor.obj M) := by
    constructor
    intro f g
    apply CommGrp.hom_ext
    apply Sheaf.hom_ext
    ext U x
    have := sheaf_subsingleton_of_bot_mem J hbot (e.functor.obj M).X U.unop
    exact Subsingleton.elim _ _
  have h01 : (0 : M ⟶ M) = 𝟙 M :=
    e.functor.map_injective (Subsingleton.elim _ _)
  have hval : (0 : ZMod 2) = (1 : ZMod 2) :=
    congrArg (fun k : M ⟶ M => k (1 : ZMod 2)) h01
  exact zero_ne_one hval

private lemma solve_from_topos
    {𝒳 : Type 1} [Category.{0} 𝒳] [CartesianMonoidalCategory 𝒳] [BraidedCategory 𝒳]
    (e₁ : 𝒳 ≌ Sheaf J Type) (e₂ : ModuleCat.{0} (ZMod 2) ≌ CommGrp 𝒳) : False :=
  main_false J (e₂.trans
    (@Equivalence.mapCommGrp _ _ _ _ _ _ _ _ e₁
      (@Functor.Braided.ofChosenFiniteProducts _ _ _ _ _ _ _ _ e₁.functor _)
      (@Functor.Braided.ofChosenFiniteProducts _ _ _ _ _ _ _ _ e₁.inverse _)))

end Helpers

end OMA.S_mo_333955.Proof

theorem OMA.solution : type_of% @OMA.S_mo_333955.main := by
  intro h
  rcases h (ModuleCat.{0} (ZMod 2)) with
    ⟨𝒳, instCat, instCart, instBraid, ⟨D, instSmall, J, ⟨e₁⟩⟩, ⟨e₂⟩⟩
  exact @OMA.S_mo_333955.Proof.solve_from_topos D instSmall J 𝒳 instCat instCart instBraid e₁ e₂
