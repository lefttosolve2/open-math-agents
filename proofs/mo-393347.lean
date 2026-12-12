import OMAStatements.S_mo_393347
import Mathlib.LinearAlgebra.Basis.VectorSpace

universe u v uF vF uB vB

namespace Mo393347Proof

open OMA.S_mo_393347 CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

/-! ### Section 1: Strict externalisation 2-functor on any monoidal category with equalizers -/

private lemma comonoidHom_ext {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {X Y : Comonoid V} {f g : ComonoidHom X Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; dsimp only at h; subst h; rfl

private lemma extMor_ext {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    {C : InternalCategory V} {X : Comonoid V} {f g : ComonoidHom X C.obj}
    {α β : ExtMor C X f g} (h : α.val = β.val) : α = β := by
  cases α; cases β; dsimp only at h; subst h; rfl

private lemma internalFunctor_ext {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] {C D : InternalCategory V} {F G : InternalFunctor C D}
    (h0 : F.obj = G.obj) (h1 : F.mor = G.mor) : F = G := by
  cases F; cases G; dsimp only at h0 h1; subst h0; subst h1; rfl

private lemma internalNatTrans_ext {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] {C D : InternalCategory V} {F G : InternalFunctor C D}
    {η θ : InternalNatTrans F G} (h : η.app = θ.app) : η = θ := by
  cases η; cases θ; dsimp only at h; subst h; rfl

private lemma indexedFunctor_ext {B : Type uB} [Category.{vB} B]
    {𝔽 𝔾 : IndexedCategory.{uF, vF, uB, vB} B} {Φ Ψ : IndexedFunctor 𝔽 𝔾}
    (h : ∀ X : B, Φ.app X = Ψ.app X) : Φ = Ψ := by
  cases Φ; cases Ψ
  have h' : _ = _ := funext h
  dsimp only at h'
  subst h'
  rfl

private lemma indexedNatTrans_ext {B : Type uB} [Category.{vB} B]
    {𝔽 𝔾 : IndexedCategory.{uF, vF, uB, vB} B} {Φ Ψ : IndexedFunctor 𝔽 𝔾}
    {α β : IndexedNatTrans Φ Ψ} (h : ∀ X : B, α.app X = β.app X) : α = β := by
  cases α; cases β
  have h' : _ = _ := funext h
  dsimp only at h'
  subst h'
  rfl

private lemma pair_equalizes {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] {C : InternalCategory V} {X : Comonoid V}
    {f g h : ComonoidHom X C.obj} (α : ExtMor C X f g) (β : ExtMor C X g h) :
    (X.comul ≫ (α.val ⊗ₘ β.val)) ≫ cotensorL C.obj C.mor C.mor =
      (X.comul ≫ (α.val ⊗ₘ β.val)) ≫ cotensorR C.obj C.mor C.mor := by
  unfold cotensorL cotensorR
  calc (X.comul ≫ (α.val ⊗ₘ β.val)) ≫ (C.mor.coactR ▷ C.mor.M) ≫ (α_ C.mor.M C.obj.X C.mor.M).hom
      = X.comul ≫ (((α.val ≫ C.mor.coactR) ⊗ₘ β.val) ≫ (α_ C.mor.M C.obj.X C.mor.M).hom) := by
          simp only [Category.assoc, tensorHom_comp_whiskerRight_assoc]
    _ = X.comul ≫ (((X.comul ≫ (α.val ⊗ₘ g.hom)) ⊗ₘ β.val) ≫ (α_ C.mor.M C.obj.X C.mor.M).hom) := by
          rw [α.coactR]
    _ = X.comul ≫ (X.comul ▷ X.X) ≫ ((α.val ⊗ₘ g.hom) ⊗ₘ β.val) ≫
          (α_ C.mor.M C.obj.X C.mor.M).hom := by
          simp only [Category.assoc, ← whiskerRight_comp_tensorHom_assoc]
    _ = (X.comul ≫ (X.comul ▷ X.X) ≫ (α_ X.X X.X X.X).hom) ≫
          (α.val ⊗ₘ (g.hom ⊗ₘ β.val)) := by
          simp only [Category.assoc, associator_naturality]
    _ = (X.comul ≫ (X.X ◁ X.comul)) ≫ (α.val ⊗ₘ (g.hom ⊗ₘ β.val)) := by
          rw [X.coassoc]
    _ = X.comul ≫ (α.val ⊗ₘ (X.comul ≫ (g.hom ⊗ₘ β.val))) := by
          simp only [Category.assoc, whiskerLeft_comp_tensorHom]
    _ = X.comul ≫ (α.val ⊗ₘ (β.val ≫ C.mor.coactL)) := by
          rw [← β.coactL]
    _ = (X.comul ≫ (α.val ⊗ₘ β.val)) ≫ (C.mor.M ◁ C.mor.coactL) := by
          simp only [Category.assoc, ← tensorHom_comp_whiskerLeft]

private noncomputable def pairLift {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] {C : InternalCategory V} {X : Comonoid V}
    {f g h : ComonoidHom X C.obj} (α : ExtMor C X f g) (β : ExtMor C X g h) :
    X.X ⟶ cotensor C.obj C.mor C.mor :=
  equalizer.lift (X.comul ≫ (α.val ⊗ₘ β.val)) (pair_equalizes α β)

private lemma pairLift_ι {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    {C : InternalCategory V} {X : Comonoid V} {f g h : ComonoidHom X C.obj}
    (α : ExtMor C X f g) (β : ExtMor C X g h) :
    pairLift α β ≫ cotensorι C.obj C.mor C.mor = X.comul ≫ (α.val ⊗ₘ β.val) :=
  equalizer.lift_ι _ (pair_equalizes α β)

private lemma extMor_id_coactL {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    (C : InternalCategory V) (X : Comonoid V) (f : ComonoidHom X C.obj) :
    (f.hom ≫ C.idMor) ≫ C.mor.coactL = X.comul ≫ (f.hom ⊗ₘ (f.hom ≫ C.idMor)) := by
  calc (f.hom ≫ C.idMor) ≫ C.mor.coactL
      = f.hom ≫ C.obj.comul ≫ (C.obj.X ◁ C.idMor) := by
          rw [Category.assoc, C.idMor_coactL]
    _ = (X.comul ≫ (f.hom ⊗ₘ f.hom)) ≫ (C.obj.X ◁ C.idMor) := by
          rw [← Category.assoc, f.hom_comul]
    _ = X.comul ≫ (f.hom ⊗ₘ (f.hom ≫ C.idMor)) := by
          rw [Category.assoc, tensorHom_comp_whiskerLeft]

private lemma extMor_id_coactR {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    (C : InternalCategory V) (X : Comonoid V) (f : ComonoidHom X C.obj) :
    (f.hom ≫ C.idMor) ≫ C.mor.coactR = X.comul ≫ ((f.hom ≫ C.idMor) ⊗ₘ f.hom) := by
  calc (f.hom ≫ C.idMor) ≫ C.mor.coactR
      = f.hom ≫ C.obj.comul ≫ (C.idMor ▷ C.obj.X) := by
          rw [Category.assoc, C.idMor_coactR]
    _ = (X.comul ≫ (f.hom ⊗ₘ f.hom)) ≫ (C.idMor ▷ C.obj.X) := by
          rw [← Category.assoc, f.hom_comul]
    _ = X.comul ≫ ((f.hom ≫ C.idMor) ⊗ₘ f.hom) := by
          rw [Category.assoc, tensorHom_comp_whiskerRight]

private def extMorId {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    (C : InternalCategory V) (X : Comonoid V) (f : ComonoidHom X C.obj) : ExtMor C X f f :=
  ⟨f.hom ≫ C.idMor, extMor_id_coactL C X f, extMor_id_coactR C X f⟩

private lemma extMor_comp_coactL {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] {C : InternalCategory V} {X : Comonoid V}
    {f g h : ComonoidHom X C.obj} (α : ExtMor C X f g) (β : ExtMor C X g h) :
    (pairLift α β ≫ C.compMor) ≫ C.mor.coactL =
      X.comul ≫ (f.hom ⊗ₘ (pairLift α β ≫ C.compMor)) := by
  rw [Category.assoc]
  have hk : (X.comul ≫ (f.hom ⊗ₘ pairLift α β)) ≫ (C.obj.X ◁ cotensorι C.obj C.mor C.mor) =
      pairLift α β ≫ cotensorι C.obj C.mor C.mor ≫ (C.mor.coactL ▷ C.mor.M) ≫
        (α_ C.obj.X C.mor.M C.mor.M).hom := by
    calc (X.comul ≫ (f.hom ⊗ₘ pairLift α β)) ≫ (C.obj.X ◁ cotensorι C.obj C.mor C.mor)
        = X.comul ≫ (f.hom ⊗ₘ (X.comul ≫ (α.val ⊗ₘ β.val))) := by
            rw [Category.assoc, tensorHom_comp_whiskerLeft, pairLift_ι]
      _ = (X.comul ≫ (X.X ◁ X.comul)) ≫ (f.hom ⊗ₘ (α.val ⊗ₘ β.val)) := by
            rw [Category.assoc, whiskerLeft_comp_tensorHom]
      _ = (X.comul ≫ (X.comul ▷ X.X) ≫ (α_ X.X X.X X.X).hom) ≫
            (f.hom ⊗ₘ (α.val ⊗ₘ β.val)) := by
            rw [← X.coassoc]
      _ = X.comul ≫ (X.comul ▷ X.X) ≫ ((f.hom ⊗ₘ α.val) ⊗ₘ β.val) ≫
            (α_ C.obj.X C.mor.M C.mor.M).hom := by
            simp only [Category.assoc, associator_naturality]
      _ = X.comul ≫ (((X.comul ≫ (f.hom ⊗ₘ α.val)) ⊗ₘ β.val) ≫
            (α_ C.obj.X C.mor.M C.mor.M).hom) := by
            simp only [Category.assoc, whiskerRight_comp_tensorHom_assoc]
      _ = X.comul ≫ (((α.val ≫ C.mor.coactL) ⊗ₘ β.val) ≫
            (α_ C.obj.X C.mor.M C.mor.M).hom) := by
            rw [← α.coactL]
      _ = (X.comul ≫ (α.val ⊗ₘ β.val)) ≫ (C.mor.coactL ▷ C.mor.M) ≫
            (α_ C.obj.X C.mor.M C.mor.M).hom := by
            simp only [Category.assoc, ← tensorHom_comp_whiskerRight_assoc]
      _ = pairLift α β ≫ cotensorι C.obj C.mor C.mor ≫ (C.mor.coactL ▷ C.mor.M) ≫
            (α_ C.obj.X C.mor.M C.mor.M).hom := by
            rw [← pairLift_ι, Category.assoc]
  rw [C.compMor_coactL (pairLift α β) (X.comul ≫ (f.hom ⊗ₘ pairLift α β)) hk]
  rw [Category.assoc, tensorHom_comp_whiskerLeft]

private lemma extMor_comp_coactR {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] {C : InternalCategory V} {X : Comonoid V}
    {f g h : ComonoidHom X C.obj} (α : ExtMor C X f g) (β : ExtMor C X g h) :
    (pairLift α β ≫ C.compMor) ≫ C.mor.coactR =
      X.comul ≫ ((pairLift α β ≫ C.compMor) ⊗ₘ h.hom) := by
  rw [Category.assoc]
  have hk : (X.comul ≫ (pairLift α β ⊗ₘ h.hom)) ≫
        (cotensorι C.obj C.mor C.mor ▷ C.obj.X) ≫ (α_ C.mor.M C.mor.M C.obj.X).hom =
      pairLift α β ≫ cotensorι C.obj C.mor C.mor ≫ (C.mor.M ◁ C.mor.coactR) := by
    calc (X.comul ≫ (pairLift α β ⊗ₘ h.hom)) ≫
          (cotensorι C.obj C.mor C.mor ▷ C.obj.X) ≫ (α_ C.mor.M C.mor.M C.obj.X).hom
        = X.comul ≫ (((X.comul ≫ (α.val ⊗ₘ β.val)) ⊗ₘ h.hom) ≫
            (α_ C.mor.M C.mor.M C.obj.X).hom) := by
            simp only [Category.assoc, tensorHom_comp_whiskerRight_assoc, pairLift_ι]
      _ = X.comul ≫ (X.comul ▷ X.X) ≫ ((α.val ⊗ₘ β.val) ⊗ₘ h.hom) ≫
            (α_ C.mor.M C.mor.M C.obj.X).hom := by
            simp only [Category.assoc, ← whiskerRight_comp_tensorHom_assoc]
      _ = (X.comul ≫ (X.comul ▷ X.X) ≫ (α_ X.X X.X X.X).hom) ≫
            (α.val ⊗ₘ (β.val ⊗ₘ h.hom)) := by
            simp only [Category.assoc, associator_naturality]
      _ = (X.comul ≫ (X.X ◁ X.comul)) ≫ (α.val ⊗ₘ (β.val ⊗ₘ h.hom)) := by
            rw [X.coassoc]
      _ = X.comul ≫ (α.val ⊗ₘ (X.comul ≫ (β.val ⊗ₘ h.hom))) := by
            simp only [Category.assoc, whiskerLeft_comp_tensorHom]
      _ = X.comul ≫ (α.val ⊗ₘ (β.val ≫ C.mor.coactR)) := by
            rw [← β.coactR]
      _ = (X.comul ≫ (α.val ⊗ₘ β.val)) ≫ (C.mor.M ◁ C.mor.coactR) := by
            simp only [Category.assoc, ← tensorHom_comp_whiskerLeft]
      _ = pairLift α β ≫ cotensorι C.obj C.mor C.mor ≫ (C.mor.M ◁ C.mor.coactR) := by
            rw [← pairLift_ι, Category.assoc]
  rw [C.compMor_coactR (pairLift α β) (X.comul ≫ (pairLift α β ⊗ₘ h.hom)) hk]
  rw [Category.assoc, tensorHom_comp_whiskerRight]

private noncomputable def extMorComp {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] {C : InternalCategory V} {X : Comonoid V}
    {f g h : ComonoidHom X C.obj} (α : ExtMor C X f g) (β : ExtMor C X g h) :
    ExtMor C X f h :=
  ⟨pairLift α β ≫ C.compMor, extMor_comp_coactL α β, extMor_comp_coactR α β⟩

private lemma extMor_id_comp {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    {C : InternalCategory V} {X : Comonoid V} {f g : ComonoidHom X C.obj}
    (α : ExtMor C X f g) : extMorComp (extMorId C X f) α = α := by
  apply extMor_ext
  apply C.comp_id_left (pairLift (extMorId C X f) α) α.val
  rw [pairLift_ι, ← Category.assoc, α.coactL, Category.assoc, tensorHom_comp_whiskerRight]
  rfl

private lemma extMor_comp_id {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    {C : InternalCategory V} {X : Comonoid V} {f g : ComonoidHom X C.obj}
    (α : ExtMor C X f g) : extMorComp α (extMorId C X g) = α := by
  apply extMor_ext
  apply C.comp_id_right (pairLift α (extMorId C X g)) α.val
  rw [pairLift_ι, ← Category.assoc, α.coactR, Category.assoc, tensorHom_comp_whiskerLeft]
  rfl

private lemma extMor_assoc {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    {C : InternalCategory V} {X : Comonoid V} {f g h k : ComonoidHom X C.obj}
    (α : ExtMor C X f g) (β : ExtMor C X g h) (γ : ExtMor C X h k) :
    extMorComp (extMorComp α β) γ = extMorComp α (extMorComp β γ) := by
  apply extMor_ext
  refine C.comp_assoc
    (X.comul ≫ (pairLift α β ⊗ₘ γ.val))
    (X.comul ≫ (α.val ⊗ₘ pairLift β γ))
    (pairLift (extMorComp α β) γ)
    (pairLift α (extMorComp β γ)) ?_ ?_ ?_
  · calc (X.comul ≫ (pairLift α β ⊗ₘ γ.val)) ≫
          (cotensorι C.obj C.mor C.mor ▷ C.mor.M) ≫ (α_ C.mor.M C.mor.M C.mor.M).hom
        = X.comul ≫ (((X.comul ≫ (α.val ⊗ₘ β.val)) ⊗ₘ γ.val) ≫
            (α_ C.mor.M C.mor.M C.mor.M).hom) := by
            simp only [Category.assoc, tensorHom_comp_whiskerRight_assoc, pairLift_ι]
      _ = X.comul ≫ (X.comul ▷ X.X) ≫ ((α.val ⊗ₘ β.val) ⊗ₘ γ.val) ≫
            (α_ C.mor.M C.mor.M C.mor.M).hom := by
            simp only [Category.assoc, ← whiskerRight_comp_tensorHom_assoc]
      _ = (X.comul ≫ (X.comul ▷ X.X) ≫ (α_ X.X X.X X.X).hom) ≫
            (α.val ⊗ₘ (β.val ⊗ₘ γ.val)) := by
            simp only [Category.assoc, associator_naturality]
      _ = (X.comul ≫ (X.X ◁ X.comul)) ≫ (α.val ⊗ₘ (β.val ⊗ₘ γ.val)) := by
            rw [X.coassoc]
      _ = X.comul ≫ (α.val ⊗ₘ (X.comul ≫ (β.val ⊗ₘ γ.val))) := by
            simp only [Category.assoc, whiskerLeft_comp_tensorHom]
      _ = (X.comul ≫ (α.val ⊗ₘ pairLift β γ)) ≫ (C.mor.M ◁ cotensorι C.obj C.mor C.mor) := by
            rw [Category.assoc, tensorHom_comp_whiskerLeft, pairLift_ι]
  · rw [pairLift_ι, Category.assoc, tensorHom_comp_whiskerRight]; rfl
  · rw [pairLift_ι, Category.assoc, tensorHom_comp_whiskerLeft]; rfl

private noncomputable def extFiberCat {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] (C : InternalCategory V) (X : Comonoid V) :
    Category.{v} (ComonoidHom X C.obj) where
  Hom := ExtMor C X
  id := extMorId C X
  comp := extMorComp
  id_comp := extMor_id_comp
  comp_id := extMor_comp_id
  assoc := extMor_assoc

private lemma eqToHom_extMor_val {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] (C : InternalCategory V) (X : Comonoid V)
    {f g : ComonoidHom X C.obj} (h : f = g) :
    letI := extFiberCat C X
    (eqToHom h : ExtMor C X f g).val = f.hom ≫ C.idMor := by
  subst h; rfl

private lemma extMor_reindex_coactL {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] {C : InternalCategory V} {X Y : Comonoid V}
    (u : ComonoidHom Y X) {f g : ComonoidHom X C.obj} (α : ExtMor C X f g) :
    (u.hom ≫ α.val) ≫ C.mor.coactL =
      Y.comul ≫ ((ComonoidHom.comp u f).hom ⊗ₘ (u.hom ≫ α.val)) := by
  calc (u.hom ≫ α.val) ≫ C.mor.coactL
      = u.hom ≫ X.comul ≫ (f.hom ⊗ₘ α.val) := by rw [Category.assoc, α.coactL]
    _ = (Y.comul ≫ (u.hom ⊗ₘ u.hom)) ≫ (f.hom ⊗ₘ α.val) := by
          rw [← Category.assoc, u.hom_comul]
    _ = Y.comul ≫ ((ComonoidHom.comp u f).hom ⊗ₘ (u.hom ≫ α.val)) := by
          rw [Category.assoc, tensorHom_comp_tensorHom]; rfl

private lemma extMor_reindex_coactR {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] {C : InternalCategory V} {X Y : Comonoid V}
    (u : ComonoidHom Y X) {f g : ComonoidHom X C.obj} (α : ExtMor C X f g) :
    (u.hom ≫ α.val) ≫ C.mor.coactR =
      Y.comul ≫ ((u.hom ≫ α.val) ⊗ₘ (ComonoidHom.comp u g).hom) := by
  calc (u.hom ≫ α.val) ≫ C.mor.coactR
      = u.hom ≫ X.comul ≫ (α.val ⊗ₘ g.hom) := by rw [Category.assoc, α.coactR]
    _ = (Y.comul ≫ (u.hom ⊗ₘ u.hom)) ≫ (α.val ⊗ₘ g.hom) := by
          rw [← Category.assoc, u.hom_comul]
    _ = Y.comul ≫ ((u.hom ≫ α.val) ⊗ₘ (ComonoidHom.comp u g).hom) := by
          rw [Category.assoc, tensorHom_comp_tensorHom]; rfl

private def extMorReindex {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    {C : InternalCategory V} {X Y : Comonoid V}
    (u : ComonoidHom Y X) {f g : ComonoidHom X C.obj} (α : ExtMor C X f g) :
    ExtMor C Y (ComonoidHom.comp u f) (ComonoidHom.comp u g) :=
  ⟨u.hom ≫ α.val, extMor_reindex_coactL u α, extMor_reindex_coactR u α⟩

private lemma extMorReindex_comp {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] {C : InternalCategory V} {X Y : Comonoid V}
    (u : ComonoidHom Y X) {f g h : ComonoidHom X C.obj}
    (α : ExtMor C X f g) (β : ExtMor C X g h) :
    extMorReindex u (extMorComp α β) = extMorComp (extMorReindex u α) (extMorReindex u β) := by
  apply extMor_ext
  change u.hom ≫ pairLift α β ≫ C.compMor =
    pairLift (extMorReindex u α) (extMorReindex u β) ≫ C.compMor
  rw [← Category.assoc]
  congr 1
  apply equalizer.hom_ext
  change (u.hom ≫ pairLift α β) ≫ cotensorι C.obj C.mor C.mor =
    pairLift (extMorReindex u α) (extMorReindex u β) ≫ cotensorι C.obj C.mor C.mor
  rw [Category.assoc, pairLift_ι, pairLift_ι, ← Category.assoc, u.hom_comul,
    Category.assoc, tensorHom_comp_tensorHom]
  rfl

private noncomputable def extReindex {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] (C : InternalCategory V) {X Y : Comonoid V} (u : Y ⟶ X) :
    @Functor (ComonoidHom X C.obj) (extFiberCat C X)
             (ComonoidHom Y C.obj) (extFiberCat C Y) :=
  letI := extFiberCat C X
  letI := extFiberCat C Y
  { obj := fun f => ComonoidHom.comp u f
    map := fun α => extMorReindex u α
    map_id := fun f => extMor_ext (by
      change u.hom ≫ f.hom ≫ C.idMor = (u.hom ≫ f.hom) ≫ C.idMor; simp)
    map_comp := fun α β => extMorReindex_comp u α β }

private noncomputable def extObj {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] (C : InternalCategory V) :
    IndexedCategory.{v, v, max u v, v} (Comonoid V) where
  Fiber X := ComonoidHom X C.obj
  fiberCat X := extFiberCat C X
  reindex u := extReindex C u
  reindex_id X := by
    letI : Category (ComonoidHom X C.obj) := extFiberCat C X
    refine CategoryTheory.Functor.ext (fun f => comonoidHom_ext (Category.id_comp f.hom))
      (fun f g α => ?_)
    apply extMor_ext
    have h1 : ∀ {a b c d : ComonoidHom X C.obj} (p : a = b) (q : c = d) (m : b ⟶ c),
        ((eqToHom p ≫ m ≫ eqToHom q : a ⟶ d) : ExtMor C X a d).val =
          (m : ExtMor C X b c).val := by
      intro a b c d p q m; subst p; subst q
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [h1]
    change 𝟙 X.X ≫ α.val = α.val
    exact Category.id_comp α.val
  reindex_comp {X Y Z} v u := by
    letI : Category (ComonoidHom X C.obj) := extFiberCat C X
    letI : Category (ComonoidHom Z C.obj) := extFiberCat C Z
    refine CategoryTheory.Functor.ext
      (fun f => comonoidHom_ext (Category.assoc v.hom u.hom f.hom)) (fun f g α => ?_)
    apply extMor_ext
    have h1 : ∀ {a b c d : ComonoidHom Z C.obj} (p : a = b) (q : c = d) (m : b ⟶ c),
        ((eqToHom p ≫ m ≫ eqToHom q : a ⟶ d) : ExtMor C Z a d).val =
          (m : ExtMor C Z b c).val := by
      intro a b c d p q m; subst p; subst q
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [h1]
    change (v.hom ≫ u.hom) ≫ α.val = v.hom ≫ u.hom ≫ α.val
    exact Category.assoc v.hom u.hom α.val

private lemma eqToHom_comp_extMor_val {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] (C : InternalCategory V) (X : Comonoid V)
    {a b c d : (extObj C).Fiber X} (p : a = b) (q : c = d) (m : b ⟶ c) :
    ((eqToHom p ≫ m ≫ eqToHom q : a ⟶ d) : ExtMor C X a d).val =
      (m : ExtMor C X b c).val := by
  subst p; subst q
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma extMor_fun_coactL {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] {C D : InternalCategory V} (F : InternalFunctor C D)
    {X : Comonoid V} {f g : ComonoidHom X C.obj} (α : ExtMor C X f g) :
    (α.val ≫ F.mor) ≫ D.mor.coactL =
      X.comul ≫ ((ComonoidHom.comp f F.obj).hom ⊗ₘ (α.val ≫ F.mor)) := by
  calc (α.val ≫ F.mor) ≫ D.mor.coactL
      = α.val ≫ C.mor.coactL ≫ (F.obj.hom ⊗ₘ F.mor) := by rw [Category.assoc, F.mor_coactL]
    _ = (X.comul ≫ (f.hom ⊗ₘ α.val)) ≫ (F.obj.hom ⊗ₘ F.mor) := by
          rw [← Category.assoc, α.coactL]
    _ = X.comul ≫ ((ComonoidHom.comp f F.obj).hom ⊗ₘ (α.val ≫ F.mor)) := by
          rw [Category.assoc, tensorHom_comp_tensorHom]; rfl

private lemma extMor_fun_coactR {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] {C D : InternalCategory V} (F : InternalFunctor C D)
    {X : Comonoid V} {f g : ComonoidHom X C.obj} (α : ExtMor C X f g) :
    (α.val ≫ F.mor) ≫ D.mor.coactR =
      X.comul ≫ ((α.val ≫ F.mor) ⊗ₘ (ComonoidHom.comp g F.obj).hom) := by
  calc (α.val ≫ F.mor) ≫ D.mor.coactR
      = α.val ≫ C.mor.coactR ≫ (F.mor ⊗ₘ F.obj.hom) := by rw [Category.assoc, F.mor_coactR]
    _ = (X.comul ≫ (α.val ⊗ₘ g.hom)) ≫ (F.mor ⊗ₘ F.obj.hom) := by
          rw [← Category.assoc, α.coactR]
    _ = X.comul ≫ ((α.val ≫ F.mor) ⊗ₘ (ComonoidHom.comp g F.obj).hom) := by
          rw [Category.assoc, tensorHom_comp_tensorHom]; rfl

private def extMorFun {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    {C D : InternalCategory V} (F : InternalFunctor C D)
    {X : Comonoid V} {f g : ComonoidHom X C.obj} (α : ExtMor C X f g) :
    ExtMor D X (ComonoidHom.comp f F.obj) (ComonoidHom.comp g F.obj) :=
  ⟨α.val ≫ F.mor, extMor_fun_coactL F α, extMor_fun_coactR F α⟩

private noncomputable def extFunApp {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] {C D : InternalCategory V} (F : InternalFunctor C D) (X : Comonoid V) :
    @Functor (ComonoidHom X C.obj) (extFiberCat C X)
             (ComonoidHom X D.obj) (extFiberCat D X) :=
  letI := extFiberCat C X
  letI := extFiberCat D X
  { obj := fun f => ComonoidHom.comp f F.obj
    map := fun α => extMorFun F α
    map_id := fun f => extMor_ext (by
      change (f.hom ≫ C.idMor) ≫ F.mor = (f.hom ≫ F.obj.hom) ≫ D.idMor
      rw [Category.assoc, F.mor_id, Category.assoc])
    map_comp := fun α β => extMor_ext (by
      change (pairLift α β ≫ C.compMor) ≫ F.mor =
        pairLift (extMorFun F α) (extMorFun F β) ≫ D.compMor
      rw [Category.assoc]
      apply F.mor_comp (pairLift α β) (pairLift (extMorFun F α) (extMorFun F β))
      refine (pairLift_ι (extMorFun F α) (extMorFun F β)).trans ?_
      have h1 : pairLift α β ≫ cotensorι C.obj C.mor C.mor = X.comul ≫ (α.val ⊗ₘ β.val) :=
        pairLift_ι α β
      rw [← Category.assoc, h1, Category.assoc, tensorHom_comp_tensorHom]
      rfl) }

private noncomputable def extFun {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] {C D : InternalCategory V} (F : InternalFunctor C D) :
    IndexedFunctor (extObj C) (extObj D) where
  app X := extFunApp F X
  naturality {X Y} u := by
    letI := extFiberCat D Y
    refine CategoryTheory.Functor.ext
      (fun f => comonoidHom_ext (Category.assoc u.hom f.hom F.obj.hom).symm) (fun f g α => ?_)
    apply extMor_ext
    have hf : ((extObj C).reindex u ⋙ extFunApp F Y).obj f =
        ComonoidHom.comp u (ComonoidHom.comp f F.obj) :=
      comonoidHom_ext (Category.assoc u.hom f.hom F.obj.hom)
    have hg : ((extObj C).reindex u ⋙ extFunApp F Y).obj g =
        ComonoidHom.comp u (ComonoidHom.comp g F.obj) :=
      comonoidHom_ext (Category.assoc u.hom g.hom F.obj.hom)
    have h1 := eqToHom_comp_extMor_val D Y hf.symm hg
      (((extObj C).reindex u ⋙ extFunApp F Y).map α)
    refine Eq.trans ?_ h1.symm
    change u.hom ≫ α.val ≫ F.mor = (u.hom ≫ α.val) ≫ F.mor
    exact (Category.assoc u.hom α.val F.mor).symm

private lemma extNat_coactL {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    {C D : InternalCategory V} {F G : InternalFunctor C D} (η : InternalNatTrans F G)
    {X : Comonoid V} (f : ComonoidHom X C.obj) :
    (f.hom ≫ η.app) ≫ D.mor.coactL =
      X.comul ≫ ((ComonoidHom.comp f F.obj).hom ⊗ₘ (f.hom ≫ η.app)) := by
  calc (f.hom ≫ η.app) ≫ D.mor.coactL
      = f.hom ≫ C.obj.comul ≫ (F.obj.hom ⊗ₘ η.app) := by rw [Category.assoc, η.app_coactL]
    _ = (X.comul ≫ (f.hom ⊗ₘ f.hom)) ≫ (F.obj.hom ⊗ₘ η.app) := by
          rw [← Category.assoc, f.hom_comul]
    _ = X.comul ≫ ((ComonoidHom.comp f F.obj).hom ⊗ₘ (f.hom ≫ η.app)) := by
          rw [Category.assoc, tensorHom_comp_tensorHom]; rfl

private lemma extNat_coactR {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    {C D : InternalCategory V} {F G : InternalFunctor C D} (η : InternalNatTrans F G)
    {X : Comonoid V} (f : ComonoidHom X C.obj) :
    (f.hom ≫ η.app) ≫ D.mor.coactR =
      X.comul ≫ ((f.hom ≫ η.app) ⊗ₘ (ComonoidHom.comp f G.obj).hom) := by
  calc (f.hom ≫ η.app) ≫ D.mor.coactR
      = f.hom ≫ C.obj.comul ≫ (η.app ⊗ₘ G.obj.hom) := by rw [Category.assoc, η.app_coactR]
    _ = (X.comul ≫ (f.hom ⊗ₘ f.hom)) ≫ (η.app ⊗ₘ G.obj.hom) := by
          rw [← Category.assoc, f.hom_comul]
    _ = X.comul ≫ ((f.hom ≫ η.app) ⊗ₘ (ComonoidHom.comp f G.obj).hom) := by
          rw [Category.assoc, tensorHom_comp_tensorHom]; rfl

private def extNatComp {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
    {C D : InternalCategory V} {F G : InternalFunctor C D} (η : InternalNatTrans F G)
    {X : Comonoid V} (f : ComonoidHom X C.obj) :
    ExtMor D X (ComonoidHom.comp f F.obj) (ComonoidHom.comp f G.obj) :=
  ⟨f.hom ≫ η.app, extNat_coactL η f, extNat_coactR η f⟩

private noncomputable def extNatApp {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] {C D : InternalCategory V} {F G : InternalFunctor C D}
    (η : InternalNatTrans F G) (X : Comonoid V) :
    NatTrans ((extFun F).app X) ((extFun G).app X) where
  app f := extNatComp η f
  naturality {f g} α := extMor_ext (by
    change pairLift (extMorFun F α) (extNatComp η g) ≫ D.compMor =
      pairLift (extNatComp η f) (extMorFun G α) ≫ D.compMor
    refine η.naturality _ _ α.val ?_ ?_
    · rw [pairLift_ι, ← Category.assoc, α.coactR, Category.assoc, tensorHom_comp_tensorHom]; rfl
    · rw [pairLift_ι, ← Category.assoc, α.coactL, Category.assoc, tensorHom_comp_tensorHom]; rfl)

private noncomputable def extNat {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] {C D : InternalCategory V} {F G : InternalFunctor C D}
    (η : InternalNatTrans F G) : IndexedNatTrans (extFun F) (extFun G) where
  app X := extNatApp η X
  reindex_compat {X Y} u f := extMor_ext (by
    rw [eqToHom_comp_extMor_val D Y]
    change u.hom ≫ f.hom ≫ η.app = (u.hom ≫ f.hom) ≫ η.app
    exact (Category.assoc u.hom f.hom η.app).symm)

/-- Vertical composition of internal natural transformations, constructed directly via the
externalisation fiber at `C.obj`. -/
private noncomputable def internalNatVComp {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] {C D : InternalCategory V} {F G H : InternalFunctor C D}
    (η : InternalNatTrans F G) (θ : InternalNatTrans G H) : InternalNatTrans F H :=
  letI := extFiberCat D C.obj
  let η0 : ExtMor D C.obj F.obj G.obj :=
    ⟨η.app, η.app_coactL, η.app_coactR⟩
  let θ0 : ExtMor D C.obj G.obj H.obj :=
    ⟨θ.app, θ.app_coactL, θ.app_coactR⟩
  let ζ0 : ExtMor D C.obj F.obj H.obj := extMorComp η0 θ0
  { app := ζ0.val
    app_coactL := ζ0.coactL
    app_coactR := ζ0.coactR
    naturality := fun {W} hR hL a hReq hLeq => by
      -- Express both sides via `C.comp_assoc` and the naturality of `η` and `θ`!
      have eq1 : (C.mor.coactR ≫ (F.mor ⊗ₘ η.app)) ≫ cotensorL D.obj D.mor D.mor =
          (C.mor.coactR ≫ (F.mor ⊗ₘ η.app)) ≫ cotensorR D.obj D.mor D.mor := by
        unfold cotensorL cotensorR
        calc (C.mor.coactR ≫ (F.mor ⊗ₘ η.app)) ≫ (D.mor.coactR ▷ D.mor.M) ≫
              (α_ D.mor.M D.obj.X D.mor.M).hom
            = C.mor.coactR ≫ ((F.mor ≫ D.mor.coactR) ⊗ₘ η.app) ≫
                (α_ D.mor.M D.obj.X D.mor.M).hom := by
                simp only [Category.assoc, tensorHom_comp_whiskerRight_assoc]
          _ = C.mor.coactR ≫ ((C.mor.coactR ≫ (F.mor ⊗ₘ F.obj.hom)) ⊗ₘ η.app) ≫
                (α_ D.mor.M D.obj.X D.mor.M).hom := by rw [F.mor_coactR]
          _ = (C.mor.coactR ≫ (C.mor.coactR ▷ C.obj.X) ≫ (α_ C.mor.M C.obj.X C.obj.X).hom) ≫
                (F.mor ⊗ₘ (F.obj.hom ⊗ₘ η.app)) := by
                simp only [Category.assoc, ← whiskerRight_comp_tensorHom_assoc,
                  associator_naturality]
          _ = (C.mor.coactR ≫ (C.mor.M ◁ C.obj.comul)) ≫
                (F.mor ⊗ₘ (F.obj.hom ⊗ₘ η.app)) := by rw [C.mor.coassocR]
          _ = C.mor.coactR ≫ (F.mor ⊗ₘ (C.obj.comul ≫ (F.obj.hom ⊗ₘ η.app))) := by
                simp only [Category.assoc, whiskerLeft_comp_tensorHom]
          _ = C.mor.coactR ≫ (F.mor ⊗ₘ (η.app ≫ D.mor.coactL)) := by rw [← η.app_coactL]
          _ = (C.mor.coactR ≫ (F.mor ⊗ₘ η.app)) ≫ (D.mor.M ◁ D.mor.coactL) := by
                simp only [Category.assoc, ← tensorHom_comp_whiskerLeft]
      have eq2 : (C.mor.coactL ≫ (η.app ⊗ₘ G.mor)) ≫ cotensorL D.obj D.mor D.mor =
          (C.mor.coactL ≫ (η.app ⊗ₘ G.mor)) ≫ cotensorR D.obj D.mor D.mor := by
        unfold cotensorL cotensorR
        calc (C.mor.coactL ≫ (η.app ⊗ₘ G.mor)) ≫ (D.mor.coactR ▷ D.mor.M) ≫
              (α_ D.mor.M D.obj.X D.mor.M).hom
            = C.mor.coactL ≫ ((η.app ≫ D.mor.coactR) ⊗ₘ G.mor) ≫
                (α_ D.mor.M D.obj.X D.mor.M).hom := by
                simp only [Category.assoc, tensorHom_comp_whiskerRight_assoc]
          _ = C.mor.coactL ≫ ((C.obj.comul ≫ (η.app ⊗ₘ G.obj.hom)) ⊗ₘ G.mor) ≫
                (α_ D.mor.M D.obj.X D.mor.M).hom := by rw [η.app_coactR]
          _ = (C.mor.coactL ≫ (C.obj.comul ▷ C.mor.M) ≫ (α_ C.obj.X C.obj.X C.mor.M).hom) ≫
                (η.app ⊗ₘ (G.obj.hom ⊗ₘ G.mor)) := by
                simp only [Category.assoc, ← whiskerRight_comp_tensorHom_assoc,
                  associator_naturality]
          _ = (C.mor.coactL ≫ (C.obj.X ◁ C.mor.coactL)) ≫
                (η.app ⊗ₘ (G.obj.hom ⊗ₘ G.mor)) := by rw [C.mor.coassocL]
          _ = C.mor.coactL ≫ (η.app ⊗ₘ (C.mor.coactL ≫ (G.obj.hom ⊗ₘ G.mor))) := by
                simp only [Category.assoc, whiskerLeft_comp_tensorHom]
          _ = C.mor.coactL ≫ (η.app ⊗ₘ (G.mor ≫ D.mor.coactL)) := by rw [← G.mor_coactL]
          _ = (C.mor.coactL ≫ (η.app ⊗ₘ G.mor)) ≫ (D.mor.M ◁ D.mor.coactL) := by
                simp only [Category.assoc, ← tensorHom_comp_whiskerLeft]
      have eq3 : (C.mor.coactR ≫ (G.mor ⊗ₘ θ.app)) ≫ cotensorL D.obj D.mor D.mor =
          (C.mor.coactR ≫ (G.mor ⊗ₘ θ.app)) ≫ cotensorR D.obj D.mor D.mor := by
        unfold cotensorL cotensorR
        calc (C.mor.coactR ≫ (G.mor ⊗ₘ θ.app)) ≫ (D.mor.coactR ▷ D.mor.M) ≫
              (α_ D.mor.M D.obj.X D.mor.M).hom
            = C.mor.coactR ≫ ((G.mor ≫ D.mor.coactR) ⊗ₘ θ.app) ≫
                (α_ D.mor.M D.obj.X D.mor.M).hom := by
                simp only [Category.assoc, tensorHom_comp_whiskerRight_assoc]
          _ = C.mor.coactR ≫ ((C.mor.coactR ≫ (G.mor ⊗ₘ G.obj.hom)) ⊗ₘ θ.app) ≫
                (α_ D.mor.M D.obj.X D.mor.M).hom := by rw [G.mor_coactR]
          _ = (C.mor.coactR ≫ (C.mor.coactR ▷ C.obj.X) ≫ (α_ C.mor.M C.obj.X C.obj.X).hom) ≫
                (G.mor ⊗ₘ (G.obj.hom ⊗ₘ θ.app)) := by
                simp only [Category.assoc, ← whiskerRight_comp_tensorHom_assoc,
                  associator_naturality]
          _ = (C.mor.coactR ≫ (C.mor.M ◁ C.obj.comul)) ≫
                (G.mor ⊗ₘ (G.obj.hom ⊗ₘ θ.app)) := by rw [C.mor.coassocR]
          _ = C.mor.coactR ≫ (G.mor ⊗ₘ (C.obj.comul ≫ (G.obj.hom ⊗ₘ θ.app))) := by
                simp only [Category.assoc, whiskerLeft_comp_tensorHom]
          _ = C.mor.coactR ≫ (G.mor ⊗ₘ (θ.app ≫ D.mor.coactL)) := by rw [← θ.app_coactL]
          _ = (C.mor.coactR ≫ (G.mor ⊗ₘ θ.app)) ≫ (D.mor.M ◁ D.mor.coactL) := by
                simp only [Category.assoc, ← tensorHom_comp_whiskerLeft]
      have eq4 : (C.mor.coactL ≫ (θ.app ⊗ₘ H.mor)) ≫ cotensorL D.obj D.mor D.mor =
          (C.mor.coactL ≫ (θ.app ⊗ₘ H.mor)) ≫ cotensorR D.obj D.mor D.mor := by
        unfold cotensorL cotensorR
        calc (C.mor.coactL ≫ (θ.app ⊗ₘ H.mor)) ≫ (D.mor.coactR ▷ D.mor.M) ≫
              (α_ D.mor.M D.obj.X D.mor.M).hom
            = C.mor.coactL ≫ ((θ.app ≫ D.mor.coactR) ⊗ₘ H.mor) ≫
                (α_ D.mor.M D.obj.X D.mor.M).hom := by
                simp only [Category.assoc, tensorHom_comp_whiskerRight_assoc]
          _ = C.mor.coactL ≫ ((C.obj.comul ≫ (θ.app ⊗ₘ H.obj.hom)) ⊗ₘ H.mor) ≫
                (α_ D.mor.M D.obj.X D.mor.M).hom := by rw [θ.app_coactR]
          _ = (C.mor.coactL ≫ (C.obj.comul ▷ C.mor.M) ≫ (α_ C.obj.X C.obj.X C.mor.M).hom) ≫
                (θ.app ⊗ₘ (H.obj.hom ⊗ₘ H.mor)) := by
                simp only [Category.assoc, ← whiskerRight_comp_tensorHom_assoc,
                  associator_naturality]
          _ = (C.mor.coactL ≫ (C.obj.X ◁ C.mor.coactL)) ≫
                (θ.app ⊗ₘ (H.obj.hom ⊗ₘ H.mor)) := by rw [C.mor.coassocL]
          _ = C.mor.coactL ≫ (θ.app ⊗ₘ (C.mor.coactL ≫ (H.obj.hom ⊗ₘ H.mor))) := by
                simp only [Category.assoc, whiskerLeft_comp_tensorHom]
          _ = C.mor.coactL ≫ (θ.app ⊗ₘ (H.mor ≫ D.mor.coactL)) := by rw [← H.mor_coactL]
          _ = (C.mor.coactL ≫ (θ.app ⊗ₘ H.mor)) ≫ (D.mor.M ◁ D.mor.coactL) := by
                simp only [Category.assoc, ← tensorHom_comp_whiskerLeft]
      let q1 : C.mor.M ⟶ cotensor D.obj D.mor D.mor :=
        equalizer.lift (C.mor.coactR ≫ (F.mor ⊗ₘ η.app)) eq1
      let q2 : C.mor.M ⟶ cotensor D.obj D.mor D.mor :=
        equalizer.lift (C.mor.coactL ≫ (η.app ⊗ₘ G.mor)) eq2
      let q3 : C.mor.M ⟶ cotensor D.obj D.mor D.mor :=
        equalizer.lift (C.mor.coactR ≫ (G.mor ⊗ₘ θ.app)) eq3
      let q4 : C.mor.M ⟶ cotensor D.obj D.mor D.mor :=
        equalizer.lift (C.mor.coactL ≫ (θ.app ⊗ₘ H.mor)) eq4
      have hq12 : q1 ≫ D.compMor = q2 ≫ D.compMor :=
        η.naturality q1 q2 (𝟙 C.mor.M)
          (by rw [Category.id_comp]; exact equalizer.lift_ι _ eq1)
          (by rw [Category.id_comp]; exact equalizer.lift_ι _ eq2)
      have hq34 : q3 ≫ D.compMor = q4 ≫ D.compMor :=
        θ.naturality q3 q4 (𝟙 C.mor.M)
          (by rw [Category.id_comp]; exact equalizer.lift_ι _ eq3)
          (by rw [Category.id_comp]; exact equalizer.lift_ι _ eq4)
      let pηθ : C.obj.X ⟶ cotensor D.obj D.mor D.mor := pairLift η0 θ0
      -- Right coaction of `q1 ≫ D.compMor` and left coaction of `q3 ≫ D.compMor`
      have hq1R : q1 ≫ D.compMor ≫ D.mor.coactR =
          C.mor.coactR ≫ ((q1 ≫ D.compMor) ⊗ₘ G.obj.hom) := by
        have hk : (C.mor.coactR ≫ (q1 ⊗ₘ G.obj.hom)) ≫
              (cotensorι D.obj D.mor D.mor ▷ D.obj.X) ≫ (α_ D.mor.M D.mor.M D.obj.X).hom =
            q1 ≫ cotensorι D.obj D.mor D.mor ≫ (D.mor.M ◁ D.mor.coactR) := by
          have hι : q1 ≫ cotensorι D.obj D.mor D.mor = C.mor.coactR ≫ (F.mor ⊗ₘ η.app) :=
            equalizer.lift_ι _ eq1
          calc (C.mor.coactR ≫ (q1 ⊗ₘ G.obj.hom)) ≫
                (cotensorι D.obj D.mor D.mor ▷ D.obj.X) ≫ (α_ D.mor.M D.mor.M D.obj.X).hom
              = C.mor.coactR ≫ ((q1 ≫ cotensorι D.obj D.mor D.mor) ⊗ₘ G.obj.hom) ≫
                  (α_ D.mor.M D.mor.M D.obj.X).hom := by
                  simp only [Category.assoc, tensorHom_comp_whiskerRight_assoc]
            _ = C.mor.coactR ≫ ((C.mor.coactR ≫ (F.mor ⊗ₘ η.app)) ⊗ₘ G.obj.hom) ≫
                  (α_ D.mor.M D.mor.M D.obj.X).hom := by rw [hι]
            _ = (C.mor.coactR ≫ (C.mor.coactR ▷ C.obj.X) ≫ (α_ C.mor.M C.obj.X C.obj.X).hom) ≫
                  (F.mor ⊗ₘ (η.app ⊗ₘ G.obj.hom)) := by
                  simp only [Category.assoc, ← whiskerRight_comp_tensorHom_assoc,
                    associator_naturality]
            _ = (C.mor.coactR ≫ (C.mor.M ◁ C.obj.comul)) ≫ (F.mor ⊗ₘ (η.app ⊗ₘ G.obj.hom)) := by
                  rw [C.mor.coassocR]
            _ = C.mor.coactR ≫ (F.mor ⊗ₘ (C.obj.comul ≫ (η.app ⊗ₘ G.obj.hom))) := by
                  simp only [Category.assoc, whiskerLeft_comp_tensorHom]
            _ = C.mor.coactR ≫ (F.mor ⊗ₘ (η.app ≫ D.mor.coactR)) := by rw [← η.app_coactR]
            _ = (C.mor.coactR ≫ (F.mor ⊗ₘ η.app)) ≫ (D.mor.M ◁ D.mor.coactR) := by
                  simp only [Category.assoc, ← tensorHom_comp_whiskerLeft]
            _ = q1 ≫ cotensorι D.obj D.mor D.mor ≫ (D.mor.M ◁ D.mor.coactR) := by
                  rw [← hι, Category.assoc]
        rw [D.compMor_coactR q1 (C.mor.coactR ≫ (q1 ⊗ₘ G.obj.hom)) hk, Category.assoc,
          tensorHom_comp_whiskerRight]
      have hq3L : q3 ≫ D.compMor ≫ D.mor.coactL =
          C.mor.coactL ≫ (G.obj.hom ⊗ₘ (q3 ≫ D.compMor)) := by
        have hk : (C.mor.coactL ≫ (G.obj.hom ⊗ₘ q3)) ≫ (D.obj.X ◁ cotensorι D.obj D.mor D.mor) =
            q3 ≫ cotensorι D.obj D.mor D.mor ≫ (D.mor.coactL ▷ D.mor.M) ≫
              (α_ D.obj.X D.mor.M D.mor.M).hom := by
          have hι : q3 ≫ cotensorι D.obj D.mor D.mor = C.mor.coactR ≫ (G.mor ⊗ₘ θ.app) :=
            equalizer.lift_ι _ eq3
          calc (C.mor.coactL ≫ (G.obj.hom ⊗ₘ q3)) ≫ (D.obj.X ◁ cotensorι D.obj D.mor D.mor)
              = C.mor.coactL ≫ (G.obj.hom ⊗ₘ (q3 ≫ cotensorι D.obj D.mor D.mor)) := by
                  rw [Category.assoc, tensorHom_comp_whiskerLeft]
            _ = C.mor.coactL ≫ (G.obj.hom ⊗ₘ (C.mor.coactR ≫ (G.mor ⊗ₘ θ.app))) := by rw [hι]
            _ = (C.mor.coactL ≫ (C.obj.X ◁ C.mor.coactR)) ≫ (G.obj.hom ⊗ₘ (G.mor ⊗ₘ θ.app)) := by
                  rw [Category.assoc, whiskerLeft_comp_tensorHom]
            _ = (C.mor.coactR ≫ (C.mor.coactL ▷ C.obj.X) ≫ (α_ C.obj.X C.mor.M C.obj.X).hom) ≫
                  (G.obj.hom ⊗ₘ (G.mor ⊗ₘ θ.app)) := by rw [C.mor.bicom]
            _ = C.mor.coactR ≫ (C.mor.coactL ▷ C.obj.X) ≫
                  ((G.obj.hom ⊗ₘ G.mor) ⊗ₘ θ.app) ≫ (α_ D.obj.X D.mor.M D.mor.M).hom := by
                  simp only [Category.assoc, associator_naturality]
            _ = C.mor.coactR ≫ ((C.mor.coactL ≫ (G.obj.hom ⊗ₘ G.mor)) ⊗ₘ θ.app) ≫
                  (α_ D.obj.X D.mor.M D.mor.M).hom := by
                  simp only [whiskerRight_comp_tensorHom_assoc]
            _ = C.mor.coactR ≫ ((G.mor ≫ D.mor.coactL) ⊗ₘ θ.app) ≫
                  (α_ D.obj.X D.mor.M D.mor.M).hom := by rw [← G.mor_coactL]
            _ = (C.mor.coactR ≫ (G.mor ⊗ₘ θ.app)) ≫ (D.mor.coactL ▷ D.mor.M) ≫
                  (α_ D.obj.X D.mor.M D.mor.M).hom := by
                  simp only [Category.assoc, ← tensorHom_comp_whiskerRight_assoc]
            _ = q3 ≫ cotensorι D.obj D.mor D.mor ≫ (D.mor.coactL ▷ D.mor.M) ≫
                  (α_ D.obj.X D.mor.M D.mor.M).hom := by
                  rw [← hι, Category.assoc]
        rw [D.compMor_coactL q3 (C.mor.coactL ≫ (G.obj.hom ⊗ₘ q3)) hk, Category.assoc,
          tensorHom_comp_whiskerLeft]
      -- Construct `pMid` and `pMid2`
      have eqMid1 : (a ≫ C.mor.coactR ≫ ((q1 ≫ D.compMor) ⊗ₘ θ.app)) ≫ cotensorL D.obj D.mor D.mor =
          (a ≫ C.mor.coactR ≫ ((q1 ≫ D.compMor) ⊗ₘ θ.app)) ≫ cotensorR D.obj D.mor D.mor := by
        unfold cotensorL cotensorR
        calc (a ≫ C.mor.coactR ≫ ((q1 ≫ D.compMor) ⊗ₘ θ.app)) ≫ (D.mor.coactR ▷ D.mor.M) ≫
              (α_ D.mor.M D.obj.X D.mor.M).hom
            = a ≫ C.mor.coactR ≫ (((q1 ≫ D.compMor) ≫ D.mor.coactR) ⊗ₘ θ.app) ≫
                (α_ D.mor.M D.obj.X D.mor.M).hom := by
                simp only [Category.assoc, tensorHom_comp_whiskerRight_assoc]
          _ = a ≫ C.mor.coactR ≫ ((C.mor.coactR ≫ ((q1 ≫ D.compMor) ⊗ₘ G.obj.hom)) ⊗ₘ θ.app) ≫
                (α_ D.mor.M D.obj.X D.mor.M).hom := by rw [Category.assoc, hq1R]
          _ = a ≫ (C.mor.coactR ≫ (C.mor.coactR ▷ C.obj.X) ≫ (α_ C.mor.M C.obj.X C.obj.X).hom) ≫
                ((q1 ≫ D.compMor) ⊗ₘ (G.obj.hom ⊗ₘ θ.app)) := by
                simp only [Category.assoc, ← whiskerRight_comp_tensorHom_assoc,
                  associator_naturality]
          _ = a ≫ (C.mor.coactR ≫ (C.mor.M ◁ C.obj.comul)) ≫
                ((q1 ≫ D.compMor) ⊗ₘ (G.obj.hom ⊗ₘ θ.app)) := by rw [C.mor.coassocR]
          _ = a ≫ C.mor.coactR ≫ ((q1 ≫ D.compMor) ⊗ₘ (C.obj.comul ≫ (G.obj.hom ⊗ₘ θ.app))) := by
                simp only [Category.assoc, whiskerLeft_comp_tensorHom]
          _ = a ≫ C.mor.coactR ≫ ((q1 ≫ D.compMor) ⊗ₘ (θ.app ≫ D.mor.coactL)) := by
                rw [← θ.app_coactL]
          _ = (a ≫ C.mor.coactR ≫ ((q1 ≫ D.compMor) ⊗ₘ θ.app)) ≫ (D.mor.M ◁ D.mor.coactL) := by
                simp only [Category.assoc, ← tensorHom_comp_whiskerLeft]
      have eqMid2 : (a ≫ C.mor.coactL ≫ (η.app ⊗ₘ (q3 ≫ D.compMor))) ≫ cotensorL D.obj D.mor D.mor =
          (a ≫ C.mor.coactL ≫ (η.app ⊗ₘ (q3 ≫ D.compMor))) ≫ cotensorR D.obj D.mor D.mor := by
        unfold cotensorL cotensorR
        calc (a ≫ C.mor.coactL ≫ (η.app ⊗ₘ (q3 ≫ D.compMor))) ≫ (D.mor.coactR ▷ D.mor.M) ≫
              (α_ D.mor.M D.obj.X D.mor.M).hom
            = a ≫ C.mor.coactL ≫ ((η.app ≫ D.mor.coactR) ⊗ₘ (q3 ≫ D.compMor)) ≫
                (α_ D.mor.M D.obj.X D.mor.M).hom := by
                simp only [Category.assoc, tensorHom_comp_whiskerRight_assoc]
          _ = a ≫ C.mor.coactL ≫ ((C.obj.comul ≫ (η.app ⊗ₘ G.obj.hom)) ⊗ₘ (q3 ≫ D.compMor)) ≫
                (α_ D.mor.M D.obj.X D.mor.M).hom := by rw [η.app_coactR]
          _ = a ≫ (C.mor.coactL ≫ (C.obj.comul ▷ C.mor.M) ≫ (α_ C.obj.X C.obj.X C.mor.M).hom) ≫
                (η.app ⊗ₘ (G.obj.hom ⊗ₘ (q3 ≫ D.compMor))) := by
                simp only [Category.assoc, ← whiskerRight_comp_tensorHom_assoc,
                  associator_naturality]
          _ = a ≫ (C.mor.coactL ≫ (C.obj.X ◁ C.mor.coactL)) ≫
                (η.app ⊗ₘ (G.obj.hom ⊗ₘ (q3 ≫ D.compMor))) := by rw [C.mor.coassocL]
          _ = a ≫ C.mor.coactL ≫ (η.app ⊗ₘ (C.mor.coactL ≫ (G.obj.hom ⊗ₘ (q3 ≫ D.compMor)))) := by
                simp only [Category.assoc, whiskerLeft_comp_tensorHom]
          _ = a ≫ C.mor.coactL ≫ (η.app ⊗ₘ ((q3 ≫ D.compMor) ≫ D.mor.coactL)) := by
                rw [Category.assoc, ← hq3L]
          _ = (a ≫ C.mor.coactL ≫ (η.app ⊗ₘ (q3 ≫ D.compMor))) ≫ (D.mor.M ◁ D.mor.coactL) := by
                simp only [Category.assoc, whiskerLeft_comp, ← tensorHom_comp_whiskerLeft]
      let pMid : W ⟶ cotensor D.obj D.mor D.mor :=
        equalizer.lift (a ≫ C.mor.coactR ≫ ((q1 ≫ D.compMor) ⊗ₘ θ.app)) eqMid1
      let pMid2 : W ⟶ cotensor D.obj D.mor D.mor :=
        equalizer.lift (a ≫ C.mor.coactL ≫ (η.app ⊗ₘ (q3 ≫ D.compMor))) eqMid2
      have hstep1 : pMid ≫ D.compMor = hR ≫ D.compMor := by
        refine D.comp_assoc
          (a ≫ C.mor.coactR ≫ (q1 ⊗ₘ θ.app))
          (a ≫ C.mor.coactR ≫ (F.mor ⊗ₘ pηθ))
          pMid hR ?_ ?_ ?_
        · have hι1 : q1 ≫ cotensorι D.obj D.mor D.mor = C.mor.coactR ≫ (F.mor ⊗ₘ η.app) :=
            equalizer.lift_ι _ eq1
          have hιp : pηθ ≫ cotensorι D.obj D.mor D.mor = C.obj.comul ≫ (η.app ⊗ₘ θ.app) :=
            pairLift_ι η0 θ0
          calc (a ≫ C.mor.coactR ≫ (q1 ⊗ₘ θ.app)) ≫
                (cotensorι D.obj D.mor D.mor ▷ D.mor.M) ≫ (α_ D.mor.M D.mor.M D.mor.M).hom
              = a ≫ C.mor.coactR ≫ ((q1 ≫ cotensorι D.obj D.mor D.mor) ⊗ₘ θ.app) ≫
                  (α_ D.mor.M D.mor.M D.mor.M).hom := by
                  simp only [Category.assoc, tensorHom_comp_whiskerRight_assoc]
            _ = a ≫ C.mor.coactR ≫ ((C.mor.coactR ≫ (F.mor ⊗ₘ η.app)) ⊗ₘ θ.app) ≫
                  (α_ D.mor.M D.mor.M D.mor.M).hom := by rw [hι1]
            _ = a ≫ (C.mor.coactR ≫ (C.mor.coactR ▷ C.obj.X) ≫ (α_ C.mor.M C.obj.X C.obj.X).hom) ≫
                  (F.mor ⊗ₘ (η.app ⊗ₘ θ.app)) := by
                  simp only [Category.assoc, ← whiskerRight_comp_tensorHom_assoc,
                    associator_naturality]
            _ = a ≫ (C.mor.coactR ≫ (C.mor.M ◁ C.obj.comul)) ≫ (F.mor ⊗ₘ (η.app ⊗ₘ θ.app)) := by
                  rw [C.mor.coassocR]
            _ = a ≫ C.mor.coactR ≫ (F.mor ⊗ₘ (C.obj.comul ≫ (η.app ⊗ₘ θ.app))) := by
                  simp only [Category.assoc, whiskerLeft_comp_tensorHom]
            _ = a ≫ C.mor.coactR ≫ (F.mor ⊗ₘ (pηθ ≫ cotensorι D.obj D.mor D.mor)) := by rw [← hιp]
            _ = (a ≫ C.mor.coactR ≫ (F.mor ⊗ₘ pηθ)) ≫ (D.mor.M ◁ cotensorι D.obj D.mor D.mor) := by
                  simp only [Category.assoc, ← tensorHom_comp_whiskerLeft]
        · have hι : pMid ≫ cotensorι D.obj D.mor D.mor =
              a ≫ C.mor.coactR ≫ ((q1 ≫ D.compMor) ⊗ₘ θ.app) := equalizer.lift_ι _ eqMid1
          rw [hι, Category.assoc, Category.assoc, ← tensorHom_comp_whiskerRight]
        · rw [hReq, Category.assoc, Category.assoc]
          change a ≫ C.mor.coactR ≫ (F.mor ⊗ₘ (pηθ ≫ D.compMor)) =
            a ≫ C.mor.coactR ≫ (F.mor ⊗ₘ pηθ) ≫ D.mor.M ◁ D.compMor
          rw [← tensorHom_comp_whiskerLeft]
      have hstep2 : pMid ≫ D.compMor = pMid2 ≫ D.compMor := by
        refine D.comp_assoc
          (a ≫ C.mor.coactR ≫ (q2 ⊗ₘ θ.app))
          (a ≫ C.mor.coactL ≫ (η.app ⊗ₘ q3))
          pMid pMid2 ?_ ?_ ?_
        · have hι2 : q2 ≫ cotensorι D.obj D.mor D.mor = C.mor.coactL ≫ (η.app ⊗ₘ G.mor) :=
            equalizer.lift_ι _ eq2
          have hι3 : q3 ≫ cotensorι D.obj D.mor D.mor = C.mor.coactR ≫ (G.mor ⊗ₘ θ.app) :=
            equalizer.lift_ι _ eq3
          calc (a ≫ C.mor.coactR ≫ (q2 ⊗ₘ θ.app)) ≫
                (cotensorι D.obj D.mor D.mor ▷ D.mor.M) ≫ (α_ D.mor.M D.mor.M D.mor.M).hom
              = a ≫ C.mor.coactR ≫ ((q2 ≫ cotensorι D.obj D.mor D.mor) ⊗ₘ θ.app) ≫
                  (α_ D.mor.M D.mor.M D.mor.M).hom := by
                  simp only [Category.assoc, tensorHom_comp_whiskerRight_assoc]
            _ = a ≫ C.mor.coactR ≫ ((C.mor.coactL ≫ (η.app ⊗ₘ G.mor)) ⊗ₘ θ.app) ≫
                  (α_ D.mor.M D.mor.M D.mor.M).hom := by rw [hι2]
            _ = a ≫ (C.mor.coactR ≫ (C.mor.coactL ▷ C.obj.X) ≫ (α_ C.obj.X C.mor.M C.obj.X).hom) ≫
                  (η.app ⊗ₘ (G.mor ⊗ₘ θ.app)) := by
                  simp only [Category.assoc, ← whiskerRight_comp_tensorHom_assoc,
                    associator_naturality]
            _ = a ≫ (C.mor.coactL ≫ (C.obj.X ◁ C.mor.coactR)) ≫ (η.app ⊗ₘ (G.mor ⊗ₘ θ.app)) := by
                  rw [← C.mor.bicom]
            _ = a ≫ C.mor.coactL ≫ (η.app ⊗ₘ (C.mor.coactR ≫ (G.mor ⊗ₘ θ.app))) := by
                  simp only [Category.assoc, whiskerLeft_comp_tensorHom]
            _ = a ≫ C.mor.coactL ≫ (η.app ⊗ₘ (q3 ≫ cotensorι D.obj D.mor D.mor)) := by rw [← hι3]
            _ = (a ≫ C.mor.coactL ≫ (η.app ⊗ₘ q3)) ≫ (D.mor.M ◁ cotensorι D.obj D.mor D.mor) := by
                  simp only [Category.assoc, ← tensorHom_comp_whiskerLeft]
        · have hι : pMid ≫ cotensorι D.obj D.mor D.mor =
              a ≫ C.mor.coactR ≫ ((q1 ≫ D.compMor) ⊗ₘ θ.app) := equalizer.lift_ι _ eqMid1
          rw [hι, hq12, Category.assoc, Category.assoc, ← tensorHom_comp_whiskerRight]
        · have hι : pMid2 ≫ cotensorι D.obj D.mor D.mor =
              a ≫ C.mor.coactL ≫ (η.app ⊗ₘ (q3 ≫ D.compMor)) := equalizer.lift_ι _ eqMid2
          rw [hι, Category.assoc, Category.assoc, ← tensorHom_comp_whiskerLeft]
      have hstep3 : hL ≫ D.compMor = pMid2 ≫ D.compMor := by
        refine D.comp_assoc
          (a ≫ C.mor.coactL ≫ (pηθ ⊗ₘ H.mor))
          (a ≫ C.mor.coactL ≫ (η.app ⊗ₘ q4))
          hL pMid2 ?_ ?_ ?_
        · have hιp : pηθ ≫ cotensorι D.obj D.mor D.mor = C.obj.comul ≫ (η.app ⊗ₘ θ.app) :=
            pairLift_ι η0 θ0
          have hι4 : q4 ≫ cotensorι D.obj D.mor D.mor = C.mor.coactL ≫ (θ.app ⊗ₘ H.mor) :=
            equalizer.lift_ι _ eq4
          calc (a ≫ C.mor.coactL ≫ (pηθ ⊗ₘ H.mor)) ≫
                (cotensorι D.obj D.mor D.mor ▷ D.mor.M) ≫ (α_ D.mor.M D.mor.M D.mor.M).hom
              = a ≫ C.mor.coactL ≫ ((pηθ ≫ cotensorι D.obj D.mor D.mor) ⊗ₘ H.mor) ≫
                  (α_ D.mor.M D.mor.M D.mor.M).hom := by
                  simp only [Category.assoc, tensorHom_comp_whiskerRight_assoc]
            _ = a ≫ C.mor.coactL ≫ ((C.obj.comul ≫ (η.app ⊗ₘ θ.app)) ⊗ₘ H.mor) ≫
                  (α_ D.mor.M D.mor.M D.mor.M).hom := by rw [hιp]
            _ = a ≫ (C.mor.coactL ≫ (C.obj.comul ▷ C.mor.M) ≫ (α_ C.obj.X C.obj.X C.mor.M).hom) ≫
                  (η.app ⊗ₘ (θ.app ⊗ₘ H.mor)) := by
                  simp only [Category.assoc, ← whiskerRight_comp_tensorHom_assoc,
                    associator_naturality]
            _ = a ≫ (C.mor.coactL ≫ (C.obj.X ◁ C.mor.coactL)) ≫ (η.app ⊗ₘ (θ.app ⊗ₘ H.mor)) := by
                  rw [C.mor.coassocL]
            _ = a ≫ C.mor.coactL ≫ (η.app ⊗ₘ (C.mor.coactL ≫ (θ.app ⊗ₘ H.mor))) := by
                  simp only [Category.assoc, whiskerLeft_comp_tensorHom]
            _ = a ≫ C.mor.coactL ≫ (η.app ⊗ₘ (q4 ≫ cotensorι D.obj D.mor D.mor)) := by rw [← hι4]
            _ = (a ≫ C.mor.coactL ≫ (η.app ⊗ₘ q4)) ≫ (D.mor.M ◁ cotensorι D.obj D.mor D.mor) := by
                  simp only [Category.assoc, ← tensorHom_comp_whiskerLeft]
        · rw [hLeq, Category.assoc, Category.assoc]
          change a ≫ C.mor.coactL ≫ ((pηθ ≫ D.compMor) ⊗ₘ H.mor) =
            a ≫ C.mor.coactL ≫ (pηθ ⊗ₘ H.mor) ≫ D.compMor ▷ D.mor.M
          rw [tensorHom_comp_whiskerRight]
        · have hι : pMid2 ≫ cotensorι D.obj D.mor D.mor =
              a ≫ C.mor.coactL ≫ (η.app ⊗ₘ (q3 ≫ D.compMor)) := equalizer.lift_ι _ eqMid2
          rw [hι, hq34, Category.assoc, Category.assoc, ← tensorHom_comp_whiskerLeft]
      exact hstep1.symm.trans (hstep2.trans hstep3.symm) }

private noncomputable def canonicalExternalisation (V : Type u) [Category.{v} V]
    [MonoidalCategory V] [HasEqualizers V] : ExternalisationData V where
  obj := extObj
  funMap := extFun
  natMap := extNat
  funMap_id {C} F hF X := by
    refine CategoryTheory.Functor.ext (fun f => by
      change ComonoidHom.comp f F.obj = f
      rw [hF.1]; exact comonoidHom_ext (Category.comp_id f.hom)) (fun f g α => ?_)
    apply extMor_ext
    rw [eqToHom_comp_extMor_val C X]
    change α.val ≫ F.mor = α.val
    rw [hF.2, Category.comp_id]
  funMap_comp {B C D} F G H hH X := by
    refine CategoryTheory.Functor.ext (fun f => by
      change ComonoidHom.comp f H.obj = ComonoidHom.comp (ComonoidHom.comp f F.obj) G.obj
      rw [hH.1]; exact comonoidHom_ext (Category.assoc f.hom F.obj.hom G.obj.hom).symm)
      (fun f g α => ?_)
    apply extMor_ext
    rw [eqToHom_comp_extMor_val D X]
    change α.val ≫ H.mor = (α.val ≫ F.mor) ≫ G.mor
    rw [hH.2, Category.assoc]
  natMap_id {C D} F η hη X := by
    ext f
    apply extMor_ext
    change f.hom ≫ η.app = (f.hom ≫ F.obj.hom) ≫ D.idMor
    rw [hη, Category.assoc]
  natMap_vcomp {C D} {F G H} η θ := by
    refine ⟨internalNatVComp η θ, ?_, ?_⟩
    · intro h heq
      change pairLift _ _ ≫ D.compMor = h ≫ D.compMor
      congr 1
      apply equalizer.hom_ext
      change pairLift _ _ ≫ cotensorι D.obj D.mor D.mor = h ≫ cotensorι D.obj D.mor D.mor
      rw [pairLift_ι, heq]
    · intro X
      ext (f : ComonoidHom X C.obj)
      apply extMor_ext
      change f.hom ≫ pairLift _ _ ≫ D.compMor =
        pairLift (extNatComp η f) (extNatComp θ f) ≫ D.compMor
      rw [← Category.assoc]
      congr 1
      apply equalizer.hom_ext
      change (f.hom ≫ pairLift _ _) ≫ cotensorι D.obj D.mor D.mor =
        pairLift (extNatComp η f) (extNatComp θ f) ≫ cotensorι D.obj D.mor D.mor
      rw [Category.assoc, pairLift_ι, pairLift_ι, ← Category.assoc, f.hom_comul,
        Category.assoc, tensorHom_comp_tensorHom]
      rfl
  natMap_whiskerL {C D E} {F G} {FH GH} H hFH hGH η ζ hζ X f := by
    apply extMor_ext
    rw [eqToHom_comp_extMor_val E X]
    change f.hom ≫ ζ.app = (f.hom ≫ η.app) ≫ H.mor
    rw [hζ, Category.assoc]
  natMap_whiskerR {B C D} K {F G} {KF KG} hKF hKG η ζ hζ X f := by
    apply extMor_ext
    rw [eqToHom_comp_extMor_val D X]
    change f.hom ≫ ζ.app = (f.hom ≫ K.obj.hom) ≫ η.app
    rw [hζ, Category.assoc]
  natMap_injective {C D} {F G} η θ h := by
    apply internalNatTrans_ext
    have happ := congrArg (fun t => ((t.app C.obj).app (ComonoidHom.id C.obj)).val) h
    change 𝟙 C.obj.X ≫ η.app = 𝟙 C.obj.X ≫ θ.app at happ
    simpa only [Category.id_comp] using happ
  fiberObjEquiv C X := Equiv.refl _
  fiberHomEquiv C X f g := Equiv.refl _
  fiber_id C X f := rfl
  fiber_comp C X {_ _ _} α β := ⟨pairLift α β, pairLift_ι α β, rfl⟩
  fiber_reindex_obj C {_ _} u f := rfl
  fiber_reindex_map C {_ _} u {_ _} α := rfl
  funMap_obj {_ _} F X f := rfl
  funMap_map {_ _} F X {_ _} α := rfl
  natMap_app {_ _ _ _} η X f := rfl

/-! ### Section 2: Cartesian monoidal categories — regularity, Comon(E) ≅ E, 2-full-faithfulness -/

private lemma cartesian_preserves_eq_left {E : Type u} [Category.{v} E]
    [CartesianMonoidalCategory E] [HasEqualizers E] (A : E) :
    PreservesLimitsOfShape WalkingParallelPair (tensorLeft A) where
  preservesLimit {K} :=
    { preserves := fun {c} hc => Nonempty.intro
        { lift := fun s =>
            let s' : Cone K :=
              { pt := s.pt
                π :=
                  { app := fun j => s.π.app j ≫ snd A (K.obj j)
                    naturality := fun {j1 j2} g => by
                      have hw := s.w g
                      dsimp at hw ⊢
                      rw [Category.id_comp, ← hw, Category.assoc, whiskerLeft_snd,
                        ← Category.assoc] } }
            lift (s.π.app .zero ≫ fst A (K.obj .zero)) (hc.lift s')
          fac := fun s j => by
            let s' : Cone K :=
              { pt := s.pt
                π :=
                  { app := fun j => s.π.app j ≫ snd A (K.obj j)
                    naturality := fun {j1 j2} g => by
                      have hw := s.w g
                      dsimp at hw ⊢
                      rw [Category.id_comp, ← hw, Category.assoc, whiskerLeft_snd,
                        ← Category.assoc] } }
            dsimp
            cases j with
            | zero =>
              apply CartesianMonoidalCategory.hom_ext
              · rw [Category.assoc, whiskerLeft_fst, lift_fst]
              · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, lift_snd]
                exact hc.fac s' .zero
            | one =>
              have h0 : lift (s.π.app .zero ≫ fst A (K.obj .zero)) (hc.lift s') ≫
                  (A ◁ c.π.app .zero) = s.π.app .zero := by
                apply CartesianMonoidalCategory.hom_ext
                · rw [Category.assoc, whiskerLeft_fst, lift_fst]
                · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, lift_snd]
                  exact hc.fac s' .zero
              have hc1 : c.π.app .zero ≫ K.map WalkingParallelPairHom.left = c.π.app .one := by
                have := c.w WalkingParallelPairHom.left
                simpa using this
              have hs1 : s.π.app .zero ≫ (A ◁ K.map WalkingParallelPairHom.left) =
                  s.π.app .one := by
                have := s.w WalkingParallelPairHom.left
                simpa using this
              rw [← hc1, whiskerLeft_comp, ← Category.assoc, h0, hs1]
          uniq := fun s m hm => by
            let s' : Cone K :=
              { pt := s.pt
                π :=
                  { app := fun j => s.π.app j ≫ snd A (K.obj j)
                    naturality := fun {j1 j2} g => by
                      have hw := s.w g
                      dsimp at hw ⊢
                      rw [Category.id_comp, ← hw, Category.assoc, whiskerLeft_snd,
                        ← Category.assoc] } }
            apply CartesianMonoidalCategory.hom_ext
            · rw [lift_fst]
              have h0 := hm .zero
              dsimp at h0
              rw [← h0, Category.assoc, whiskerLeft_fst]
            · rw [lift_snd]
              refine hc.uniq s' (m ≫ snd A c.pt) (fun j => ?_)
              have hj := hm j
              dsimp at hj
              rw [Category.assoc, ← whiskerLeft_snd, ← Category.assoc, hj] } }

private lemma cartesian_preserves_eq_right {E : Type u} [Category.{v} E]
    [CartesianMonoidalCategory E] [HasEqualizers E] (A : E) :
    PreservesLimitsOfShape WalkingParallelPair (tensorRight A) where
  preservesLimit {K} :=
    { preserves := fun {c} hc => Nonempty.intro
        { lift := fun s =>
            let s' : Cone K :=
              { pt := s.pt
                π :=
                  { app := fun j => s.π.app j ≫ fst (K.obj j) A
                    naturality := fun {j1 j2} g => by
                      have hw := s.w g
                      dsimp at hw ⊢
                      rw [Category.id_comp, ← hw, Category.assoc, whiskerRight_fst,
                        ← Category.assoc] } }
            lift (hc.lift s') (s.π.app .zero ≫ snd (K.obj .zero) A)
          fac := fun s j => by
            let s' : Cone K :=
              { pt := s.pt
                π :=
                  { app := fun j => s.π.app j ≫ fst (K.obj j) A
                    naturality := fun {j1 j2} g => by
                      have hw := s.w g
                      dsimp at hw ⊢
                      rw [Category.id_comp, ← hw, Category.assoc, whiskerRight_fst,
                        ← Category.assoc] } }
            dsimp
            cases j with
            | zero =>
              apply CartesianMonoidalCategory.hom_ext
              · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst]
                exact hc.fac s' .zero
              · rw [Category.assoc, whiskerRight_snd]
                exact lift_snd _ _
            | one =>
              have h0 : lift (hc.lift s') (s.π.app .zero ≫ snd (K.obj .zero) A) ≫
                  (c.π.app .zero ▷ A) = s.π.app .zero := by
                apply CartesianMonoidalCategory.hom_ext
                · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst]
                  exact hc.fac s' .zero
                · rw [Category.assoc, whiskerRight_snd]
                  exact lift_snd _ _
              have hc1 : c.π.app .zero ≫ K.map WalkingParallelPairHom.left = c.π.app .one := by
                have := c.w WalkingParallelPairHom.left
                simpa using this
              have hs1 : s.π.app .zero ≫ (K.map WalkingParallelPairHom.left ▷ A) =
                  s.π.app .one := by
                have := s.w WalkingParallelPairHom.left
                simpa using this
              rw [← hc1, comp_whiskerRight, ← Category.assoc, h0, hs1]
          uniq := fun s m hm => by
            let s' : Cone K :=
              { pt := s.pt
                π :=
                  { app := fun j => s.π.app j ≫ fst (K.obj j) A
                    naturality := fun {j1 j2} g => by
                      have hw := s.w g
                      dsimp at hw ⊢
                      rw [Category.id_comp, ← hw, Category.assoc, whiskerRight_fst,
                        ← Category.assoc] } }
            apply CartesianMonoidalCategory.hom_ext
            · rw [lift_fst]
              refine hc.uniq s' (m ≫ fst c.pt A) (fun j => ?_)
              have hj := hm j
              dsimp at hj
              rw [Category.assoc, ← whiskerRight_fst, ← Category.assoc, hj]
            · rw [lift_snd]
              have h0 := hm .zero
              dsimp at h0
              rw [← h0, Category.assoc, whiskerRight_snd] } }

private lemma cartesian_regular (E : Type u) [Category.{v} E]
    [CartesianMonoidalCategory E] [HasEqualizers E] : RegularMonoidalCategory E where
  preservesLeft := cartesian_preserves_eq_left
  preservesRight := cartesian_preserves_eq_right

private def cartComon {E : Type u} [Category.{v} E] [CartesianMonoidalCategory E]
    (X : E) : Comonoid E where
  X := X
  comul := lift (𝟙 X) (𝟙 X)
  counit := toUnit X
  coassoc := by
    apply CartesianMonoidalCategory.hom_ext
    · calc (lift (𝟙 X) (𝟙 X) ≫ (lift (𝟙 X) (𝟙 X) ▷ X) ≫ (α_ X X X).hom) ≫ fst X (X ⊗ X)
          = lift (𝟙 X) (𝟙 X) ≫ ((lift (𝟙 X) (𝟙 X) ▷ X) ≫ fst (X ⊗ X) X) ≫ fst X X := by
              simp only [Category.assoc, associator_hom_fst]
        _ = (lift (𝟙 X) (𝟙 X) ≫ fst X X) ≫ lift (𝟙 X) (𝟙 X) ≫ fst X X := by
              rw [whiskerRight_fst]; simp only [Category.assoc]
        _ = 𝟙 X := by rw [lift_fst, Category.id_comp]
        _ = (lift (𝟙 X) (𝟙 X) ≫ (X ◁ lift (𝟙 X) (𝟙 X))) ≫ fst X (X ⊗ X) := by
              rw [Category.assoc, whiskerLeft_fst, lift_fst]
    · apply CartesianMonoidalCategory.hom_ext
      · calc ((lift (𝟙 X) (𝟙 X) ≫ (lift (𝟙 X) (𝟙 X) ▷ X) ≫ (α_ X X X).hom) ≫
              snd X (X ⊗ X)) ≫ fst X X
            = lift (𝟙 X) (𝟙 X) ≫ ((lift (𝟙 X) (𝟙 X) ▷ X) ≫ fst (X ⊗ X) X) ≫ snd X X := by
                simp only [Category.assoc, associator_hom_snd_fst]
          _ = (lift (𝟙 X) (𝟙 X) ≫ fst X X) ≫ lift (𝟙 X) (𝟙 X) ≫ snd X X := by
                rw [whiskerRight_fst]; simp only [Category.assoc]
          _ = 𝟙 X := by rw [lift_fst, Category.id_comp, lift_snd]
          _ = ((lift (𝟙 X) (𝟙 X) ≫ (X ◁ lift (𝟙 X) (𝟙 X))) ≫ snd X (X ⊗ X)) ≫ fst X X := by
                rw [Category.assoc (lift (𝟙 X) (𝟙 X)), Category.assoc (lift (𝟙 X) (𝟙 X)),
                  whiskerLeft_snd, Category.assoc (snd X X), ← Category.assoc (lift (𝟙 X) (𝟙 X)),
                  lift_snd, Category.id_comp, lift_fst]
      · calc ((lift (𝟙 X) (𝟙 X) ≫ (lift (𝟙 X) (𝟙 X) ▷ X) ≫ (α_ X X X).hom) ≫
              snd X (X ⊗ X)) ≫ snd X X
            = lift (𝟙 X) (𝟙 X) ≫ (lift (𝟙 X) (𝟙 X) ▷ X) ≫ snd (X ⊗ X) X := by
                simp only [Category.assoc, associator_hom_snd_snd]
          _ = 𝟙 X := by rw [whiskerRight_snd, lift_snd]
          _ = ((lift (𝟙 X) (𝟙 X) ≫ (X ◁ lift (𝟙 X) (𝟙 X))) ≫ snd X (X ⊗ X)) ≫ snd X X := by
                rw [Category.assoc (lift (𝟙 X) (𝟙 X)), Category.assoc (lift (𝟙 X) (𝟙 X)),
                  whiskerLeft_snd, Category.assoc (snd X X), ← Category.assoc (lift (𝟙 X) (𝟙 X)),
                  lift_snd, Category.id_comp]
  counit_left := by
    rw [leftUnitor_hom, whiskerRight_snd, lift_snd]
  counit_right := by
    rw [rightUnitor_hom, whiskerLeft_fst, lift_fst]

private lemma cartComon_eq {E : Type u} [Category.{v} E] [CartesianMonoidalCategory E]
    (c : Comonoid E) : c.comul = lift (𝟙 c.X) (𝟙 c.X) ∧ c.counit = toUnit c.X := by
  refine ⟨?_, toUnit_unique _ _⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst]
    have h := c.counit_right
    rw [rightUnitor_hom, whiskerLeft_fst] at h
    exact h
  · rw [lift_snd]
    have h := c.counit_left
    rw [leftUnitor_hom, whiskerRight_snd] at h
    exact h

private lemma cartesian_comonoid_unique {E : Type u} [Category.{v} E]
    [CartesianMonoidalCategory E] (X : E) : ∃! c : Comonoid E, c.X = X := by
  refine ⟨cartComon X, rfl, fun c hc => ?_⟩
  have hcu := cartComon_eq c
  cases c with
  | mk Y comul counit coassoc cl cr =>
    dsimp only at hc hcu
    subst hc
    cases hcu.1
    cases hcu.2
    rfl

private def cartHom {E : Type u} [Category.{v} E] [CartesianMonoidalCategory E]
    (X Y : Comonoid E) (u : X.X ⟶ Y.X) : ComonoidHom X Y where
  hom := u
  hom_comul := by
    have hX := (cartComon_eq X).1
    have hY := (cartComon_eq Y).1
    rw [hX, hY]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id,
        Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst, Category.id_comp]
    · rw [Category.assoc, lift_snd, Category.comp_id,
        Category.assoc, tensorHom_snd, ← Category.assoc, lift_snd, Category.id_comp]
  hom_counit := toUnit_unique _ _

private lemma cartesian_comonoidHom_unique {E : Type u} [Category.{v} E]
    [CartesianMonoidalCategory E] (X Y : Comonoid E) (u : X.X ⟶ Y.X) :
    ∃! h : ComonoidHom X Y, h.hom = u :=
  ⟨cartHom X Y u, rfl, fun h hh => comonoidHom_ext hh⟩

private lemma eqToHom_fiberHomEquiv_val {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [HasEqualizers V] (EData : ExternalisationData V) (C : InternalCategory V) (X : Comonoid V)
    {a b c d : (EData.obj C).Fiber X} (p : a = b) (q : c = d) (m : b ⟶ c) :
    (EData.fiberHomEquiv C X a d (eqToHom p ≫ m ≫ eqToHom q)).val =
      (EData.fiberHomEquiv C X b c m).val := by
  subst p; subst q; simp

private lemma cart_coactL_eq {E : Type u} [Category.{v} E] [CartesianMonoidalCategory E]
    [HasEqualizers E] (C : InternalCategory E) :
    C.mor.coactL = lift (C.mor.coactL ≫ fst C.obj.X C.mor.M) (𝟙 C.mor.M) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst]
  · rw [lift_snd]
    have h := C.mor.counitL
    rw [leftUnitor_hom, whiskerRight_snd] at h
    exact h

private lemma cart_coactR_eq {E : Type u} [Category.{v} E] [CartesianMonoidalCategory E]
    [HasEqualizers E] (C : InternalCategory E) :
    C.mor.coactR = lift (𝟙 C.mor.M) (C.mor.coactR ≫ snd C.mor.M C.obj.X) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst]
    have h := C.mor.counitR
    rw [rightUnitor_hom, whiskerLeft_fst] at h
    exact h
  · rw [lift_snd]

private def cartUnivMor {E : Type u} [Category.{v} E] [CartesianMonoidalCategory E]
    [HasEqualizers E] (C : InternalCategory E) :
    ExtMor C (cartComon C.mor.M)
      (cartHom (cartComon C.mor.M) C.obj (C.mor.coactL ≫ fst C.obj.X C.mor.M))
      (cartHom (cartComon C.mor.M) C.obj (C.mor.coactR ≫ snd C.mor.M C.obj.X)) where
  val := 𝟙 C.mor.M
  coactL := by
    dsimp only [cartComon, cartHom]
    rw [Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst, Category.id_comp]
    · rw [Category.assoc, tensorHom_snd, ← Category.assoc, lift_snd, Category.id_comp]
      have h := C.mor.counitL
      rw [leftUnitor_hom, whiskerRight_snd] at h
      exact h
  coactR := by
    dsimp only [cartComon, cartHom]
    rw [Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst, Category.id_comp]
      have h := C.mor.counitR
      rw [rightUnitor_hom, whiskerLeft_fst] at h
      exact h
    · rw [Category.assoc, tensorHom_snd, ← Category.assoc, lift_snd, Category.id_comp]

private lemma cart_extMor_src_tgt {E : Type u} [Category.{v} E] [CartesianMonoidalCategory E]
    [HasEqualizers E] {C : InternalCategory E} {X : Comonoid E}
    {f g : ComonoidHom X C.obj} (α : ExtMor C X f g) :
    α.val ≫ C.mor.coactL ≫ fst C.obj.X C.mor.M = f.hom ∧
    α.val ≫ C.mor.coactR ≫ snd C.mor.M C.obj.X = g.hom := by
  have hX := (cartComon_eq X).1
  constructor
  · rw [← Category.assoc, α.coactL, hX, Category.assoc, tensorHom_fst,
      ← Category.assoc, lift_fst, Category.id_comp]
  · rw [← Category.assoc, α.coactR, hX, Category.assoc, tensorHom_snd,
      ← Category.assoc, lift_snd, Category.id_comp]

private lemma cartesian_funMap_bijective {E : Type u} [Category.{v} E]
    [CartesianMonoidalCategory E] [HasEqualizers E]
    (EData : ExternalisationData E) (C D : InternalCategory E) :
    Function.Bijective (EData.funMap (C := C) (D := D)) := by
  let a0 : (EData.obj C).Fiber C.obj := (EData.fiberObjEquiv C C.obj).symm (ComonoidHom.id C.obj)
  have ha0 : EData.fiberObjEquiv C C.obj a0 = ComonoidHom.id C.obj := Equiv.apply_symm_apply _ _
  let X1 : Comonoid E := cartComon C.mor.M
  let fSrc : ComonoidHom X1 C.obj := cartHom X1 C.obj (C.mor.coactL ≫ fst C.obj.X C.mor.M)
  let fTgt : ComonoidHom X1 C.obj := cartHom X1 C.obj (C.mor.coactR ≫ snd C.mor.M C.obj.X)
  let uSrc : (EData.obj C).Fiber X1 := (EData.fiberObjEquiv C X1).symm fSrc
  let uTgt : (EData.obj C).Fiber X1 := (EData.fiberObjEquiv C X1).symm fTgt
  have huSrc : EData.fiberObjEquiv C X1 uSrc = fSrc := Equiv.apply_symm_apply _ _
  have huTgt : EData.fiberObjEquiv C X1 uTgt = fTgt := Equiv.apply_symm_apply _ _
  let uMor : uSrc ⟶ uTgt :=
    (EData.fiberHomEquiv C X1 uSrc uTgt).symm
      { val := 𝟙 C.mor.M
        coactL := by rw [huSrc]; exact (cartUnivMor C).coactL
        coactR := by rw [huTgt]; exact (cartUnivMor C).coactR }
  have huMor : (EData.fiberHomEquiv C X1 uSrc uTgt uMor).val = 𝟙 C.mor.M :=
    congrArg ExtMor.val (Equiv.apply_symm_apply (EData.fiberHomEquiv C X1 uSrc uTgt) _)
  constructor
  · -- Injectivity on 1-cells
    intro F G hFG
    have h0 : F.obj = G.obj := by
      have h1 := EData.funMap_obj F C.obj a0
      have h2 := EData.funMap_obj G C.obj a0
      rw [hFG] at h1
      rw [ha0] at h1 h2
      have := h1.symm.trans h2
      exact comonoidHom_ext (by
        have hhom := congrArg ComonoidHom.hom this
        simpa [ComonoidHom.comp, ComonoidHom.id] using hhom)
    have h1 : F.mor = G.mor := by
      have hm1 := EData.funMap_map F X1 uMor
      have hm2 := EData.funMap_map G X1 uMor
      rw [huMor] at hm1 hm2
      dsimp only [X1, cartComon] at hm1 hm2
      rw [Category.id_comp] at hm1 hm2
      have hsame : (EData.fiberHomEquiv D X1 _ _ (((EData.funMap F).app X1).map uMor)).val =
          (EData.fiberHomEquiv D X1 _ _ (((EData.funMap G).app X1).map uMor)).val := by
        rw [hFG]
      exact hm1.symm.trans (hsame.trans hm2)
    exact internalFunctor_ext h0 h1
  · -- Surjectivity on 1-cells
    intro Φ
    let F0 : ComonoidHom C.obj D.obj := EData.fiberObjEquiv D C.obj ((Φ.app C.obj).obj a0)
    have hΦobj : ∀ (X : Comonoid E) (a : (EData.obj C).Fiber X),
        EData.fiberObjEquiv D X ((Φ.app X).obj a) =
          ComonoidHom.comp (EData.fiberObjEquiv C X a) F0 := by
      intro X a
      let f : ComonoidHom X C.obj := EData.fiberObjEquiv C X a
      have hre : ((EData.obj C).reindex f).obj a0 = a := by
        apply (EData.fiberObjEquiv C X).injective
        rw [EData.fiber_reindex_obj, ha0]
        exact comonoidHom_ext (Category.comp_id f.hom)
      have hnat := Functor.congr_obj (Φ.naturality f) a0
      dsimp only [Functor.comp_obj] at hnat
      rw [hre] at hnat
      rw [← hnat, EData.fiber_reindex_obj]
    let F1 : C.mor.M ⟶ D.mor.M :=
      (EData.fiberHomEquiv D X1 _ _ ((Φ.app X1).map uMor)).val
    have hΦmap : ∀ (X : Comonoid E) {a b : (EData.obj C).Fiber X} (α : a ⟶ b),
        (EData.fiberHomEquiv D X _ _ ((Φ.app X).map α)).val =
          (EData.fiberHomEquiv C X a b α).val ≫ F1 := by
      intro X a b α
      let v : X.X ⟶ C.mor.M := (EData.fiberHomEquiv C X a b α).val
      let vHom : ComonoidHom X X1 := cartHom X X1 v
      have hst := cart_extMor_src_tgt (EData.fiberHomEquiv C X a b α)
      have hre_a : ((EData.obj C).reindex vHom).obj uSrc = a := by
        apply (EData.fiberObjEquiv C X).injective
        rw [EData.fiber_reindex_obj, huSrc]
        exact comonoidHom_ext hst.1
      have hre_b : ((EData.obj C).reindex vHom).obj uTgt = b := by
        apply (EData.fiberObjEquiv C X).injective
        rw [EData.fiber_reindex_obj, huTgt]
        exact comonoidHom_ext hst.2
      have hre_α : ((EData.obj C).reindex vHom).map uMor =
          eqToHom hre_a ≫ α ≫ eqToHom hre_b.symm := by
        apply (EData.fiberHomEquiv C X _ _).injective
        apply extMor_ext
        rw [EData.fiber_reindex_map, huMor, eqToHom_fiberHomEquiv_val]
        dsimp only [vHom, X1, cartHom, cartComon]
        rw [Category.comp_id]
      have hnat := Functor.congr_hom (Φ.naturality vHom) uMor
      dsimp only [Functor.comp_map] at hnat
      have hval := congrArg (fun m => (EData.fiberHomEquiv D X _ _ m).val) hnat
      rw [EData.fiber_reindex_map, eqToHom_fiberHomEquiv_val, hre_α,
        (Φ.app X).map_comp, (Φ.app X).map_comp,
        eqToHom_map, eqToHom_map, eqToHom_fiberHomEquiv_val] at hval
      exact hval.symm
    let F : InternalFunctor C D :=
      { obj := F0
        mor := F1
        mor_coactL := by
          have hL : F1 ≫ D.mor.coactL =
              X1.comul ≫ ((EData.fiberObjEquiv D X1 ((Φ.app X1).obj uSrc)).hom ⊗ₘ F1) :=
            (EData.fiberHomEquiv D X1 _ _ ((Φ.app X1).map uMor)).coactL
          rw [hΦobj, huSrc] at hL
          dsimp only [X1, fSrc, cartComon, cartHom, ComonoidHom.comp] at hL
          rw [hL]
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst, Category.id_comp]
            simp only [Category.assoc, tensorHom_fst]
          · rw [Category.assoc, tensorHom_snd, ← Category.assoc, lift_snd, Category.id_comp,
              Category.assoc C.mor.coactL, tensorHom_snd, ← Category.assoc]
            have hc := C.mor.counitL
            rw [leftUnitor_hom, whiskerRight_snd] at hc
            rw [hc, Category.id_comp]
        mor_coactR := by
          have hR : F1 ≫ D.mor.coactR =
              X1.comul ≫ (F1 ⊗ₘ (EData.fiberObjEquiv D X1 ((Φ.app X1).obj uTgt)).hom) :=
            (EData.fiberHomEquiv D X1 _ _ ((Φ.app X1).map uMor)).coactR
          rw [hΦobj, huTgt] at hR
          dsimp only [X1, fTgt, cartComon, cartHom, ComonoidHom.comp] at hR
          rw [hR]
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst, Category.id_comp,
              Category.assoc C.mor.coactR, tensorHom_fst, ← Category.assoc]
            have hc := C.mor.counitR
            rw [rightUnitor_hom, whiskerLeft_fst] at hc
            rw [hc, Category.id_comp]
          · rw [Category.assoc, tensorHom_snd, ← Category.assoc, lift_snd, Category.id_comp]
            simp only [Category.assoc, tensorHom_snd]
        mor_id := by
          have hid := hΦmap C.obj (𝟙 a0)
          rw [EData.fiber_id, ha0, (Φ.app C.obj).map_id, EData.fiber_id] at hid
          dsimp only [ComonoidHom.id] at hid
          rw [Category.id_comp] at hid
          exact hid.symm
        mor_comp := fun {W} hC hD hCD => by
          let XW : Comonoid E := cartComon W
          let v1 : W ⟶ C.mor.M := hC ≫ cotensorι C.obj C.mor C.mor ≫ fst C.mor.M C.mor.M
          let v2 : W ⟶ C.mor.M := hC ≫ cotensorι C.obj C.mor C.mor ≫ snd C.mor.M C.mor.M
          have hmid : v1 ≫ C.mor.coactR ≫ snd C.mor.M C.obj.X =
              v2 ≫ C.mor.coactL ≫ fst C.obj.X C.mor.M := by
            have heq : cotensorι C.obj C.mor C.mor ≫ (C.mor.coactR ▷ C.mor.M) ≫
                (α_ C.mor.M C.obj.X C.mor.M).hom =
                cotensorι C.obj C.mor C.mor ≫ (C.mor.M ◁ C.mor.coactL) :=
              equalizer.condition _ _
            calc v1 ≫ C.mor.coactR ≫ snd C.mor.M C.obj.X
                = hC ≫ (cotensorι C.obj C.mor C.mor ≫ (C.mor.coactR ▷ C.mor.M) ≫
                    fst (C.mor.M ⊗ C.obj.X) C.mor.M) ≫ snd C.mor.M C.obj.X := by
                    simp only [v1, Category.assoc, whiskerRight_fst]
              _ = hC ≫ (cotensorι C.obj C.mor C.mor ≫ (C.mor.coactR ▷ C.mor.M) ≫
                    (α_ C.mor.M C.obj.X C.mor.M).hom) ≫ snd C.mor.M (C.obj.X ⊗ C.mor.M) ≫
                    fst C.obj.X C.mor.M := by
                    simp only [Category.assoc, associator_hom_snd_fst]
              _ = hC ≫ (cotensorι C.obj C.mor C.mor ≫ (C.mor.M ◁ C.mor.coactL)) ≫
                    snd C.mor.M (C.obj.X ⊗ C.mor.M) ≫ fst C.obj.X C.mor.M := by
                    rw [heq]
              _ = v2 ≫ C.mor.coactL ≫ fst C.obj.X C.mor.M := by
                    rw [Category.assoc, Category.assoc, ← Category.assoc (C.mor.M ◁ C.mor.coactL),
                      whiskerLeft_snd]
                    simp only [v2, Category.assoc]
          let f1 := cartHom XW C.obj (v1 ≫ C.mor.coactL ≫ fst C.obj.X C.mor.M)
          let f2 := cartHom XW C.obj (v1 ≫ C.mor.coactR ≫ snd C.mor.M C.obj.X)
          let f3 := cartHom XW C.obj (v2 ≫ C.mor.coactR ≫ snd C.mor.M C.obj.X)
          let b1 := (EData.fiberObjEquiv C XW).symm f1
          let b2 := (EData.fiberObjEquiv C XW).symm f2
          let b3 := (EData.fiberObjEquiv C XW).symm f3
          have hb1 : EData.fiberObjEquiv C XW b1 = f1 := Equiv.apply_symm_apply _ _
          have hb2 : EData.fiberObjEquiv C XW b2 = f2 := Equiv.apply_symm_apply _ _
          have hb3 : EData.fiberObjEquiv C XW b3 = f3 := Equiv.apply_symm_apply _ _
          let mkMor : ∀ (v : W ⟶ C.mor.M) (f g : ComonoidHom XW C.obj),
              v ≫ C.mor.coactL ≫ fst C.obj.X C.mor.M = f.hom →
              v ≫ C.mor.coactR ≫ snd C.mor.M C.obj.X = g.hom → ExtMor C XW f g :=
            fun v f g hf hg =>
              { val := v
                coactL := by
                  dsimp only [XW, cartComon]
                  apply CartesianMonoidalCategory.hom_ext
                  · rw [Category.assoc v, hf, Category.assoc (lift _ _), tensorHom_fst,
                      ← Category.assoc (lift _ _), lift_fst, Category.id_comp]
                  · rw [Category.assoc (lift _ _), tensorHom_snd, ← Category.assoc (lift _ _),
                      lift_snd, Category.id_comp, Category.assoc v]
                    have hc := C.mor.counitL
                    rw [leftUnitor_hom, whiskerRight_snd] at hc
                    rw [hc, Category.comp_id]
                coactR := by
                  dsimp only [XW, cartComon]
                  apply CartesianMonoidalCategory.hom_ext
                  · rw [Category.assoc (lift _ _), tensorHom_fst, ← Category.assoc (lift _ _),
                      lift_fst, Category.id_comp, Category.assoc v]
                    have hc := C.mor.counitR
                    rw [rightUnitor_hom, whiskerLeft_fst] at hc
                    rw [hc, Category.comp_id]
                  · rw [Category.assoc v, hg, Category.assoc (lift _ _), tensorHom_snd,
                      ← Category.assoc (lift _ _), lift_snd, Category.id_comp] }
          let α : b1 ⟶ b2 := (EData.fiberHomEquiv C XW b1 b2).symm
            (mkMor v1 _ _ (by rw [hb1]; rfl) (by rw [hb2]; rfl))
          let β : b2 ⟶ b3 := (EData.fiberHomEquiv C XW b2 b3).symm
            (mkMor v2 _ _ (by rw [hb2]; exact hmid.symm) (by rw [hb3]; rfl))
          have hα : (EData.fiberHomEquiv C XW b1 b2 α).val = v1 := by
            dsimp only [α]
            exact congrArg ExtMor.val (Equiv.apply_symm_apply (EData.fiberHomEquiv C XW b1 b2) _)
          have hβ : (EData.fiberHomEquiv C XW b2 b3 β).val = v2 := by
            dsimp only [β]
            exact congrArg ExtMor.val (Equiv.apply_symm_apply (EData.fiberHomEquiv C XW b2 b3) _)
          obtain ⟨hC', hhC'_ι, hhC'_m⟩ := EData.fiber_comp C XW α β
          have hhC_eq : hC' = hC := by
            apply equalizer.hom_ext
            change hC' ≫ cotensorι C.obj C.mor C.mor = hC ≫ cotensorι C.obj C.mor C.mor
            rw [hhC'_ι, hα, hβ]
            dsimp only [XW, cartComon]
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc (lift _ _), tensorHom_fst, ← Category.assoc (lift _ _),
                lift_fst, Category.id_comp]
              simp only [v1, Category.assoc]
            · rw [Category.assoc (lift _ _), tensorHom_snd, ← Category.assoc (lift _ _),
                lift_snd, Category.id_comp]
              simp only [v2, Category.assoc]
          obtain ⟨hD', hhD'_ι, hhD'_m⟩ :=
            EData.fiber_comp D XW ((Φ.app XW).map α) ((Φ.app XW).map β)
          have hhD_eq : hD' = hD := by
            apply equalizer.hom_ext
            change hD' ≫ cotensorι D.obj D.mor D.mor = hD ≫ cotensorι D.obj D.mor D.mor
            rw [hhD'_ι, hΦmap, hΦmap, hα, hβ, hCD]
            dsimp only [XW, cartComon]
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc (lift _ _), tensorHom_fst, ← Category.assoc (lift _ _),
                lift_fst, Category.id_comp]
              simp only [v1, Category.assoc, tensorHom_fst]
            · rw [Category.assoc (lift _ _), tensorHom_snd, ← Category.assoc (lift _ _),
                lift_snd, Category.id_comp]
              simp only [v2, Category.assoc, tensorHom_snd]
          have hcomp := hΦmap XW (α ≫ β)
          rw [(Φ.app XW).map_comp, hhD'_m, hhC'_m, hhC_eq, hhD_eq] at hcomp
          rw [← Category.assoc]
          exact hcomp.symm }
    refine ⟨F, indexedFunctor_ext (fun X => ?_)⟩
    refine CategoryTheory.Functor.ext (fun a => ?_) (fun a b α => ?_)
    · apply (EData.fiberObjEquiv D X).injective
      rw [EData.funMap_obj, hΦobj]
    · apply (EData.fiberHomEquiv D X _ _).injective
      apply extMor_ext
      rw [EData.funMap_map, eqToHom_fiberHomEquiv_val, hΦmap]

private lemma cartesian_natMap_bijective {E : Type u} [Category.{v} E]
    [CartesianMonoidalCategory E] [HasEqualizers E]
    (EData : ExternalisationData E) {C D : InternalCategory E}
    (F G : InternalFunctor C D) :
    Function.Bijective (EData.natMap (F := F) (G := G)) := by
  refine ⟨EData.natMap_injective, fun Θ => ?_⟩
  let a0 : (EData.obj C).Fiber C.obj := (EData.fiberObjEquiv C C.obj).symm (ComonoidHom.id C.obj)
  have ha0 : EData.fiberObjEquiv C C.obj a0 = ComonoidHom.id C.obj := Equiv.apply_symm_apply _ _
  let η0 := EData.fiberHomEquiv D C.obj _ _ ((Θ.app C.obj).app a0)
  have hΘapp : ∀ (X : Comonoid E) (a : (EData.obj C).Fiber X),
      (EData.fiberHomEquiv D X _ _ ((Θ.app X).app a)).val =
        (EData.fiberObjEquiv C X a).hom ≫ η0.val := by
    intro X a
    let f : ComonoidHom X C.obj := EData.fiberObjEquiv C X a
    have hre : ((EData.obj C).reindex f).obj a0 = a := by
      apply (EData.fiberObjEquiv C X).injective
      rw [EData.fiber_reindex_obj, ha0]
      exact comonoidHom_ext (Category.comp_id f.hom)
    have hcompat := Θ.reindex_compat f a0
    have hval := congrArg (fun m => (EData.fiberHomEquiv D X _ _ m).val) hcompat
    rw [EData.fiber_reindex_map, eqToHom_fiberHomEquiv_val] at hval
    have hre_app :
        (EData.fiberHomEquiv D X _ _ ((Θ.app X).app (((EData.obj C).reindex f).obj a0))).val =
        (EData.fiberHomEquiv D X _ _ ((Θ.app X).app a)).val := by
      rw [hre]
    exact hre_app.symm.trans hval.symm
  let η : InternalNatTrans F G :=
    { app := η0.val
      app_coactL := by
        let g0 : C.obj.X ⟶ D.mor.M := η0.val
        have hL : g0 ≫ D.mor.coactL =
            C.obj.comul ≫
              ((EData.fiberObjEquiv D C.obj (((EData.funMap F).app C.obj).obj a0)).hom ⊗ₘ g0) :=
          η0.coactL
        rw [EData.funMap_obj, ha0] at hL
        simpa [ComonoidHom.comp, ComonoidHom.id] using hL
      app_coactR := by
        let g0 : C.obj.X ⟶ D.mor.M := η0.val
        have hR : g0 ≫ D.mor.coactR =
            C.obj.comul ≫
              (g0 ⊗ₘ (EData.fiberObjEquiv D C.obj (((EData.funMap G).app C.obj).obj a0)).hom) :=
          η0.coactR
        rw [EData.funMap_obj, ha0] at hR
        simpa [ComonoidHom.comp, ComonoidHom.id] using hR
      naturality := fun {W} hR hL a hReq hLeq => by
        let XW : Comonoid E := cartComon W
        let f1 := cartHom XW C.obj (a ≫ C.mor.coactL ≫ fst C.obj.X C.mor.M)
        let f2 := cartHom XW C.obj (a ≫ C.mor.coactR ≫ snd C.mor.M C.obj.X)
        let b1 := (EData.fiberObjEquiv C XW).symm f1
        let b2 := (EData.fiberObjEquiv C XW).symm f2
        have hb1 : EData.fiberObjEquiv C XW b1 = f1 := Equiv.apply_symm_apply _ _
        have hb2 : EData.fiberObjEquiv C XW b2 = f2 := Equiv.apply_symm_apply _ _
        let α : b1 ⟶ b2 := (EData.fiberHomEquiv C XW b1 b2).symm
          { val := a
            coactL := by
              rw [hb1]
              dsimp only [XW, f1, cartComon, cartHom]
              apply CartesianMonoidalCategory.hom_ext
              · rw [Category.assoc (lift _ _), tensorHom_fst, ← Category.assoc (lift _ _),
                  lift_fst, Category.id_comp, Category.assoc a]
              · rw [Category.assoc (lift _ _), tensorHom_snd, ← Category.assoc (lift _ _),
                  lift_snd, Category.id_comp, Category.assoc a]
                have hc := C.mor.counitL
                rw [leftUnitor_hom, whiskerRight_snd] at hc
                rw [hc, Category.comp_id]
            coactR := by
              rw [hb2]
              dsimp only [XW, f2, cartComon, cartHom]
              apply CartesianMonoidalCategory.hom_ext
              · rw [Category.assoc (lift _ _), tensorHom_fst, ← Category.assoc (lift _ _),
                  lift_fst, Category.id_comp, Category.assoc a]
                have hc := C.mor.counitR
                rw [rightUnitor_hom, whiskerLeft_fst] at hc
                rw [hc, Category.comp_id]
              · rw [Category.assoc (lift _ _), tensorHom_snd, ← Category.assoc (lift _ _),
                  lift_snd, Category.id_comp, Category.assoc a] }
        have hα : (EData.fiberHomEquiv C XW b1 b2 α).val = a :=
          congrArg ExtMor.val (Equiv.apply_symm_apply (EData.fiberHomEquiv C XW b1 b2) _)
        obtain ⟨hR', hhR'_ι, hhR'_m⟩ :=
          EData.fiber_comp D XW (((EData.funMap F).app XW).map α) ((Θ.app XW).app b2)
        obtain ⟨hL', hhL'_ι, hhL'_m⟩ :=
          EData.fiber_comp D XW ((Θ.app XW).app b1) (((EData.funMap G).app XW).map α)
        have hhR_eq : hR' = hR := by
          apply equalizer.hom_ext
          change hR' ≫ cotensorι D.obj D.mor D.mor = hR ≫ cotensorι D.obj D.mor D.mor
          rw [hhR'_ι, EData.funMap_map, hΘapp, hα, hb2, hReq]
          dsimp only [XW, f2, cartComon, cartHom]
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc (lift _ _), tensorHom_fst, ← Category.assoc (lift _ _),
              lift_fst, Category.id_comp, Category.assoc a, Category.assoc C.mor.coactR,
              tensorHom_fst, ← Category.assoc C.mor.coactR]
            have hc := C.mor.counitR
            rw [rightUnitor_hom, whiskerLeft_fst] at hc
            rw [hc, Category.id_comp]
          · rw [Category.assoc (lift _ _), tensorHom_snd, ← Category.assoc (lift _ _),
              lift_snd, Category.id_comp]
            simp only [Category.assoc, tensorHom_snd]
        have hhL_eq : hL' = hL := by
          apply equalizer.hom_ext
          change hL' ≫ cotensorι D.obj D.mor D.mor = hL ≫ cotensorι D.obj D.mor D.mor
          rw [hhL'_ι, EData.funMap_map, hΘapp, hα, hb1, hLeq]
          dsimp only [XW, f1, cartComon, cartHom]
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc (lift _ _), tensorHom_fst, ← Category.assoc (lift _ _),
              lift_fst, Category.id_comp]
            simp only [Category.assoc, tensorHom_fst]
          · rw [Category.assoc (lift _ _), tensorHom_snd, ← Category.assoc (lift _ _),
              lift_snd, Category.id_comp, Category.assoc a, Category.assoc C.mor.coactL,
              tensorHom_snd, ← Category.assoc C.mor.coactL]
            have hc := C.mor.counitL
            rw [leftUnitor_hom, whiskerRight_snd] at hc
            rw [hc, Category.id_comp]
        have hnat := (Θ.app XW).naturality α
        have hval := congrArg (fun m => (EData.fiberHomEquiv D XW _ _ m).val) hnat
        rw [hhR'_m, hhL'_m, hhR_eq, hhL_eq] at hval
        exact hval }
  refine ⟨η, indexedNatTrans_ext (fun X => NatTrans.ext (funext (fun a => ?_)))⟩
  apply (EData.fiberHomEquiv D X _ _).injective
  apply extMor_ext
  rw [EData.natMap_app, hΘapp]

/-! ### Section 3: `ModuleCat ℚ` is a regular monoidal category -/

private lemma moduleCat_cone_split {K : WalkingParallelPair ⥤ ModuleCat.{0} ℚ}
    {c : Cone K} (hc : IsLimit c) :
    ∃ (p : K.obj .zero ⟶ c.pt) (s : K.obj .one ⟶ K.obj .zero),
      c.π.app .zero ≫ p = 𝟙 c.pt ∧
      ∀ x : K.obj .zero,
        ConcreteCategory.hom (p ≫ c.π.app .zero) x +
          ConcreteCategory.hom s
            (ConcreteCategory.hom (K.map WalkingParallelPairHom.left) x -
              ConcreteCategory.hom (K.map WalkingParallelPairHom.right) x) = x := by
  let X := K.obj .zero
  let Y := K.obj .one
  let f : X ⟶ Y := K.map WalkingParallelPairHom.left
  let g : X ⟶ Y := K.map WalkingParallelPairHom.right
  let ι : c.pt ⟶ X := c.π.app .zero
  have hw : ι ≫ f = ι ≫ g := by
    have h1 : ι ≫ f = c.π.app .one := by simpa [ι, f] using c.w WalkingParallelPairHom.left
    have h2 : ι ≫ g = c.π.app .one := by simpa [ι, g] using c.w WalkingParallelPairHom.right
    exact h1.trans h2.symm
  let h : X →ₗ[ℚ] Y := (ConcreteCategory.hom f) - (ConcreteCategory.hom g)
  let P : Submodule ℚ X := LinearMap.ker h
  let kIncl : ModuleCat.of ℚ P ⟶ X := ModuleCat.ofHom P.subtype
  have hk_eq : kIncl ≫ f = kIncl ≫ g := by
    ext ⟨x, hx⟩
    have h0 : h x = 0 := hx
    exact sub_eq_zero.mp h0
  let sP : Cone K :=
    { pt := ModuleCat.of ℚ P
      π :=
        { app := fun j => match j with
            | .zero => kIncl
            | .one => kIncl ≫ f
          naturality := fun {j1 j2} m => by
            cases m <;> simp [f, g, hk_eq] } }
  let eInv : ModuleCat.of ℚ P ⟶ c.pt := hc.lift sP
  have heInv : eInv ≫ ι = kIncl := hc.fac sP .zero
  obtain ⟨Q, hPQ⟩ := Submodule.exists_isCompl P
  let pSub : X →ₗ[ℚ] P := P.projectionOnto Q hPQ
  let qSub : X →ₗ[ℚ] Q := Q.projectionOnto P hPQ.symm
  have hdecomp : ∀ x : X, (pSub x : X) + (qSub x : X) = x := by
    intro x
    have hmem : x ∈ P ⊔ Q := by rw [hPQ.codisjoint.eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, v, hv, rfl⟩
    have hpu : pSub u = ⟨u, hu⟩ := Submodule.projectionOnto_apply_left hPQ ⟨u, hu⟩
    have hpv : pSub v = 0 := Submodule.projectionOnto_apply_right hPQ ⟨v, hv⟩
    have hqu : qSub u = 0 := Submodule.projectionOnto_apply_right hPQ.symm ⟨u, hu⟩
    have hqv : qSub v = ⟨v, hv⟩ := Submodule.projectionOnto_apply_left hPQ.symm ⟨v, hv⟩
    simp [map_add, hpu, hpv, hqu, hqv]
  have hhQ_ker : LinearMap.ker (h.comp Q.subtype) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨q, hqQ⟩ hqK
    have hqP : q ∈ P := hqK
    have hbot : q ∈ P ⊓ Q := ⟨hqP, hqQ⟩
    rw [hPQ.disjoint.eq_bot] at hbot
    exact Subtype.ext hbot
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (h.comp Q.subtype) hhQ_ker
  let p : X ⟶ c.pt := ModuleCat.ofHom pSub ≫ eInv
  let s : Y ⟶ X := ModuleCat.ofHom (Q.subtype.comp r)
  refine ⟨p, s, ?_, ?_⟩
  · refine hc.hom_ext (fun j => ?_)
    have h0 : (ι ≫ p) ≫ ι = 𝟙 c.pt ≫ ι := by
      rw [Category.id_comp, Category.assoc, Category.assoc, heInv]
      ext z
      have hzP : ConcreteCategory.hom ι z ∈ P := by
        show h (ConcreteCategory.hom ι z) = 0
        have := congrArg (fun m : c.pt ⟶ Y => ConcreteCategory.hom m z) hw
        exact sub_eq_zero.mpr this
      change (pSub (ConcreteCategory.hom ι z) : X) = ConcreteCategory.hom ι z
      have := Submodule.projectionOnto_apply_left hPQ ⟨ConcreteCategory.hom ι z, hzP⟩
      exact congrArg Subtype.val this
    cases j with
    | zero => exact h0
    | one =>
      have hc1 : ι ≫ f = c.π.app .one := by simpa [ι, f] using c.w WalkingParallelPairHom.left
      rw [← hc1, ← Category.assoc, h0, Category.assoc]
  · intro x
    have hpi : ConcreteCategory.hom (p ≫ ι) x = (pSub x : X) := by
      rw [show p ≫ ι = ModuleCat.ofHom pSub ≫ kIncl by rw [Category.assoc, heInv]]
      rfl
    have hx := hdecomp x
    have hqx : h x = (h.comp Q.subtype) (qSub x) := by
      calc h x = h ((pSub x : X) + (qSub x : X)) := by rw [hx]
        _ = h (pSub x : X) + h (qSub x : X) := map_add h _ _
        _ = (h.comp Q.subtype) (qSub x) := by
            have hp0 : h (pSub x : X) = 0 := (pSub x).2
            rw [hp0, zero_add]; rfl
    have hsx : ConcreteCategory.hom s (h x) = (qSub x : X) := by
      change (Q.subtype (r (h x))) = (qSub x : X)
      rw [hqx]
      have hrl := LinearMap.congr_fun hr (qSub x)
      exact congrArg Subtype.val hrl
    rw [hpi, show ConcreteCategory.hom f x - ConcreteCategory.hom g x = h x from rfl, hsx, hx]

private lemma moduleCat_preserves_eq_left (A : ModuleCat.{0} ℚ) :
    PreservesLimitsOfShape WalkingParallelPair (tensorLeft A) where
  preservesLimit {K} :=
    { preserves := fun {c} hc =>
        let split := moduleCat_cone_split hc
        Nonempty.intro
        { lift := fun s => s.π.app .zero ≫ (A ◁ split.choose)
          fac := fun s j => by
            set p := split.choose
            obtain ⟨sMap, hpι, hsum⟩ := split.choose_spec
            have h0 : (s.π.app .zero ≫ (A ◁ p)) ≫ (A ◁ c.π.app .zero) = s.π.app .zero := by
              ext w
              have hfg : ConcreteCategory.hom (A ◁ K.map WalkingParallelPairHom.left)
                    (ConcreteCategory.hom (s.π.app .zero) w) =
                  ConcreteCategory.hom (A ◁ K.map WalkingParallelPairHom.right)
                    (ConcreteCategory.hom (s.π.app .zero) w) := by
                have h1 := congrArg (fun m : s.pt ⟶ A ⊗ K.obj .one => ConcreteCategory.hom m w)
                  (s.w WalkingParallelPairHom.left)
                have h2 := congrArg (fun m : s.pt ⟶ A ⊗ K.obj .one => ConcreteCategory.hom m w)
                  (s.w WalkingParallelPairHom.right)
                exact h1.trans h2.symm
              have htensor : ∀ t : ↑(A ⊗ K.obj .zero),
                  ConcreteCategory.hom (A ◁ (p ≫ c.π.app .zero)) t +
                    ConcreteCategory.hom (A ◁ sMap)
                      (ConcreteCategory.hom (A ◁ K.map WalkingParallelPairHom.left) t -
                        ConcreteCategory.hom (A ◁ K.map WalkingParallelPairHom.right) t) = t := by
                intro t
                refine TensorProduct.induction_on t (by simp) (fun a x => ?_)
                  (fun t1 t2 ht1 ht2 => by
                    simp only [map_add, map_sub] at ht1 ht2 ⊢
                    rw [add_sub_add_comm, add_add_add_comm, ht1, ht2])
                rw [ModuleCat.MonoidalCategory.whiskerLeft_apply,
                  ModuleCat.MonoidalCategory.whiskerLeft_apply,
                  ModuleCat.MonoidalCategory.whiskerLeft_apply,
                  ← TensorProduct.tmul_sub a,
                  ModuleCat.MonoidalCategory.whiskerLeft_apply,
                  ← TensorProduct.tmul_add a, hsum x]
              have ht := htensor (ConcreteCategory.hom (s.π.app .zero) w)
              rw [hfg, sub_self, map_zero, add_zero] at ht
              simpa [whiskerLeft_comp] using ht
            dsimp
            cases j with
            | zero => exact h0
            | one =>
              have hc1 : c.π.app .zero ≫ K.map WalkingParallelPairHom.left = c.π.app .one := by
                simpa using c.w WalkingParallelPairHom.left
              have hs1 : s.π.app .zero ≫ (A ◁ K.map WalkingParallelPairHom.left) =
                  s.π.app .one := by
                simpa using s.w WalkingParallelPairHom.left
              rw [← hc1, whiskerLeft_comp, ← Category.assoc, h0, hs1]
          uniq := fun s m hm => by
            set p := split.choose
            obtain ⟨_, hpι, _⟩ := split.choose_spec
            have h0 := hm .zero
            dsimp at h0 ⊢
            have hm' : m ≫ (A ◁ (c.π.app .zero ≫ p)) = m := by
              rw [hpι, whiskerLeft_id]
              exact Category.comp_id m
            calc m = m ≫ (A ◁ (c.π.app .zero ≫ p)) := hm'.symm
              _ = (m ≫ (A ◁ c.π.app .zero)) ≫ (A ◁ p) := by
                  rw [whiskerLeft_comp, Category.assoc]
              _ = s.π.app .zero ≫ (A ◁ p) := by rw [h0] } }

private lemma moduleCat_preserves_eq_right (A : ModuleCat.{0} ℚ) :
    PreservesLimitsOfShape WalkingParallelPair (tensorRight A) where
  preservesLimit {K} :=
    { preserves := fun {c} hc =>
        let split := moduleCat_cone_split hc
        Nonempty.intro
        { lift := fun s => s.π.app .zero ≫ (split.choose ▷ A)
          fac := fun s j => by
            set p := split.choose
            obtain ⟨sMap, hpι, hsum⟩ := split.choose_spec
            have h0 : (s.π.app .zero ≫ (p ▷ A)) ≫ (c.π.app .zero ▷ A) = s.π.app .zero := by
              ext w
              have hfg : ConcreteCategory.hom (K.map WalkingParallelPairHom.left ▷ A)
                    (ConcreteCategory.hom (s.π.app .zero) w) =
                  ConcreteCategory.hom (K.map WalkingParallelPairHom.right ▷ A)
                    (ConcreteCategory.hom (s.π.app .zero) w) := by
                have h1 := congrArg (fun m : s.pt ⟶ K.obj .one ⊗ A => ConcreteCategory.hom m w)
                  (s.w WalkingParallelPairHom.left)
                have h2 := congrArg (fun m : s.pt ⟶ K.obj .one ⊗ A => ConcreteCategory.hom m w)
                  (s.w WalkingParallelPairHom.right)
                exact h1.trans h2.symm
              have htensor : ∀ t : ↑(K.obj .zero ⊗ A),
                  ConcreteCategory.hom ((p ≫ c.π.app .zero) ▷ A) t +
                    ConcreteCategory.hom (sMap ▷ A)
                      (ConcreteCategory.hom (K.map WalkingParallelPairHom.left ▷ A) t -
                        ConcreteCategory.hom (K.map WalkingParallelPairHom.right ▷ A) t) = t := by
                intro t
                refine TensorProduct.induction_on t (by simp) (fun x a => ?_)
                  (fun t1 t2 ht1 ht2 => by
                    simp only [map_add, map_sub] at ht1 ht2 ⊢
                    rw [add_sub_add_comm, add_add_add_comm, ht1, ht2])
                rw [ModuleCat.MonoidalCategory.whiskerRight_apply,
                  ModuleCat.MonoidalCategory.whiskerRight_apply,
                  ModuleCat.MonoidalCategory.whiskerRight_apply,
                  ← TensorProduct.sub_tmul _ _ a,
                  ModuleCat.MonoidalCategory.whiskerRight_apply,
                  ← TensorProduct.add_tmul _ _ a, hsum x]
              have ht := htensor (ConcreteCategory.hom (s.π.app .zero) w)
              rw [hfg, sub_self, map_zero, add_zero] at ht
              simpa [comp_whiskerRight] using ht
            dsimp
            cases j with
            | zero => exact h0
            | one =>
              have hc1 : c.π.app .zero ≫ K.map WalkingParallelPairHom.left = c.π.app .one := by
                simpa using c.w WalkingParallelPairHom.left
              have hs1 : s.π.app .zero ≫ (K.map WalkingParallelPairHom.left ▷ A) =
                  s.π.app .one := by
                simpa using s.w WalkingParallelPairHom.left
              rw [← hc1, comp_whiskerRight, ← Category.assoc, h0, hs1]
          uniq := fun s m hm => by
            set p := split.choose
            obtain ⟨_, hpι, _⟩ := split.choose_spec
            have h0 := hm .zero
            dsimp at h0 ⊢
            have hm' : m ≫ ((c.π.app .zero ≫ p) ▷ A) = m := by
              calc m ≫ ((c.π.app .zero ≫ p) ▷ A)
                  = m ≫ (𝟙 c.pt ▷ A) := by rw [hpι]
                _ = m ≫ 𝟙 (c.pt ⊗ A) := by rw [id_whiskerRight]
                _ = m := Category.comp_id m
            calc m = m ≫ ((c.π.app .zero ≫ p) ▷ A) := hm'.symm
              _ = (m ≫ (c.π.app .zero ▷ A)) ≫ (p ▷ A) := by
                  rw [comp_whiskerRight, Category.assoc]
              _ = s.π.app .zero ≫ (p ▷ A) := by rw [h0] } }

private lemma moduleCat_regular : RegularMonoidalCategory (ModuleCat.{0} ℚ) where
  preservesLeft := moduleCat_preserves_eq_left
  preservesRight := moduleCat_preserves_eq_right

/-! ### Section 4: No-go theorem over `(ModuleCat ℚ)ᵒᵖ` -/

private lemma nogo_over_vect_op :
    ¬ ∃ comp : ∀ X : ModuleCat.{0} ℚ,
          (X ⟶ ModuleCat.of ℚ ℚ) → (X ⟶ ModuleCat.of ℚ ℚ) → (X ⟶ ModuleCat.of ℚ ℚ),
        (∀ {X Y : ModuleCat.{0} ℚ} (u : Y ⟶ X) (f g : X ⟶ ModuleCat.of ℚ ℚ),
          u ≫ comp X f g = comp Y (u ≫ f) (u ≫ g)) ∧
        (∀ (f g : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ),
          ConcreteCategory.hom (comp (ModuleCat.of ℚ ℚ) f g) (1 : ℚ) =
            ConcreteCategory.hom f (1 : ℚ) * ConcreteCategory.hom g (1 : ℚ)) := by
  rintro ⟨comp, hnat, hmul⟩
  let X2 : ModuleCat.{0} ℚ := ModuleCat.of ℚ (ℚ × ℚ)
  let f : X2 ⟶ ModuleCat.of ℚ ℚ := ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ)
  let g : X2 ⟶ ModuleCat.of ℚ ℚ := ModuleCat.ofHom (LinearMap.snd ℚ ℚ ℚ)
  let u1 : ModuleCat.of ℚ ℚ ⟶ X2 :=
    ModuleCat.ofHom
      { toFun := fun q => (q, q)
        map_add' := by intros; ext <;> simp
        map_smul' := by intros; ext <;> simp }
  let u2 : ModuleCat.of ℚ ℚ ⟶ X2 :=
    ModuleCat.ofHom
      { toFun := fun q => (2 * q, 2 * q)
        map_add' := by intros; ext <;> simp [mul_add]
        map_smul' := by intros; ext <;> simp [mul_left_comm] }
  have h1 : ConcreteCategory.hom (comp X2 f g) (1, 1) = 1 := by
    have := congrArg
      (fun m : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => ConcreteCategory.hom m (1 : ℚ))
      (hnat u1 f g)
    have hL : ConcreteCategory.hom (u1 ≫ comp X2 f g) (1 : ℚ) =
        ConcreteCategory.hom (comp X2 f g) (1, 1) := rfl
    rw [hL, hmul] at this
    have hR :
        ConcreteCategory.hom (u1 ≫ f) (1 : ℚ) * ConcreteCategory.hom (u1 ≫ g) (1 : ℚ) = 1 := by
      change (1 : ℚ) * (1 : ℚ) = 1; norm_num
    exact this.trans hR
  have h2 : ConcreteCategory.hom (comp X2 f g) (2, 2) = 4 := by
    have := congrArg
      (fun m : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => ConcreteCategory.hom m (1 : ℚ))
      (hnat u2 f g)
    have hL : ConcreteCategory.hom (u2 ≫ comp X2 f g) (1 : ℚ) =
        ConcreteCategory.hom (comp X2 f g) (2, 2) := by
      change ConcreteCategory.hom (comp X2 f g) (2 * 1, 2 * 1) = _
      norm_num
    rw [hL, hmul] at this
    have hR :
        ConcreteCategory.hom (u2 ≫ f) (1 : ℚ) * ConcreteCategory.hom (u2 ≫ g) (1 : ℚ) = 4 := by
      change (2 * (1 : ℚ)) * (2 * (1 : ℚ)) = 4; norm_num
    exact this.trans hR
  have hlin : ConcreteCategory.hom (comp X2 f g) (2, 2) = 2 := by
    have hsmul : ((2 : ℚ) • ((1 : ℚ), (1 : ℚ))) = ((2 : ℚ), (2 : ℚ)) := by
      ext <;> norm_num
    rw [← hsmul, map_smul, h1]
    norm_num
  have h42 : (4 : ℚ) = 2 := h2.symm.trans hlin
  norm_num at h42

/-! ### Section 5: Algebra internal categories, convolution, and non-fullness in `ModuleCat ℚ` -/

private lemma moduleCat_hom_ext' {M N : ModuleCat.{0} ℚ} {f g : M ⟶ N}
    (h : ∀ x : M, ConcreteCategory.hom f x = ConcreteCategory.hom g x) : f = g := by
  ext x; exact h x

private lemma unitors_inv_eq_Q :
    (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv = (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).inv := by
  apply moduleCat_hom_ext'; intro x
  simp only [ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.rightUnitor_inv_apply]
  have hx : (x : ℚ) • (1 : ℚ) = x := (smul_eq_mul _ _).trans (mul_one x)
  calc (1 : ℚ) ⊗ₜ[ℚ] x = (1 : ℚ) ⊗ₜ[ℚ] ((x : ℚ) • (1 : ℚ)) := by rw [hx]
    _ = ((x : ℚ) • (1 : ℚ)) ⊗ₜ[ℚ] (1 : ℚ) := (TensorProduct.smul_tmul (R := ℚ) x 1 1).symm
    _ = x ⊗ₜ[ℚ] (1 : ℚ) := by rw [hx]

private noncomputable def unitComonoidQ : Comonoid (ModuleCat.{0} ℚ) where
  X := 𝟙_ (ModuleCat.{0} ℚ)
  comul := (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
  counit := 𝟙 (𝟙_ (ModuleCat.{0} ℚ))
  coassoc := by
    apply moduleCat_hom_ext'; intro x; rfl
  counit_left := by simp
  counit_right := by
    rw [whiskerLeft_id, Category.id_comp, unitors_inv_eq_Q, Iso.inv_hom_id]

private noncomputable def algBicomodule (A : Type 0) [Ring A] [Algebra ℚ A] :
    Bicomodule unitComonoidQ where
  M := ModuleCat.of ℚ A
  coactL := (λ_ (ModuleCat.of ℚ A)).inv
  coactR := (ρ_ (ModuleCat.of ℚ A)).inv
  coassocL := by apply moduleCat_hom_ext'; intro a; rfl
  counitL := by simp [unitComonoidQ]
  coassocR := by apply moduleCat_hom_ext'; intro a; rfl
  counitR := by simp [unitComonoidQ]
  bicom := by apply moduleCat_hom_ext'; intro a; rfl

private noncomputable def algUnit (A : Type 0) [Ring A] [Algebra ℚ A] :
    unitComonoidQ.X ⟶ (algBicomodule A).M :=
  ModuleCat.ofHom (Algebra.linearMap ℚ A)

private noncomputable def algMul (A : Type 0) [Ring A] [Algebra ℚ A] :
    (algBicomodule A).M ⊗ (algBicomodule A).M ⟶ (algBicomodule A).M :=
  ModuleCat.ofHom (LinearMap.mul' ℚ A)

private noncomputable def algInternalCat (A : Type 0) [Ring A] [Algebra ℚ A] :
    InternalCategory (ModuleCat.{0} ℚ) where
  obj := unitComonoidQ
  mor := algBicomodule A
  idMor := algUnit A
  idMor_coactL := by
    dsimp only [unitComonoidQ, algBicomodule, algUnit]
    rw [← leftUnitor_inv_naturality]
  idMor_coactR := by
    dsimp only [unitComonoidQ, algBicomodule, algUnit]
    rw [unitors_inv_eq_Q, ← rightUnitor_inv_naturality]
  compMor := cotensorι unitComonoidQ (algBicomodule A) (algBicomodule A) ≫ algMul A
  compMor_coactL := fun {W} h k hk => by
    have hmulL : algMul A ≫ (algBicomodule A).coactL =
        ((algBicomodule A).coactL ▷ (algBicomodule A).M) ≫
          (α_ unitComonoidQ.X (algBicomodule A).M (algBicomodule A).M).hom ≫
          (unitComonoidQ.X ◁ algMul A) := by
      apply moduleCat_hom_ext'; intro t
      refine TensorProduct.induction_on t (by simp) (fun a b => rfl)
        (fun t1 t2 ht1 ht2 => by simp only [map_add, ht1, ht2])
    change h ≫ (cotensorι unitComonoidQ (algBicomodule A) (algBicomodule A) ≫ algMul A) ≫
        (algBicomodule A).coactL =
      k ≫ (unitComonoidQ.X ◁
        (cotensorι unitComonoidQ (algBicomodule A) (algBicomodule A) ≫ algMul A))
    rw [whiskerLeft_comp, ← Category.assoc k, hk]
    simp only [Category.assoc]
    rw [← hmulL]
  compMor_coactR := fun {W} h k hk => by
    have hmulR : algMul A ≫ (algBicomodule A).coactR =
        ((algBicomodule A).M ◁ (algBicomodule A).coactR) ≫
          (α_ (algBicomodule A).M (algBicomodule A).M unitComonoidQ.X).inv ≫
          (algMul A ▷ unitComonoidQ.X) := by
      apply moduleCat_hom_ext'; intro t
      refine TensorProduct.induction_on t (by simp) (fun a b => rfl)
        (fun t1 t2 ht1 ht2 => by simp only [map_add, ht1, ht2])
    have hk' : k ≫ (cotensorι unitComonoidQ (algBicomodule A) (algBicomodule A) ▷
          unitComonoidQ.X) =
        h ≫ cotensorι unitComonoidQ (algBicomodule A) (algBicomodule A) ≫
          ((algBicomodule A).M ◁ (algBicomodule A).coactR) ≫
          (α_ (algBicomodule A).M (algBicomodule A).M unitComonoidQ.X).inv := by
      have := congrArg
        (· ≫ (α_ (algBicomodule A).M (algBicomodule A).M unitComonoidQ.X).inv) hk
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using this
    change h ≫ (cotensorι unitComonoidQ (algBicomodule A) (algBicomodule A) ≫ algMul A) ≫
        (algBicomodule A).coactR =
      k ≫ ((cotensorι unitComonoidQ (algBicomodule A) (algBicomodule A) ≫ algMul A) ▷
        unitComonoidQ.X)
    rw [comp_whiskerRight, ← Category.assoc k, hk']
    simp only [Category.assoc]
    rw [← hmulR]
  comp_id_left := fun {W} h a ha => by
    change h ≫ cotensorι unitComonoidQ (algBicomodule A) (algBicomodule A) ≫ algMul A = a
    rw [← Category.assoc, ha, Category.assoc, Category.assoc]
    have h1 : (algBicomodule A).coactL ≫ (algUnit A ▷ (algBicomodule A).M) ≫ algMul A =
        𝟙 (algBicomodule A).M := by
      apply moduleCat_hom_ext'; intro (x : A)
      change (LinearMap.mul' ℚ A) ((Algebra.linearMap ℚ A (1 : ℚ)) ⊗ₜ[ℚ] x) = x
      simp [LinearMap.mul'_apply]
    rw [h1, Category.comp_id]
  comp_id_right := fun {W} h a ha => by
    change h ≫ cotensorι unitComonoidQ (algBicomodule A) (algBicomodule A) ≫ algMul A = a
    rw [← Category.assoc, ha, Category.assoc, Category.assoc]
    have h1 : (algBicomodule A).coactR ≫ ((algBicomodule A).M ◁ algUnit A) ≫ algMul A =
        𝟙 (algBicomodule A).M := by
      apply moduleCat_hom_ext'; intro (x : A)
      change (LinearMap.mul' ℚ A) (x ⊗ₜ[ℚ] (Algebra.linearMap ℚ A (1 : ℚ))) = x
      simp [LinearMap.mul'_apply]
    rw [h1, Category.comp_id]
  comp_assoc := fun {W} uL uR pL pR hu hpL hpR => by
    have hmul_assoc : (algMul A ▷ (algBicomodule A).M) ≫ algMul A =
        (α_ (algBicomodule A).M (algBicomodule A).M (algBicomodule A).M).hom ≫
          ((algBicomodule A).M ◁ algMul A) ≫ algMul A := by
      apply moduleCat_hom_ext'; intro t
      refine TensorProduct.induction_on t (by simp) (fun ab c => ?_)
        (fun t1 t2 ht1 ht2 => by simp only [map_add, ht1, ht2])
      refine TensorProduct.induction_on ab
        (by simp only [TensorProduct.zero_tmul, map_zero]) (fun a b => ?_)
        (fun x y hx hy => by simp only [TensorProduct.add_tmul, map_add, hx, hy])
      let a' : A := a
      let b' : A := b
      let c' : A := c
      change (a' * b') * c' = a' * (b' * c')
      exact mul_assoc a' b' c'
    change pL ≫ cotensorι unitComonoidQ (algBicomodule A) (algBicomodule A) ≫ algMul A =
      pR ≫ cotensorι unitComonoidQ (algBicomodule A) (algBicomodule A) ≫ algMul A
    calc pL ≫ cotensorι unitComonoidQ (algBicomodule A) (algBicomodule A) ≫ algMul A
        = (pL ≫ cotensorι unitComonoidQ (algBicomodule A) (algBicomodule A)) ≫ algMul A := by
            rw [Category.assoc]
      _ = uL ≫ (cotensorι unitComonoidQ (algBicomodule A) (algBicomodule A) ▷ (algBicomodule A).M) ≫
            (algMul A ▷ (algBicomodule A).M) ≫ algMul A := by
            rw [hpL, comp_whiskerRight]; simp only [Category.assoc]
      _ = (uL ≫ (cotensorι unitComonoidQ (algBicomodule A) (algBicomodule A) ▷
              (algBicomodule A).M) ≫
            (α_ (algBicomodule A).M (algBicomodule A).M (algBicomodule A).M).hom) ≫
            ((algBicomodule A).M ◁ algMul A) ≫ algMul A := by
            rw [hmul_assoc]; simp only [Category.assoc]
      _ = (uR ≫ ((algBicomodule A).M ◁ cotensorι unitComonoidQ (algBicomodule A)
            (algBicomodule A))) ≫ ((algBicomodule A).M ◁ algMul A) ≫ algMul A := by
            rw [hu]
      _ = (pR ≫ cotensorι unitComonoidQ (algBicomodule A) (algBicomodule A)) ≫ algMul A := by
            rw [hpR, whiskerLeft_comp]; simp only [Category.assoc]
      _ = pR ≫ cotensorι unitComonoidQ (algBicomodule A) (algBicomodule A) ≫ algMul A := by
            rw [Category.assoc]

private lemma unitComonoidQ_hom_unique (X : Comonoid (ModuleCat.{0} ℚ)) :
    ∃! f : ComonoidHom X unitComonoidQ, True := by
  let f0 : ComonoidHom X unitComonoidQ :=
    { hom := X.counit
      hom_comul := by
        dsimp only [unitComonoidQ]
        have h1 : X.comul ≫ (X.counit ⊗ₘ X.counit) =
            X.comul ≫ (X.counit ▷ X.X) ≫ (𝟙_ (ModuleCat.{0} ℚ) ◁ X.counit) := by
          rw [tensorHom_def]
        rw [h1, ← Category.assoc]
        have h2 := X.counit_left
        have h3 : (X.comul ≫ (X.counit ▷ X.X)) = (λ_ X.X).inv := by
          have := congrArg (· ≫ (λ_ X.X).inv) h2
          simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp] using this
        rw [h3, ← leftUnitor_inv_naturality]
      hom_counit := Category.comp_id X.counit }
  refine ⟨f0, trivial, fun f _ => ?_⟩
  apply comonoidHom_ext
  have := f.hom_counit
  simpa [unitComonoidQ, f0] using this

private lemma alg_externalisation_convolution (A : Type 0) [Ring A] [Algebra ℚ A] :
    ∃ (C : InternalCategory (ModuleCat.{0} ℚ)) (hM : C.mor.M = ModuleCat.of ℚ A),
      C.obj.X = 𝟙_ (ModuleCat.{0} ℚ) ∧
      ∀ (EData : ExternalisationData (ModuleCat.{0} ℚ)) (X : Comonoid (ModuleCat.{0} ℚ)),
        (∃! a : (EData.obj C).Fiber X, True) ∧
        (∀ (a : (EData.obj C).Fiber X) (α β : a ⟶ a) (x : X.X),
          ConcreteCategory.hom ((EData.fiberHomEquiv C X a a (α ≫ β)).val ≫ eqToHom hM) x =
            ConcreteCategory.hom
              (X.comul ≫
                (((EData.fiberHomEquiv C X a a α).val ≫ eqToHom hM) ⊗ₘ
                  ((EData.fiberHomEquiv C X a a β).val ≫ eqToHom hM)) ≫
                ModuleCat.ofHom (LinearMap.mul' ℚ A)) x) := by
  refine ⟨algInternalCat A, rfl, rfl, fun EData X => ⟨?_, ?_⟩⟩
  · obtain ⟨f0, _, hf0⟩ := unitComonoidQ_hom_unique X
    refine ⟨(EData.fiberObjEquiv (algInternalCat A) X).symm f0, trivial, fun a _ => ?_⟩
    apply (EData.fiberObjEquiv (algInternalCat A) X).injective
    have hsym : EData.fiberObjEquiv (algInternalCat A) X
        ((EData.fiberObjEquiv (algInternalCat A) X).symm f0) = f0 :=
      Equiv.apply_symm_apply _ _
    rw [hsym]
    exact hf0 _ trivial
  · intro a α β x
    obtain ⟨h, hh_ι, hh_m⟩ := EData.fiber_comp (algInternalCat A) X α β
    have hm : (EData.fiberHomEquiv (algInternalCat A) X a a (α ≫ β)).val ≫
          eqToHom (rfl : (algInternalCat A).mor.M = ModuleCat.of ℚ A) =
        X.comul ≫
          (((EData.fiberHomEquiv (algInternalCat A) X a a α).val ≫
              eqToHom (rfl : (algInternalCat A).mor.M = ModuleCat.of ℚ A)) ⊗ₘ
            ((EData.fiberHomEquiv (algInternalCat A) X a a β).val ≫
              eqToHom (rfl : (algInternalCat A).mor.M = ModuleCat.of ℚ A))) ≫
          ModuleCat.ofHom (LinearMap.mul' ℚ A) := by
      rw [eqToHom_refl, Category.comp_id, Category.comp_id, Category.comp_id, hh_m]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ algMul A) hh_ι).trans (Category.assoc _ _ _))
    exact congrArg (fun m : X.X ⟶ ModuleCat.of ℚ A => ConcreteCategory.hom m x) hm

private lemma moduleCat_not_full_on_one_cells :
    ∃ C : InternalCategory (ModuleCat.{0} ℚ),
      C.obj.X = 𝟙_ (ModuleCat.{0} ℚ) ∧
      C.mor.M = ModuleCat.of ℚ ℚ ∧
      ∀ EData : ExternalisationData (ModuleCat.{0} ℚ),
        ¬ Function.Surjective (EData.funMap (C := C) (D := C)) := by
  let C := algInternalCat ℚ
  refine ⟨C, rfl, rfl, fun EData hsurj => ?_⟩
  have huniq : ∀ (X : Comonoid (ModuleCat.{0} ℚ)) (a b : (EData.obj C).Fiber X), a = b := by
    intro X a b
    obtain ⟨f0, _, hf0⟩ := unitComonoidQ_hom_unique X
    apply (EData.fiberObjEquiv C X).injective
    exact (hf0 _ trivial).trans (hf0 _ trivial).symm
  -- Constant identity indexed functor `Φ` on `EData.obj C`
  let Φ : IndexedFunctor (EData.obj C) (EData.obj C) :=
    { app := fun X =>
        { obj := fun a => a
          map := fun {a b} _ => eqToHom (huniq X a b)
          map_id := fun a => by simp
          map_comp := fun {a b c} _ _ => by simp }
      naturality := fun {X Y} u => by
        refine CategoryTheory.Functor.ext (fun a => rfl) (fun a b α => ?_)
        have ha : a = b := huniq X a b
        subst ha
        simp }
  obtain ⟨F, hF⟩ := hsurj Φ
  let X0 : Comonoid (ModuleCat.{0} ℚ) := unitComonoidQ
  let a0 : (EData.obj C).Fiber X0 := (EData.fiberObjEquiv C X0).symm (ComonoidHom.id X0)
  have ha0 : EData.fiberObjEquiv C X0 a0 = ComonoidHom.id X0 := Equiv.apply_symm_apply _ _
  let zMor : a0 ⟶ a0 := (EData.fiberHomEquiv C X0 a0 a0).symm
    { val := (0 : X0.X ⟶ C.mor.M)
      coactL := by
        rw [tensorHom_def]
        apply moduleCat_hom_ext'; intro x
        simp
      coactR := by
        rw [tensorHom_def]
        apply moduleCat_hom_ext'; intro x
        simp }
  have hz : (EData.fiberHomEquiv C X0 a0 a0 zMor).val = 0 :=
    congrArg ExtMor.val (Equiv.apply_symm_apply (EData.fiberHomEquiv C X0 a0 a0) _)
  have h1 := EData.funMap_map F X0 zMor
  rw [hz, Limits.zero_comp] at h1
  have h2 : (EData.fiberHomEquiv C X0 _ _ (((EData.funMap F).app X0).map zMor)).val =
      (EData.fiberHomEquiv C X0 a0 a0 (𝟙 a0)).val := by
    rw [hF]
    change (EData.fiberHomEquiv C X0 a0 a0 (eqToHom (huniq X0 a0 a0))).val = _
    rw [eqToHom_refl]
  have h3 : (0 : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ModuleCat.of ℚ ℚ) =
      (ComonoidHom.id X0).hom ≫ C.idMor := by
    have h3' : (0 : X0.X ⟶ C.mor.M) = (ComonoidHom.id X0).hom ≫ C.idMor := by
      rw [← h1, h2, EData.fiber_id, ha0]; rfl
    exact h3'
  have h4 := congrArg
    (fun m : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ModuleCat.of ℚ ℚ => ConcreteCategory.hom m (1 : ℚ)) h3
  have hL : ConcreteCategory.hom (0 : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ModuleCat.of ℚ ℚ) (1 : ℚ) =
      (0 : ℚ) := rfl
  have hR : ConcreteCategory.hom
      ((ComonoidHom.id X0).hom ≫ C.idMor : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ModuleCat.of ℚ ℚ) (1 : ℚ) =
      (1 : ℚ) := by
    change (Algebra.linearMap ℚ ℚ) (1 : ℚ) = 1
    simp
  have h01 : (0 : ℚ) = (1 : ℚ) := hL.symm.trans (h4.trans hR)
  norm_num at h01

private lemma main_proof :
    (∀ (V : Type u) [Category.{v} V] [MonoidalCategory V] [HasEqualizers V]
        [RegularMonoidalCategory V],
      Nonempty (ExternalisationData V)) ∧
    (∀ (E : Type u) [Category.{v} E] [CartesianMonoidalCategory E] [HasEqualizers E],
      RegularMonoidalCategory E ∧
      (∀ X : E, ∃! c : Comonoid E, c.X = X) ∧
      (∀ (X Y : Comonoid E) (u : X.X ⟶ Y.X), ∃! h : ComonoidHom X Y, h.hom = u) ∧
      (∀ (EData : ExternalisationData E) (C D : InternalCategory E),
        Function.Bijective (EData.funMap (C := C) (D := D)) ∧
        ∀ (F G : InternalFunctor C D),
          Function.Bijective (EData.natMap (F := F) (G := G)))) ∧
    RegularMonoidalCategory (ModuleCat.{0} ℚ) ∧
    (¬ ∃ comp : ∀ X : ModuleCat.{0} ℚ,
          (X ⟶ ModuleCat.of ℚ ℚ) → (X ⟶ ModuleCat.of ℚ ℚ) → (X ⟶ ModuleCat.of ℚ ℚ),
        (∀ {X Y : ModuleCat.{0} ℚ} (u : Y ⟶ X) (f g : X ⟶ ModuleCat.of ℚ ℚ),
          u ≫ comp X f g = comp Y (u ≫ f) (u ≫ g)) ∧
        (∀ (f g : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ),
          ConcreteCategory.hom (comp (ModuleCat.of ℚ ℚ) f g) (1 : ℚ) =
            ConcreteCategory.hom f (1 : ℚ) * ConcreteCategory.hom g (1 : ℚ))) ∧
    (∀ (A : Type 0) [Ring A] [Algebra ℚ A],
      ∃ (C : InternalCategory (ModuleCat.{0} ℚ)) (hM : C.mor.M = ModuleCat.of ℚ A),
        C.obj.X = 𝟙_ (ModuleCat.{0} ℚ) ∧
        ∀ (EData : ExternalisationData (ModuleCat.{0} ℚ)) (X : Comonoid (ModuleCat.{0} ℚ)),
          (∃! a : (EData.obj C).Fiber X, True) ∧
          (∀ (a : (EData.obj C).Fiber X) (α β : a ⟶ a) (x : X.X),
            ConcreteCategory.hom ((EData.fiberHomEquiv C X a a (α ≫ β)).val ≫ eqToHom hM) x =
              ConcreteCategory.hom
                (X.comul ≫
                  (((EData.fiberHomEquiv C X a a α).val ≫ eqToHom hM) ⊗ₘ
                    ((EData.fiberHomEquiv C X a a β).val ≫ eqToHom hM)) ≫
                  ModuleCat.ofHom (LinearMap.mul' ℚ A)) x)) ∧
    (∃ C : InternalCategory (ModuleCat.{0} ℚ),
      C.obj.X = 𝟙_ (ModuleCat.{0} ℚ) ∧
      C.mor.M = ModuleCat.of ℚ ℚ ∧
      ∀ EData : ExternalisationData (ModuleCat.{0} ℚ),
        ¬ Function.Surjective (EData.funMap (C := C) (D := C))) :=
  ⟨fun V _ _ _ _ => ⟨canonicalExternalisation V⟩,
   fun E _ _ _ =>
     ⟨cartesian_regular E, cartesian_comonoid_unique, cartesian_comonoidHom_unique,
      fun EData C D => ⟨cartesian_funMap_bijective EData C D,
        fun F G => cartesian_natMap_bijective EData F G⟩⟩,
   moduleCat_regular,
   nogo_over_vect_op,
   alg_externalisation_convolution,
   moduleCat_not_full_on_one_cells⟩

end Mo393347Proof

theorem OMA.solution : type_of% @OMA.S_mo_393347.main :=
  Mo393347Proof.main_proof
