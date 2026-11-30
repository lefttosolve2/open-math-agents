import OMAStatements.S_mo_344767

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

namespace UnitorProof

open AddCommGrpCat

noncomputable abbrev unit : LimitCone (Functor.empty.{0} AddCommGrpCat.{0}) :=
  ⟨_, (isZero_of_subsingleton (AddCommGrpCat.of PUnit.{1})).isTerminal⟩

def negHom (G : AddCommGrpCat.{0}) : G →+ G where
  toFun x := -x
  map_zero' := neg_zero
  map_add' := neg_add

abbrev negFst (G H : AddCommGrpCat.{0}) : of (G × H) ⟶ G :=
  ofHom ((negHom G).comp (AddMonoidHom.fst G H))

abbrev negSnd (G H : AddCommGrpCat.{0}) : of (G × H) ⟶ H :=
  ofHom ((negHom H).comp (AddMonoidHom.snd G H))

def twistCone (G H : AddCommGrpCat.{0}) : LimitCone (pair G H) where
  cone := BinaryFan.mk (negFst G H) (negSnd G H)
  isLimit := BinaryFan.IsLimit.mk _
    (fun l r => ofHom (((negHom G).comp l.hom).prod ((negHom H).comp r.hom)))
    (by intro W l r; ext x; change - -l.hom x = l.hom x; simp)
    (by intro W l r; ext x; change - -r.hom x = r.hom x; simp)
    (by
      intro W l r f hl hr
      ext x
      have h₁ := DFunLike.congr_fun (congrArg Hom.hom hl) x
      have h₂ := DFunLike.congr_fun (congrArg Hom.hom hr) x
      change -(f.hom x).1 = l.hom x at h₁
      change -(f.hom x).2 = r.hom x at h₂
      change f.hom x = (-(l.hom x), -(r.hom x))
      exact Prod.ext (by rw [← h₁, neg_neg]) (by rw [← h₂, neg_neg]))

noncomputable abbrev standard : CartesianMonoidalCategory AddCommGrpCat.{0} :=
  .ofChosenFiniteProducts unit binaryProductLimitCone

noncomputable abbrev twisted : CartesianMonoidalCategory AddCommGrpCat.{0} :=
  .ofChosenFiniteProducts unit twistCone

open OMA.S_mo_344767

lemma same : SameTensor standard.toMonoidalCategory twisted.toMonoidalCategory := by
  refine ⟨?_, rfl⟩
  refine CategoryTheory.Functor.ext
    (F := @tensor AddCommGrpCat _ standard.toMonoidalCategory)
    (G := @tensor AddCommGrpCat _ twisted.toMonoidalCategory) (fun _ => rfl) ?_
  intro X Y f
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  change (f.1.hom x.1, f.2.hom x.2) = (-f.1.hom (-x.1), -f.2.hom (-x.2))
  simp

abbrev Z : AddCommGrpCat.{0} := of ℤ

lemma left_diff : ¬ HEq (standard.toMonoidalCategory.leftUnitor Z).hom
    (twisted.toMonoidalCategory.leftUnitor Z).hom := by
  intro h
  have e := DFunLike.congr_fun (congrArg Hom.hom (eq_of_heq h)) (PUnit.unit, (1 : ℤ))
  change (1 : ℤ) = -1 at e
  norm_num at e

lemma right_diff : ¬ HEq (standard.toMonoidalCategory.rightUnitor Z).hom
    (twisted.toMonoidalCategory.rightUnitor Z).hom := by
  intro h
  have e := DFunLike.congr_fun (congrArg Hom.hom (eq_of_heq h)) ((1 : ℤ), PUnit.unit)
  change (1 : ℤ) = -1 at e
  norm_num at e

lemma assoc_diff : ¬ HEq (standard.toMonoidalCategory.associator Z Z Z).hom
    (twisted.toMonoidalCategory.associator Z Z Z).hom := by
  intro h
  have e := DFunLike.congr_fun (congrArg Hom.hom (eq_of_heq h)) (((1 : ℤ), 0), 0)
  have e₁ := congrArg Prod.fst e
  change (1 : ℤ) = -1 at e₁
  norm_num at e₁

lemma projection_diff : ¬ HEq (standard.fst Z Z) (twisted.fst Z Z) := by
  intro h
  have e := DFunLike.congr_fun (congrArg Hom.hom (eq_of_heq h)) ((1 : ℤ), 0)
  change (1 : ℤ) = -1 at e
  norm_num at e

universe u v

lemma remainsCartesian {C : Type u} [cat : Category.{v} C]
    (m : CartesianMonoidalCategory C) (n : MonoidalCategory C)
    (h : SameTensor m.toMonoidalCategory n) :
    ∃ k : CartesianMonoidalCategory C, k.toMonoidalCategory = n := by
  let old := m.toMonoidalCategory
  let e (X Y : C) : old.tensorObj X Y ≅ n.tensorObj X Y :=
    eqToIso (CategoryTheory.Functor.congr_obj h.1 (X, Y))
  let eu : old.tensorUnit ≅ n.tensorUnit := eqToIso h.2
  let t : IsTerminal n.tensorUnit := m.isTerminalTensorUnit.ofIso eu
  have ht (X : C) : t.from X = m.isTerminalTensorUnit.from X ≫ eu.hom := t.hom_ext _ _
  let f (X Y : C) : n.tensorObj X Y ⟶ X :=
    n.whiskerLeft X (t.from Y) ≫ (n.rightUnitor X).hom
  let g (X Y : C) : n.tensorObj X Y ⟶ Y :=
    n.whiskerRight (t.from X) Y ≫ (n.leftUnitor Y).hom
  let j₁ (X : C) : X ≅ X :=
    (old.rightUnitor X).symm ≪≫ e X (old.tensorUnit) ≪≫ @whiskerLeftIso C cat n X _ _ eu ≪≫ n.rightUnitor X
  let j₂ (Y : C) : Y ≅ Y :=
    (old.leftUnitor Y).symm ≪≫ e (old.tensorUnit) Y ≪≫ @whiskerRightIso C cat n _ _ eu Y ≪≫ n.leftUnitor Y
  let s : SemiCartesianMonoidalCategory C :=
    { toMonoidalCategory := n
      isTerminalTensorUnit := t
      fst := f
      snd := g
      fst_def := fun _ _ => rfl
      snd_def := fun _ _ => rfl }
  refine ⟨{ toSemiCartesianMonoidalCategory := s, tensorProductIsBinaryProduct := ?_ }, rfl⟩
  intro X Y
  change IsLimit (BinaryFan.mk (f X Y) (g X Y))
  have hf : (e X Y).hom ≫ f X Y = m.fst X Y ≫ (j₁ X).hom := by
    let mY := m.isTerminalTensorUnit.from Y
    have he := CategoryTheory.Functor.congr_hom h.1
      (X := (X, Y)) (Y := (X, m.toMonoidalCategory.tensorUnit)) (𝟙 X, mY)
    change old.tensorHom (𝟙 X) mY =
      (e X Y).hom ≫ n.tensorHom (𝟙 X) mY ≫ (e X (old.tensorUnit)).inv at he
    rw [@id_tensorHom C cat old, @id_tensorHom C cat n] at he
    dsimp [f, j₁]
    rw [ht, @whiskerLeft_comp C cat n, m.fst_def, he]
    simp [Category.assoc, mY]
  have hg : (e X Y).hom ≫ g X Y = m.snd X Y ≫ (j₂ Y).hom := by
    let mX := m.isTerminalTensorUnit.from X
    have he := CategoryTheory.Functor.congr_hom h.1
      (X := (X, Y)) (Y := (m.toMonoidalCategory.tensorUnit, Y)) (mX, 𝟙 Y)
    change old.tensorHom mX (𝟙 Y) =
      (e X Y).hom ≫ n.tensorHom mX (𝟙 Y) ≫ (e (old.tensorUnit) Y).inv at he
    rw [@tensorHom_id C cat old, @tensorHom_id C cat n] at he
    dsimp [g, j₂]
    rw [ht, @comp_whiskerRight C cat n, m.snd_def, he]
    simp [Category.assoc, mX]
  refine BinaryFan.IsLimit.mk _
    (fun l r => lift (l ≫ (j₁ X).inv) (r ≫ (j₂ Y).inv) ≫ (e X Y).hom) ?_ ?_ ?_
  · intro W l r
    change (_ ≫ (e X Y).hom) ≫ f X Y = l
    rw [Category.assoc, hf, ← Category.assoc, lift_fst, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  · intro W l r
    change (_ ≫ (e X Y).hom) ≫ g X Y = r
    rw [Category.assoc, hg, ← Category.assoc, lift_snd, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  · intro W l r a ha hb
    change a ≫ f X Y = l at ha
    change a ≫ g X Y = r at hb
    apply (cancel_mono (e X Y).inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · apply (cancel_mono (j₁ X).hom).mp
      rw [Category.assoc, Category.assoc, ← hf]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ha, lift_fst_assoc,
        Iso.inv_hom_id, Category.comp_id]
    · apply (cancel_mono (j₂ Y).hom).mp
      rw [Category.assoc, Category.assoc, ← hg]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, hb, lift_snd_assoc,
        Iso.inv_hom_id, Category.comp_id]

end UnitorProof


open OMA.S_mo_344767 UnitorProof

theorem OMA.solution : type_of% @OMA.S_mo_344767.main := by
  refine ⟨?_, fun _ _ m n h => remainsCartesian m n h⟩
  exact ⟨AddCommGrpCat, inferInstance, standard, twisted, same,
    ⟨Z, left_diff⟩, ⟨Z, right_diff⟩, ⟨Z, Z, Z, assoc_diff⟩, ⟨Z, Z, projection_diff⟩⟩
