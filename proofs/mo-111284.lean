import OMAStatements.S_mo_111284

open CategoryTheory Bicategory OMA.S_mo_111284
variable {B C : Type*} [Bicategory B] [Bicategory C]
private def normCell (F : LaxFunctor B C) {a b : B} : (x : Expr B a b) → (img F x ⟶ F.map (val x))
| .atom f => 𝟙 _
| .one a => F.mapId a
| .mul x y => normCell F x ▷ img F y ≫ F.map (val x) ◁ normCell F y ≫ F.mapComp _ _
private theorem natural (F : LaxFunctor B C) {a b : B} {x y : Expr B a b} {p q} (h : Move F x y p q) : normCell F x ≫ F.map₂ p = q ≫ normCell F y := by
  induction h <;> try simp only [normCell, val, img, Category.assoc]
  case refl => simp
  case trans ih ih' => simp [reassoc_of% ih, ih']
  case symm _ j _ ih =>
    rw [← cancel_epi j.hom, Iso.hom_inv_id_assoc, ← reassoc_of% ih, ← F.map₂_comp]
    simp
  case wl ih =>
    simp only [F.mapComp_naturality_right]
    rw [← whiskerLeft_comp_assoc, ih, whiskerLeft_comp_assoc, whisker_exchange_assoc]
  case wr ih =>
    simp only [F.mapComp_naturality_left]
    rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, ih, comp_whiskerRight_assoc]
    simp only [whisker_exchange_assoc]
  case left => simp only [F.map₂_leftUnitor, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  case right => simp only [F.map₂_rightUnitor, rightUnitor_inv_naturality_assoc]
  case assoc x y z =>
    simp only [comp_whiskerRight_assoc, whiskerLeft_comp_assoc]
    rw [← whisker_exchange_assoc (F.mapComp (val x) (val y)) (normCell F z), F.map₂_associator]
    simp only [associator_naturality_right_assoc, associator_naturality_middle_assoc, associator_naturality_left_assoc]
private theorem pasting_normal (F : LaxFunctor B C) {a b : B} {x : Expr B a b} {p} (h : Pasting F x p) : p = normCell F x := by
  induction h with
  | atom => rfl
  | one => rfl
  | join h k ih ik => rw [ih, ik]; rfl
  | transport i m h ih => rw [ih, ← reassoc_of% (natural F m), ← F.map₂_comp]; simp

theorem OMA.solution : type_of% @OMA.S_mo_111284.main := by
  intro B C _ _ F a b x p q h k
  exact (pasting_normal F h).trans (pasting_normal F k).symm
