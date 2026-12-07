import OMAStatements.S_mo_254370

/-!
# Disproof of MathOverflow 254370: Pullback along a lax functor

We exhibit a finite counterexample showing that a cospan `C —F→ E ←G— D` of small strict
2-categories where `F` is a (normal) lax functor and `G` is a strict 2-functor (hence a
pseudofunctor) need not admit a 2-pullback (or even a bipullback).

* Let `E = MaxTwo` be the one-object strict 2-category whose single hom-category is the two-element
  poset `Bool` (`false < true`), with horizontal composition given by join (`||`) and identity
  `false`.
* Let `C = Three` be the locally discrete strict 2-category on the finite linear order `0 < 1 < 2`,
  and let `F = laxLeg : Three ⥤ᴸ MaxTwo` send every identity and the two generating arrows `0 → 1`
  and `1 → 2` to `false = 𝟙 star`, while sending their composite `0 → 2` to `true` (with the
  non-invertible lax compositor `false || false = false < true`).
* Let `D = One` be the terminal locally discrete strict 2-category on `Fin 1`, and let
  `G = pseudoLeg : One ⥤ᵖ MaxTwo` be the strict 2-functor selecting `star`.

Suppose `(P, c)` were a 2-pullback of `(laxLeg, pseudoLeg.toLax)`. Testing on the walking arrow
`Two = LocallyDiscrete (Fin 2)`, the two inclusions `0 → 1` and `1 → 2` into `Three` strictly
equalize `laxLeg` and `pseudoLeg.toLax`, hence lift to 1-morphisms `p₀ ⟶ p₁` and `p₁' ⟶ p₂` in `P`
lying over `0 → 1` and `1 → 2`. Fullness on 2-morphisms for the test apex `One` identifies `p₁` and
`p₁'` (and even with non-identity transformations would yield a connecting 1-morphism `p₁ ⟶ p₁'`),
producing a composite 1-morphism `compEdge : p₀ ⟶ p₂` in `P` whose image in `Three` is `0 → 2`.
The filler icon `c.iso` evaluated at `compEdge` then yields a 2-morphism `true ⟶ false` in `Bool`,
i.e. `true ≤ false`, a contradiction.
-/

namespace Mo254370Proof

open CategoryTheory Bicategory OMA.S_mo_254370

/-- One-object strict 2-category `MaxTwo` whose single hom-category is the two-element poset
`Bool` (`false < true`) with horizontal composition `Bool.or` and identity `false`. -/
private inductive MaxTwo : Type
  | star : MaxTwo

private lemma or_le_or_left (a : Bool) {b c : Bool} (h : b ≤ c) : (a || b) ≤ (a || c) := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma or_le_or_right {a b : Bool} (h : a ≤ b) (c : Bool) : (a || c) ≤ (b || c) := by
  cases a <;> cases b <;> cases c <;> simp_all

private instance maxTwoBicategory : Bicategory.{0, 0, 0} MaxTwo where
  Hom _ _ := Bool
  homCategory _ _ := inferInstance
  id _ := false
  comp a b := a || b
  whiskerLeft a _ _ η := homOfLE (or_le_or_left a (leOfHom η))
  whiskerRight η c := homOfLE (or_le_or_right (leOfHom η) c)
  associator a b c := eqToIso (Bool.or_assoc a b c)
  leftUnitor a := eqToIso (Bool.false_or a)
  rightUnitor a := eqToIso (Bool.or_false a)
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  whiskerLeft_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  id_whiskerLeft _ := Subsingleton.elim _ _
  comp_whiskerLeft _ _ _ _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  whiskerRight_id _ := Subsingleton.elim _ _
  whiskerRight_comp _ _ _ := Subsingleton.elim _ _
  comp_whiskerRight _ _ _ := Subsingleton.elim _ _
  whisker_assoc _ _ _ _ _ := Subsingleton.elim _ _
  whisker_exchange _ _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

private abbrev toBool {x y : MaxTwo} (f : x ⟶ y) : Bool := f

private abbrev ofBool (b : Bool) : MaxTwo.star ⟶ MaxTwo.star := b

private lemma maxTwo_hom2_eq {x y : MaxTwo} {f g : x ⟶ y} (η₁ η₂ : f ⟶ g) : η₁ = η₂ :=
  Subsingleton.elim η₁ η₂

private lemma maxTwo_le {x y : MaxTwo} {f g : x ⟶ y} (η : f ⟶ g) : toBool f ≤ toBool g :=
  leOfHom η

private instance maxTwoStrict : Bicategory.Strict MaxTwo where
  id_comp a := Bool.false_or (toBool a)
  comp_id a := Bool.or_false (toBool a)
  assoc a b c := Bool.or_assoc (toBool a) (toBool b) (toBool c)
  leftUnitor_eqToIso _ := Iso.ext (maxTwo_hom2_eq _ _)
  rightUnitor_eqToIso _ := Iso.ext (maxTwo_hom2_eq _ _)
  associator_eqToIso _ _ _ := Iso.ext (maxTwo_hom2_eq _ _)


private abbrev One : Type := LocallyDiscrete (Fin 1)
private abbrev Two : Type := LocallyDiscrete (Fin 2)
private abbrev Three : Type := LocallyDiscrete (Fin 3)

private lemma locDisc_hom_eq {n : ℕ} {a b : LocallyDiscrete (Fin n)} (f g : a ⟶ b) : f = g :=
  Discrete.ext (Subsingleton.elim f.as g.as)

private lemma locDisc_hom2_eq {n : ℕ} {a b : LocallyDiscrete (Fin n)} {f g : a ⟶ b}
    (η₁ η₂ : f ⟶ g) : η₁ = η₂ :=
  Subsingleton.elim η₁ η₂

private def isLongBool (i j : Three) : Bool :=
  if i.as.val = 0 ∧ j.as.val = 2 then true else false

private lemma isLongBool_diag (i : Three) : isLongBool i i = false := by
  unfold isLongBool
  split
  · next h => omega
  · rfl

private lemma isLongBool_comp {i j k : Three} (f : i ⟶ j) (g : j ⟶ k) :
    (isLongBool i j || isLongBool j k) ≤ isLongBool i k := by
  have hfg : i.as.val ≤ j.as.val := leOfHom f.as
  have hgk : j.as.val ≤ k.as.val := leOfHom g.as
  have hk : k.as.val < 3 := k.as.isLt
  unfold isLongBool
  by_cases h₁ : i.as.val = 0 ∧ j.as.val = 2
  · have h₂ : i.as.val = 0 ∧ k.as.val = 2 := ⟨h₁.1, by omega⟩
    simp [h₁, h₂]
  · rw [if_neg h₁]
    by_cases h₃ : j.as.val = 0 ∧ k.as.val = 2
    · have h₂ : i.as.val = 0 ∧ k.as.val = 2 := ⟨by omega, h₃.2⟩
      rw [if_pos h₃, if_pos h₂]; exact le_rfl
    · rw [if_neg h₃]; exact Bool.false_le _

/-- Normal lax functor `Three ⥤ᴸ MaxTwo` sending the short arrows `0 → 1`, `1 → 2`, and all
identities to `false = 𝟙 star`, while sending their composite `0 → 2` to `true`. -/
private def laxLeg : Three ⥤ᴸ MaxTwo where
  obj _ := MaxTwo.star
  map {i j} _ := ofBool (isLongBool i j)
  map₂ _ := 𝟙 _
  map₂_id _ := rfl
  map₂_comp _ _ := (Category.id_comp _).symm
  mapId i := @homOfLE Bool _ false (isLongBool i i) (by rw [isLongBool_diag])
  mapComp {i j k} f g :=
    @homOfLE Bool _ (isLongBool i j || isLongBool j k) (isLongBool i k) (isLongBool_comp f g)
  mapComp_naturality_left _ _ := maxTwo_hom2_eq _ _
  mapComp_naturality_right _ := fun _ => maxTwo_hom2_eq _ _
  map₂_associator _ _ _ := maxTwo_hom2_eq _ _
  map₂_leftUnitor _ := maxTwo_hom2_eq _ _
  map₂_rightUnitor _ := maxTwo_hom2_eq _ _

/-- Strict 2-functor (in particular, pseudofunctor) `One ⥤ᵖ MaxTwo` mapping to `star`. -/
private def pseudoLeg : One ⥤ᵖ MaxTwo where
  obj _ := MaxTwo.star
  map _ := ofBool false
  map₂ _ := 𝟙 (ofBool false)
  map₂_id _ := rfl
  map₂_comp _ _ := (Category.id_comp _).symm
  mapId _ := Iso.refl (ofBool false)
  mapComp _ _ := eqToIso rfl
  map₂_whisker_left _ := fun _ => maxTwo_hom2_eq _ _
  map₂_whisker_right _ _ := maxTwo_hom2_eq _ _
  map₂_associator _ _ _ := maxTwo_hom2_eq _ _
  map₂_left_unitor _ := maxTwo_hom2_eq _ _
  map₂_right_unitor _ := maxTwo_hom2_eq _ _

/-- Lift any monotone map `Fin m → Fin n` to a strict lax functor between locally discrete
2-categories. -/
private def monoToLax {m n : ℕ} (fn : Fin m → Fin n) (hfn : Monotone fn) :
    LocallyDiscrete (Fin m) ⥤ᴸ LocallyDiscrete (Fin n) where
  obj a := ⟨fn a.as⟩
  map f := ⟨homOfLE (hfn (leOfHom f.as))⟩
  map₂ _ := eqToHom (locDisc_hom_eq _ _)
  map₂_id _ := locDisc_hom2_eq _ _
  map₂_comp _ _ := locDisc_hom2_eq _ _
  mapId _ := eqToHom (locDisc_hom_eq _ _)
  mapComp _ _ := eqToHom (locDisc_hom_eq _ _)
  mapComp_naturality_left _ _ := locDisc_hom2_eq _ _
  mapComp_naturality_right _ _ := fun _ => locDisc_hom2_eq _ _
  map₂_associator _ _ _ := locDisc_hom2_eq _ _
  map₂_leftUnitor _ := locDisc_hom2_eq _ _
  map₂_rightUnitor _ := locDisc_hom2_eq _ _

private def toOne (X : Type) [Bicategory.{0, 0, 0} X] : X ⥤ᴸ One where
  obj _ := ⟨0⟩
  map _ := 𝟙 (⟨0⟩ : One)
  map₂ _ := 𝟙 (𝟙 (⟨0⟩ : One))
  map₂_id _ := rfl
  map₂_comp _ _ := (Category.id_comp _).symm
  mapId _ := 𝟙 (𝟙 (⟨0⟩ : One))
  mapComp _ _ := eqToHom (locDisc_hom_eq _ _)
  mapComp_naturality_left _ _ := locDisc_hom2_eq _ _
  mapComp_naturality_right _ _ := fun _ => locDisc_hom2_eq _ _
  map₂_associator _ _ _ := locDisc_hom2_eq _ _
  map₂_leftUnitor _ := locDisc_hom2_eq _ _
  map₂_rightUnitor _ := locDisc_hom2_eq _ _

private def shortEdgeCone (m : Fin 2 → Fin 3) (hm : Monotone m)
    (hshort : ∀ a b : Fin 2, a ≤ b → ¬ (m a = 0 ∧ m b = 2)) :
    TwoCone laxLeg pseudoLeg.toLax Two where
  fst := monoToLax m hm
  snd := toOne Two
  iso :=
    { obj_eq := fun _ => rfl
      app := fun {a b} f => eqToHom (show ofBool (isLongBool ⟨m a.as⟩ ⟨m b.as⟩) = ofBool false by
        have hab : a.as ≤ b.as := leOfHom f.as
        have hns : ¬ ((m a.as).val = 0 ∧ (m b.as).val = 2) := by
          rintro ⟨h0, h2⟩
          exact hshort a.as b.as hab ⟨Fin.ext h0, Fin.ext h2⟩
        exact congrArg ofBool (if_neg hns))
      naturality := fun _ => maxTwo_hom2_eq _ _
      unit := fun _ => maxTwo_hom2_eq _ _
      comp := fun _ _ => maxTwo_hom2_eq _ _ }
  invertible _ _ f := by
    dsimp
    exact ⟨⟨eqToHom (by
      have hab := leOfHom f.as
      have hns : ¬ ((m _).val = 0 ∧ (m _).val = 2) := fun ⟨h0, h2⟩ =>
        hshort _ _ hab ⟨Fin.ext h0, Fin.ext h2⟩
      exact (congrArg ofBool (if_neg hns)).symm),
      maxTwo_hom2_eq _ _, maxTwo_hom2_eq _ _⟩⟩

/-- Strict lax functor `One ⥤ᴸ P` selecting a single object `p` of a strict 2-category `P`. -/
private def pointLax {P : Type} [Bicategory.{0, 0, 0} P] [Strict P] (p : P) : One ⥤ᴸ P where
  obj _ := p
  map _ := 𝟙 p
  map₂ _ := 𝟙 (𝟙 p)
  map₂_id _ := rfl
  map₂_comp _ _ := (Category.id_comp _).symm
  mapId _ := 𝟙 (𝟙 p)
  mapComp _ _ := (λ_ (𝟙 p)).hom
  mapComp_naturality_left _ _ := by simp
  mapComp_naturality_right _ _ := by simp
  map₂_associator _ _ _ := by simp [Strict.leftUnitor_eqToIso, Strict.associator_eqToIso]
  map₂_leftUnitor _ := by simp
  map₂_rightUnitor _ := by simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]

/-- Any two lax functors into `LocallyDiscrete (Fin n)` with equal object maps admit an icon. -/
private def finIcon {n : ℕ} {X : Type} [Bicategory.{0, 0, 0} X]
    {A B : X ⥤ᴸ LocallyDiscrete (Fin n)} (hobj : ∀ x : X, A.obj x = B.obj x) : Icon A B where
  obj_eq := hobj
  app _ := eqToHom (locDisc_hom_eq _ _)
  naturality _ := locDisc_hom2_eq _ _
  unit _ := locDisc_hom2_eq _ _
  comp _ _ := locDisc_hom2_eq _ _

/-- Any two lax functors into `One` admit an icon. -/
private def oneIcon {X : Type} [Bicategory.{0, 0, 0} X] (A B : X ⥤ᴸ One) : Icon A B :=
  finIcon (fun x => LocallyDiscrete.ext (Subsingleton.elim (A.obj x).as (B.obj x).as))

private lemma transportHom_ofBool_false {x y : MaxTwo} (hx : x = MaxTwo.star)
    (hy : y = MaxTwo.star) :
    toBool (transportHom hx hy (ofBool false)) = false := by
  subst hx; subst hy
  rfl

private theorem not_main : ¬ (type_of% @OMA.S_mo_254370.main) := by
  intro hmain
  obtain ⟨P, instP, instS, c, hEss, hFF⟩ := hmain Three One MaxTwo laxLeg pseudoLeg
  let m₀₁ : Fin 2 → Fin 3 := fun i => ⟨i.val, by omega⟩
  have hm₀₁ : Monotone m₀₁ := fun _ _ h => h
  have hs₀₁ : ∀ a b : Fin 2, a ≤ b → ¬ (m₀₁ a = 0 ∧ m₀₁ b = 2) := by
    rintro a b _ ⟨_, hb⟩
    have hbv : b.val = 2 := congrArg Fin.val hb
    omega
  rcases hEss Two (shortEdgeCone m₀₁ hm₀₁ hs₀₁) with ⟨h₀₁, α₀₁, _, _, _, _⟩
  let m₁₂ : Fin 2 → Fin 3 := fun i => ⟨i.val + 1, by omega⟩
  have hm₁₂ : Monotone m₁₂ := fun _ _ h => Nat.add_le_add_right h 1
  have hs₁₂ : ∀ a b : Fin 2, a ≤ b → ¬ (m₁₂ a = 0 ∧ m₁₂ b = 2) := by
    rintro a b _ ⟨ha, _⟩
    have hav : a.val + 1 = 0 := congrArg Fin.val ha
    omega
  rcases hEss Two (shortEdgeCone m₁₂ hm₁₂ hs₁₂) with ⟨h₁₂, α₁₂, _, _, _, _⟩
  let z₀ : Two := ⟨0⟩
  let z₁ : Two := ⟨1⟩
  let arrow01 : z₀ ⟶ z₁ := ⟨homOfLE (show (0 : Fin 2) ≤ 1 by omega)⟩
  let p₀ : P := h₀₁.obj z₀
  let p₁ : P := h₀₁.obj z₁
  let p₁' : P := h₁₂.obj z₀
  let p₂ : P := h₁₂.obj z₁
  have hp₀ : c.fst.obj p₀ = ⟨0⟩ := α₀₁.obj_eq z₀
  have hp₁ : c.fst.obj p₁ = ⟨1⟩ := α₀₁.obj_eq z₁
  have hp₁' : c.fst.obj p₁' = ⟨1⟩ := α₁₂.obj_eq z₀
  have hp₂ : c.fst.obj p₂ = ⟨2⟩ := α₁₂.obj_eq z₁
  let k₁ : One ⥤ᴸ P := pointLax p₁
  let k₂ : One ⥤ᴸ P := pointLax p₁'
  let αpt : Icon (k₁.comp c.fst) (k₂.comp c.fst) :=
    finIcon (fun _ => hp₁.trans hp₁'.symm)
  let βpt : Icon (k₁.comp c.snd) (k₂.comp c.snd) :=
    oneIcon (k₁.comp c.snd) (k₂.comp c.snd)
  have hcoh : IsInducedConeMorphism c k₁ k₂ αpt βpt :=
    fun _ _ _ => maxTwo_hom2_eq _ _
  rcases (hFF One k₁ k₂ αpt βpt hcoh).1 with ⟨γpt, _, _⟩
  have heq : p₁ = p₁' := γpt.obj_eq ⟨0⟩
  let compEdge : p₀ ⟶ p₂ := h₀₁.map arrow01 ≫ eqToHom heq ≫ h₁₂.map arrow01
  have hF : toBool ((c.fst.comp laxLeg).map compEdge) = true := by
    change isLongBool (c.fst.obj p₀) (c.fst.obj p₂) = true
    rw [hp₀, hp₂]
    rfl
  have hG : toBool (transportHom (c.iso.obj_eq p₀) (c.iso.obj_eq p₂)
      ((c.snd.comp pseudoLeg.toLax).map compEdge)) = false :=
    transportHom_ofBool_false (c.iso.obj_eq p₀) (c.iso.obj_eq p₂)
  have hle : toBool ((c.fst.comp laxLeg).map compEdge) ≤
      toBool (transportHom (c.iso.obj_eq p₀) (c.iso.obj_eq p₂)
        ((c.snd.comp pseudoLeg.toLax).map compEdge)) :=
    maxTwo_le (c.iso.app compEdge)
  rw [hF, hG] at hle
  exact Bool.false_ne_true (hle rfl)

end Mo254370Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254370.main) :=
  Mo254370Proof.not_main
