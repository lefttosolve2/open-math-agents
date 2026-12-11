import OMAStatements.S_mo_155422

namespace OMA.S_mo_155422.Proof

open CategoryTheory OMA.S_mo_155422

/-! ### Part 1: Equivalences of groupoids vs. isomorphisms in `HoGpd` -/

private lemma part1_equiv_iff_isIso :
    ∀ (G H : SmallGroupoid) (F : G.obj ⥤ H.obj),
      F.IsEquivalence ↔ IsIso (hoQuotient.map F) := by
  intro G H F
  constructor
  · intro hF
    let e : G.obj ≌ H.obj := F.asEquivalence
    refine ⟨⟨hoQuotient.map e.inverse, ?_, ?_⟩⟩
    · change Quotient.mk (natIsoSetoid G G) (F ⋙ e.inverse) =
        Quotient.mk (natIsoSetoid G G) (𝟭 G.obj)
      exact Quotient.sound (show Nonempty _ from ⟨e.unitIso.symm⟩)
    · change Quotient.mk (natIsoSetoid H H) (e.inverse ⋙ F) =
        Quotient.mk (natIsoSetoid H H) (𝟭 H.obj)
      exact Quotient.sound (show Nonempty _ from ⟨e.counitIso⟩)
  · intro hIso
    rcases hIso with ⟨⟨g, hfg, hgf⟩⟩
    refine Quotient.inductionOn g (fun Gfun hfg hgf => ?_) hfg hgf
    have h1 : Nonempty (F ⋙ Gfun ≅ 𝟭 G.obj) := Quotient.exact hfg
    have h2 : Nonempty (Gfun ⋙ F ≅ 𝟭 H.obj) := Quotient.exact hgf
    rcases h1 with ⟨e₁⟩
    rcases h2 with ⟨e₂⟩
    let eqv : G.obj ≌ H.obj := CategoryTheory.Equivalence.mk F Gfun e₁.symm e₂
    exact eqv.isEquivalence_functor

/-! ### Part 2: Universal property of localization `Gpd[W⁻¹] ≃ HoGpd` -/

/-- The cylinder groupoid `G × 𝕀` where `𝕀` is the indiscrete groupoid on `Bool`. -/
private structure CylObj (G : SmallGroupoid) where
  obj : G.obj
  side : Bool

private instance cylCategory (G : SmallGroupoid) : Category.{0, 0} (CylObj G) where
  Hom x y := x.obj ⟶ y.obj
  id x := 𝟙 x.obj
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

private instance cylGroupoidInst (G : SmallGroupoid) : Groupoid.{0, 0} (CylObj G) where
  inv f := Groupoid.inv f
  inv_comp f := Groupoid.inv_comp f
  comp_inv f := Groupoid.comp_inv f

private def cylGpd (G : SmallGroupoid) : SmallGroupoid := ⟨CylObj G⟩

private def cylProj (G : SmallGroupoid) : (cylGpd G).obj ⥤ G.obj where
  obj x := x.obj
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

private def cylInc (G : SmallGroupoid) (b : Bool) : G.obj ⥤ (cylGpd G).obj where
  obj x := ⟨x, b⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma cylProj_isEquivalence (G : SmallGroupoid) : (cylProj G).IsEquivalence := by
  let unitIso : 𝟭 (cylGpd G).obj ≅ cylProj G ⋙ cylInc G false :=
    { hom := { app := fun x => 𝟙 x.obj
               naturality := fun _ _ f => (Category.comp_id _).trans (Category.id_comp _).symm }
      inv := { app := fun x => 𝟙 x.obj
               naturality := fun _ _ f => (Category.comp_id _).trans (Category.id_comp _).symm }
      hom_inv_id := by ext x; exact Category.id_comp (𝟙 x.obj)
      inv_hom_id := by ext x; exact Category.id_comp (𝟙 x.obj) }
  let counitIso : cylInc G false ⋙ cylProj G ≅ 𝟭 G.obj := Iso.refl (𝟭 G.obj)
  let eqv : (cylGpd G).obj ≌ G.obj := CategoryTheory.Equivalence.mk (cylProj G) (cylInc G false) unitIso counitIso
  exact eqv.isEquivalence_functor

private def cylHomotopy {G H : SmallGroupoid} {F₁ F₂ : G.obj ⥤ H.obj} (e : F₁ ≅ F₂) :
    (cylGpd G).obj ⥤ H.obj where
  obj x := match x.side with
    | false => F₁.obj x.obj
    | true => F₂.obj x.obj
  map {x y} f := match hx : x.side, hy : y.side with
    | false, false => F₁.map f
    | true, true => F₂.map f
    | false, true => F₁.map f ≫ e.hom.app y.obj
    | true, false => e.inv.app x.obj ≫ F₁.map f
  map_id x := by
    cases hx : x.side
    · exact F₁.map_id x.obj
    · exact F₂.map_id x.obj
  map_comp {x y z} f g := by
    let f' : x.obj ⟶ y.obj := f
    let g' : y.obj ⟶ z.obj := g
    cases hx : x.side <;> cases hy : y.side <;> cases hz : z.side
    · exact F₁.map_comp f' g'
    · change F₁.map (f' ≫ g') ≫ e.hom.app z.obj = F₁.map f' ≫ F₁.map g' ≫ e.hom.app z.obj
      rw [F₁.map_comp, Category.assoc]
    · change F₁.map (f' ≫ g') = (F₁.map f' ≫ e.hom.app y.obj) ≫ e.inv.app y.obj ≫ F₁.map g'
      rw [F₁.map_comp, Category.assoc, ← Category.assoc (e.hom.app y.obj),
        Iso.hom_inv_id_app, Category.id_comp]
    · change F₁.map (f' ≫ g') ≫ e.hom.app z.obj = (F₁.map f' ≫ e.hom.app y.obj) ≫ F₂.map g'
      rw [F₁.map_comp, Category.assoc, e.hom.naturality g', ← Category.assoc]
    · change e.inv.app x.obj ≫ F₁.map (f' ≫ g') = (e.inv.app x.obj ≫ F₁.map f') ≫ F₁.map g'
      rw [F₁.map_comp, Category.assoc]
    · change F₂.map (f' ≫ g') = (e.inv.app x.obj ≫ F₁.map f') ≫ F₁.map g' ≫ e.hom.app z.obj
      rw [Category.assoc, ← Category.assoc (F₁.map f'), ← F₁.map_comp, e.hom.naturality (f' ≫ g'),
        ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    · change e.inv.app x.obj ≫ F₁.map (f' ≫ g') = F₂.map f' ≫ e.inv.app y.obj ≫ F₁.map g'
      rw [F₁.map_comp, ← Category.assoc, ← e.inv.naturality f', Category.assoc]
    · exact F₂.map_comp f' g'

private lemma cylHomotopy_inc_false {G H : SmallGroupoid} {F₁ F₂ : G.obj ⥤ H.obj} (e : F₁ ≅ F₂) :
    cylInc G false ⋙ cylHomotopy e = F₁ := by
  rfl

private lemma cylHomotopy_inc_true {G H : SmallGroupoid} {F₁ F₂ : G.obj ⥤ H.obj} (e : F₁ ≅ F₂) :
    cylInc G true ⋙ cylHomotopy e = F₂ := by
  rfl

private lemma part2_localization :
    ∀ (C : Type 1) [Category.{0, 1} C] (Φ : SmallGroupoid ⥤ C),
      (∀ (G H : SmallGroupoid) (F : G.obj ⥤ H.obj), F.IsEquivalence → IsIso (Φ.map F)) →
        (∀ (G H : SmallGroupoid) (F₁ F₂ : G.obj ⥤ H.obj),
          Nonempty (F₁ ≅ F₂) → Φ.map F₁ = Φ.map F₂) ∧
        ∃! (Ψ : HoGpd ⥤ C), hoQuotient ⋙ Ψ = Φ := by
  intro C _ Φ hΦ
  have hNat : ∀ (G H : SmallGroupoid) (F₁ F₂ : G.obj ⥤ H.obj),
      Nonempty (F₁ ≅ F₂) → Φ.map F₁ = Φ.map F₂ := by
    intro G H F₁ F₂ ⟨e⟩
    have hProjIso : IsIso (Φ.map (cylProj G)) :=
      hΦ (cylGpd G) G (cylProj G) (cylProj_isEquivalence G)
    have hcomp_f : Φ.map (cylInc G false) ≫ Φ.map (cylProj G) = 𝟙 (Φ.obj G) := by
      rw [← Φ.map_comp]
      exact Φ.map_id G
    have hcomp_t : Φ.map (cylInc G true) ≫ Φ.map (cylProj G) = 𝟙 (Φ.obj G) := by
      rw [← Φ.map_comp]
      exact Φ.map_id G
    have hIncEq : Φ.map (cylInc G false) = Φ.map (cylInc G true) :=
      (cancel_mono (Φ.map (cylProj G))).mp (hcomp_f.trans hcomp_t.symm)
    calc Φ.map F₁
        = Φ.map (cylInc G false ⋙ cylHomotopy e) := by rw [cylHomotopy_inc_false]
      _ = Φ.map (cylInc G false) ≫ Φ.map (cylHomotopy e) := Φ.map_comp _ _
      _ = Φ.map (cylInc G true) ≫ Φ.map (cylHomotopy e) := by rw [hIncEq]
      _ = Φ.map (cylInc G true ⋙ cylHomotopy e) := (Φ.map_comp _ _).symm
      _ = Φ.map F₂ := by rw [cylHomotopy_inc_true]
  refine ⟨hNat, ?_⟩
  let Ψ : HoGpd ⥤ C :=
    { obj := fun G => Φ.obj G.val
      map := fun {G H} f => Quotient.lift (fun F => Φ.map F) (fun F₁ F₂ h => hNat G.val H.val F₁ F₂ h) f
      map_id := fun G => Φ.map_id G.val
      map_comp := fun {G H K} f g => by
        refine Quotient.inductionOn₂ f g (fun F₁ F₂ => ?_)
        exact Φ.map_comp F₁ F₂ }
  refine ⟨Ψ, ?_, ?_⟩
  · exact Functor.ext (fun _ => rfl) (fun _ _ _ => by change Φ.map _ = eqToHom rfl ≫ Φ.map _ ≫ eqToHom rfl; simp)
  · intro Ψ' hΨ'
    refine Functor.ext (fun G => ?_) (fun G H f => ?_)
    · exact congrArg (fun (K : SmallGroupoid ⥤ C) => K.obj G.val) hΨ'
    · refine Quotient.inductionOn f (fun F => ?_)
      have hmap := Functor.congr_hom hΨ' F
      simpa [Ψ, hoQuotient] using hmap

/-! ### Raw groups and their delooping groupoids for Parts 3 and 4 -/

private structure RawGroup where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  inv_mul : ∀ x, mul (inv x) x = one
  mul_inv : ∀ x, mul x (inv x) = one

private structure DeloopObj (R : RawGroup) where
  unit : Unit

private instance deloopCategory (R : RawGroup) : Category.{0, 0} (DeloopObj R) where
  Hom _ _ := R.carrier
  id _ := R.one
  comp f g := R.mul f g
  id_comp := R.one_mul
  comp_id := R.mul_one
  assoc := R.mul_assoc

private instance deloopGroupoidInst (R : RawGroup) : Groupoid.{0, 0} (DeloopObj R) where
  inv f := R.inv f
  inv_comp := R.inv_mul
  comp_inv := R.mul_inv

private def deloopGpd (R : RawGroup) : SmallGroupoid := ⟨DeloopObj R⟩

private def deloopHom {R S : RawGroup} (φ : R.carrier → S.carrier)
    (h1 : φ R.one = S.one) (hmul : ∀ x y, φ (R.mul x y) = S.mul (φ x) (φ y)) :
    (deloopGpd R).obj ⥤ (deloopGpd S).obj where
  obj _ := ⟨()⟩
  map f := φ f
  map_id _ := h1
  map_comp := hmul

private def unitRawGroup : RawGroup where
  carrier := Unit
  one := ()
  mul _ _ := ()
  inv _ := ()
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl
  inv_mul _ := rfl
  mul_inv _ := rfl

private def z2RawGroup : RawGroup where
  carrier := Bool
  one := false
  mul := xor
  inv x := x
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  inv_mul x := by cases x <;> rfl
  mul_inv x := by cases x <;> rfl

/-! ### Part 3: The iso-comma groupoid is not a pullback in `HoGpd` -/

private lemma part3_isoComma_not_pullback :
    ∃ (G₁ G₂ H : SmallGroupoid) (F₁ : G₁.obj ⥤ H.obj) (F₂ : G₂.obj ⥤ H.obj),
      ¬ IsPullbackSquare
          (hoQuotient.map F₁) (hoQuotient.map F₂)
          (hoQuotient.map (isoCommaFst F₁ F₂)) (hoQuotient.map (isoCommaSnd F₁ F₂)) := by
  let pt := deloopGpd unitRawGroup
  let b2 := deloopGpd z2RawGroup
  let incl : pt.obj ⥤ b2.obj :=
    deloopHom (fun _ => false) rfl (fun _ _ => rfl)
  refine ⟨pt, pt, b2, incl, incl, ?_⟩
  intro hPB
  let x₀ : (isoCommaGroupoid incl incl).obj :=
    { left := ⟨()⟩
      right := ⟨()⟩
      iso := { hom := false, inv := false, hom_inv_id := rfl, inv_hom_id := rfl } }
  let x₁ : (isoCommaGroupoid incl incl).obj :=
    { left := ⟨()⟩
      right := ⟨()⟩
      iso := { hom := true, inv := true, hom_inv_id := rfl, inv_hom_id := rfl } }
  let c₀ : pt.obj ⥤ (isoCommaGroupoid incl incl).obj :=
    { obj := fun _ => x₀
      map := fun _ => 𝟙 x₀
      map_id := fun _ => rfl
      map_comp := fun _ _ => (Category.id_comp (𝟙 x₀)).symm }
  let c₁ : pt.obj ⥤ (isoCommaGroupoid incl incl).obj :=
    { obj := fun _ => x₁
      map := fun _ => 𝟙 x₁
      map_id := fun _ => rfl
      map_comp := fun _ _ => (Category.id_comp (𝟙 x₁)).symm }
  have huniq := hPB.2 ⟨pt⟩ (𝟙 (⟨pt⟩ : HoGpd)) (𝟙 (⟨pt⟩ : HoGpd)) rfl
  rcases huniq with ⟨w, _, hw_uniq⟩
  have hpt_id : ∀ (K : pt.obj ⥤ pt.obj), K = 𝟭 pt.obj := by
    intro K
    refine Functor.ext (fun x => ?_) (fun x y f => ?_)
    · cases x; cases K.obj ⟨()⟩; rfl
    · exact rfl
  have hc0_fst : hoQuotient.map c₀ ≫ hoQuotient.map (isoCommaFst incl incl) = 𝟙 (⟨pt⟩ : HoGpd) :=
    congrArg (Quotient.mk (natIsoSetoid pt pt)) (hpt_id (c₀ ⋙ isoCommaFst incl incl))
  have hc0_snd : hoQuotient.map c₀ ≫ hoQuotient.map (isoCommaSnd incl incl) = 𝟙 (⟨pt⟩ : HoGpd) :=
    congrArg (Quotient.mk (natIsoSetoid pt pt)) (hpt_id (c₀ ⋙ isoCommaSnd incl incl))
  have hc1_fst : hoQuotient.map c₁ ≫ hoQuotient.map (isoCommaFst incl incl) = 𝟙 (⟨pt⟩ : HoGpd) :=
    congrArg (Quotient.mk (natIsoSetoid pt pt)) (hpt_id (c₁ ⋙ isoCommaFst incl incl))
  have hc1_snd : hoQuotient.map c₁ ≫ hoQuotient.map (isoCommaSnd incl incl) = 𝟙 (⟨pt⟩ : HoGpd) :=
    congrArg (Quotient.mk (natIsoSetoid pt pt)) (hpt_id (c₁ ⋙ isoCommaSnd incl incl))
  have h01 : hoQuotient.map c₀ = hoQuotient.map c₁ :=
    (hw_uniq (hoQuotient.map c₀) ⟨hc0_fst, hc0_snd⟩).trans
      (hw_uniq (hoQuotient.map c₁) ⟨hc1_fst, hc1_snd⟩).symm
  have hiso : Nonempty (c₀ ≅ c₁) := Quotient.exact h01
  rcases hiso with ⟨e⟩
  have hcomm := (e.hom.app ⟨()⟩).comm
  change xor false true = xor false false at hcomm
  exact Bool.noConfusion hcomm

/-! ### Part 4: `HoGpd` does not have all pullbacks -/

private def k4RawGroup : RawGroup where
  carrier := Bool × Bool
  one := (false, false)
  mul x y := (xor x.1 y.1, xor x.2 y.2)
  inv x := x
  one_mul x := by cases x with | mk a b => cases a <;> cases b <;> rfl
  mul_one x := by cases x with | mk a b => cases a <;> cases b <;> rfl
  mul_assoc x y z := by
    cases x with | mk a₁ b₁ =>
    cases y with | mk a₂ b₂ =>
    cases z with | mk a₃ b₃ =>
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> cases a₃ <;> cases b₃ <;> rfl
  inv_mul x := by cases x with | mk a b => cases a <;> cases b <;> rfl
  mul_inv x := by cases x with | mk a b => cases a <;> cases b <;> rfl

private lemma k4_mul_comm (x y : k4RawGroup.carrier) :
    k4RawGroup.mul x y = k4RawGroup.mul y x := by
  cases x with | mk a₁ b₁ =>
  cases y with | mk a₂ b₂ =>
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> rfl

private inductive C4 where
  | c0 | c1 | c2 | c3

private def c4Add : C4 → C4 → C4
  | .c0, x => x
  | .c1, .c0 => .c1 | .c1, .c1 => .c2 | .c1, .c2 => .c3 | .c1, .c3 => .c0
  | .c2, .c0 => .c2 | .c2, .c1 => .c3 | .c2, .c2 => .c0 | .c2, .c3 => .c1
  | .c3, .c0 => .c3 | .c3, .c1 => .c0 | .c3, .c2 => .c1 | .c3, .c3 => .c2

private def c4Neg : C4 → C4
  | .c0 => .c0 | .c1 => .c3 | .c2 => .c2 | .c3 => .c1

private def d4Mul (x y : Bool × C4) : Bool × C4 :=
  (xor x.1 y.1, if x.1 then c4Add x.2 (c4Neg y.2) else c4Add x.2 y.2)

private def d4Inv (x : Bool × C4) : Bool × C4 :=
  (x.1, if x.1 then x.2 else c4Neg x.2)

private def d4RawGroup : RawGroup where
  carrier := Bool × C4
  one := (false, .c0)
  mul := d4Mul
  inv := d4Inv
  one_mul x := by rcases x with ⟨b, k⟩; cases b <;> cases k <;> rfl
  mul_one x := by rcases x with ⟨b, k⟩; cases b <;> cases k <;> rfl
  mul_assoc x y z := by
    rcases x with ⟨b₁, k₁⟩; rcases y with ⟨b₂, k₂⟩; rcases z with ⟨b₃, k₃⟩
    cases b₁ <;> cases k₁ <;> cases b₂ <;> cases k₂ <;> cases b₃ <;> cases k₃ <;> rfl
  inv_mul x := by rcases x with ⟨b, k⟩; cases b <;> cases k <;> rfl
  mul_inv x := by rcases x with ⟨b, k⟩; cases b <;> cases k <;> rfl

private def prodRawGroup (R S : RawGroup) : RawGroup where
  carrier := R.carrier × S.carrier
  one := (R.one, S.one)
  mul x y := (R.mul x.1 y.1, S.mul x.2 y.2)
  inv x := (R.inv x.1, S.inv x.2)
  one_mul x := by cases x; exact Prod.ext (R.one_mul _) (S.one_mul _)
  mul_one x := by cases x; exact Prod.ext (R.mul_one _) (S.mul_one _)
  mul_assoc x y z := by cases x; cases y; cases z; exact Prod.ext (R.mul_assoc _ _ _) (S.mul_assoc _ _ _)
  inv_mul x := by cases x; exact Prod.ext (R.inv_mul _) (S.inv_mul _)
  mul_inv x := by cases x; exact Prod.ext (R.mul_inv _) (S.mul_inv _)

private def uHom (x : k4RawGroup.carrier) : d4RawGroup.carrier :=
  (xor x.1 x.2, .c0)

private def vHom (x : k4RawGroup.carrier) : d4RawGroup.carrier :=
  (xor x.1 x.2, if x.2 then .c2 else .c0)

private lemma uHom_mul (x y : k4RawGroup.carrier) :
    uHom (k4RawGroup.mul x y) = d4RawGroup.mul (uHom x) (uHom y) := by
  cases x with | mk a₁ b₁ =>
  cases y with | mk a₂ b₂ =>
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> rfl

private lemma vHom_mul (x y : k4RawGroup.carrier) :
    vHom (k4RawGroup.mul x y) = d4RawGroup.mul (vHom x) (vHom y) := by
  cases x with | mk a₁ b₁ =>
  cases y with | mk a₂ b₂ =>
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> rfl

private lemma part4_no_pullbacks :
    ∃ (A B D : HoGpd) (f : A ⟶ D) (g : B ⟶ D),
      ¬ ∃ (P : HoGpd) (p₁ : P ⟶ A) (p₂ : P ⟶ B), IsPullbackSquare f g p₁ p₂ := by
  let bk4 := deloopGpd k4RawGroup
  let bprod := deloopGpd (prodRawGroup k4RawGroup d4RawGroup)
  let fFun : bk4.obj ⥤ bprod.obj :=
    deloopHom (fun x => (x, uHom x)) rfl (fun x y => Prod.ext rfl (uHom_mul x y))
  let gFun : bk4.obj ⥤ bprod.obj :=
    deloopHom (fun x => (x, vHom x)) rfl (fun x y => Prod.ext rfl (vHom_mul x y))
  refine ⟨⟨bk4⟩, ⟨bk4⟩, ⟨bprod⟩, hoQuotient.map fFun, hoQuotient.map gFun, ?_⟩
  rintro ⟨⟨P⟩, p₁, p₂, hPB⟩
  refine Quotient.inductionOn₂ p₁ p₂ (fun E₁ E₂ hPB => ?_) hPB
  -- Step 1: P is nonempty and connected via cones from the terminal groupoid `pt`.
  let pt := deloopGpd unitRawGroup
  let ptToK4 : pt.obj ⥤ bk4.obj := deloopHom (fun _ => k4RawGroup.one) rfl (fun _ _ => rfl)
  have hpt_comm :
      hoQuotient.map ptToK4 ≫ hoQuotient.map fFun =
      hoQuotient.map ptToK4 ≫ hoQuotient.map gFun := by
    change Quotient.mk (natIsoSetoid pt bprod) (ptToK4 ⋙ fFun) =
      Quotient.mk (natIsoSetoid pt bprod) (ptToK4 ⋙ gFun)
    congr 1
  rcases hPB.2 ⟨pt⟩ (hoQuotient.map ptToK4) (hoQuotient.map ptToK4) hpt_comm with
    ⟨wPt, _, hwPt_uniq⟩
  refine Quotient.inductionOn wPt (fun Wpt hwPt_uniq => ?_) hwPt_uniq
  let x₀ : P.obj := Wpt.obj ⟨()⟩
  have hconn : ∀ x : P.obj, Nonempty (x ⟶ x₀) := by
    intro x
    let cx : pt.obj ⥤ P.obj :=
      { obj := fun _ => x
        map := fun _ => 𝟙 x
        map_id := fun _ => rfl
        map_comp := fun _ _ => (Category.id_comp (𝟙 x)).symm }
    have hpt_k4 : ∀ (K : pt.obj ⥤ bk4.obj), hoQuotient.map K = hoQuotient.map ptToK4 := by
      intro K
      refine Quotient.sound (show Nonempty (K ≅ ptToK4) from ⟨{
        hom := { app := fun _ => k4RawGroup.one
                 naturality := fun u v m => by
                   rcases u with ⟨⟨⟩⟩; rcases v with ⟨⟨⟩⟩; cases m
                   have hK : K.map (𝟙 (⟨()⟩ : pt.obj)) = 𝟙 (K.obj ⟨()⟩) := K.map_id ⟨()⟩
                   change k4RawGroup.mul (K.map (𝟙 (⟨()⟩ : pt.obj))) k4RawGroup.one =
                     k4RawGroup.mul k4RawGroup.one k4RawGroup.one
                   rw [hK]; rfl }
        inv := { app := fun _ => k4RawGroup.one
                 naturality := fun u v m => by
                   rcases u with ⟨⟨⟩⟩; rcases v with ⟨⟨⟩⟩; cases m
                   have hK : K.map (𝟙 (⟨()⟩ : pt.obj)) = 𝟙 (K.obj ⟨()⟩) := K.map_id ⟨()⟩
                   change k4RawGroup.mul k4RawGroup.one k4RawGroup.one =
                     k4RawGroup.mul k4RawGroup.one (K.map (𝟙 (⟨()⟩ : pt.obj)))
                   rw [hK]; rfl }
        hom_inv_id := by ext u; rfl
        inv_hom_id := by ext u; rfl }⟩)
    have hcx1 : hoQuotient.map cx ≫ hoQuotient.map E₁ = hoQuotient.map ptToK4 :=
      hpt_k4 (cx ⋙ E₁)
    have hcx2 : hoQuotient.map cx ≫ hoQuotient.map E₂ = hoQuotient.map ptToK4 :=
      hpt_k4 (cx ⋙ E₂)
    have heq : hoQuotient.map cx = hoQuotient.map Wpt :=
      hwPt_uniq (hoQuotient.map cx) ⟨hcx1, hcx2⟩
    rcases Quotient.exact heq with ⟨η⟩
    exact ⟨η.hom.app ⟨()⟩⟩
  -- Step 2: From `E₁ ⋙ fFun ≅ E₂ ⋙ gFun`, extract `E₁ ≅ E₂` and conjugation `u ∘ E₁ ~ v ∘ E₁`.
  have hsq : Nonempty (E₁ ⋙ fFun ≅ E₂ ⋙ gFun) := Quotient.exact hPB.1
  rcases hsq with ⟨ηsq⟩
  have hconj : ∀ (ℓ : x₀ ⟶ x₀),
      uHom (E₁.map ℓ) = d4RawGroup.one → vHom (E₁.map ℓ) = d4RawGroup.one := by
    intro ℓ hu1
    have hnat := ηsq.hom.naturality ℓ
    have hfst : k4RawGroup.mul (E₁.map ℓ) (ηsq.hom.app x₀).1 =
        k4RawGroup.mul (ηsq.hom.app x₀).1 (E₂.map ℓ) := congrArg Prod.fst hnat
    have hE12 : E₁.map ℓ = E₂.map ℓ := by
      let c : k4RawGroup.carrier := (ηsq.hom.app x₀).1
      let a : k4RawGroup.carrier := E₁.map ℓ
      let b : k4RawGroup.carrier := E₂.map ℓ
      have hcab : k4RawGroup.mul c a = k4RawGroup.mul c b := by
        rw [k4_mul_comm c a]; exact hfst
      have hcancel : ∀ (x y z : k4RawGroup.carrier),
          k4RawGroup.mul x y = k4RawGroup.mul x z → y = z := by
        intro x y z h
        have h' := congrArg (k4RawGroup.mul (k4RawGroup.inv x)) h
        rw [← k4RawGroup.mul_assoc, ← k4RawGroup.mul_assoc, k4RawGroup.inv_mul,
          k4RawGroup.one_mul, k4RawGroup.one_mul] at h'
        exact h'
      exact hcancel c a b hcab
    have hsnd : d4RawGroup.mul (uHom (E₁.map ℓ)) (ηsq.hom.app x₀).2 =
        d4RawGroup.mul (ηsq.hom.app x₀).2 (vHom (E₂.map ℓ)) := congrArg Prod.snd hnat
    rw [hu1, d4RawGroup.one_mul, ← hE12] at hsnd
    have hcancel := congrArg (d4RawGroup.mul (d4RawGroup.inv (ηsq.hom.app x₀).2)) hsnd
    rw [← d4RawGroup.mul_assoc, d4RawGroup.inv_mul, d4RawGroup.one_mul] at hcancel
    exact hcancel.symm
  -- Step 3: Helper to lift any `φ : B(ℤ/2) ⥤ B(K₄)` with `φ ⋙ fFun ≅ φ ⋙ gFun` to a loop at `x₀`.
  let b2 := deloopGpd z2RawGroup
  have hlift_loop : ∀ (a : k4RawGroup.carrier) (g₀ : d4RawGroup.carrier),
      d4RawGroup.mul (uHom a) g₀ = d4RawGroup.mul g₀ (vHom a) →
      ∃ ℓ : x₀ ⟶ x₀, E₁.map ℓ = a := by
    intro a g₀ hga
    let φ : b2.obj ⥤ bk4.obj :=
      deloopHom (fun (b : Bool) => if b then a else k4RawGroup.one) rfl (fun b₁ b₂ => by
        cases b₁ <;> cases b₂
        · rfl
        · exact (k4RawGroup.one_mul a).symm
        · exact (k4RawGroup.mul_one a).symm
        · exact (k4RawGroup.inv_mul a).symm)
    have hφ_iso : Nonempty (φ ⋙ fFun ≅ φ ⋙ gFun) := by
      refine ⟨{ hom := { app := fun _ => (k4RawGroup.one, g₀)
                         naturality := fun _ _ b => by
                           cases b
                           · exact Prod.ext rfl
                               ((d4RawGroup.one_mul g₀).trans (d4RawGroup.mul_one g₀).symm)
                           · exact Prod.ext
                               ((k4RawGroup.mul_one a).trans (k4RawGroup.one_mul a).symm) hga }
                inv := { app := fun _ => (k4RawGroup.one, d4RawGroup.inv g₀)
                         naturality := fun _ _ b => by
                           cases b
                           · exact Prod.ext rfl
                               ((d4RawGroup.one_mul _).trans (d4RawGroup.mul_one _).symm)
                           · refine Prod.ext
                               ((k4RawGroup.mul_one a).trans (k4RawGroup.one_mul a).symm) ?_
                             have h1 : d4RawGroup.mul (d4RawGroup.inv g₀)
                                 (d4RawGroup.mul (d4RawGroup.mul (uHom a) g₀) (d4RawGroup.inv g₀)) =
                                 d4RawGroup.mul (d4RawGroup.inv g₀)
                                 (d4RawGroup.mul (d4RawGroup.mul g₀ (vHom a)) (d4RawGroup.inv g₀)) :=
                               congrArg (fun z => d4RawGroup.mul (d4RawGroup.inv g₀)
                                 (d4RawGroup.mul z (d4RawGroup.inv g₀))) hga
                             rw [d4RawGroup.mul_assoc (uHom a), d4RawGroup.mul_inv,
                               d4RawGroup.mul_one, ← d4RawGroup.mul_assoc (d4RawGroup.inv g₀),
                               ← d4RawGroup.mul_assoc (d4RawGroup.inv g₀), d4RawGroup.inv_mul,
                               d4RawGroup.one_mul] at h1
                             exact h1.symm }
                hom_inv_id := by
                  ext u
                  exact Prod.ext rfl (d4RawGroup.mul_inv g₀)
                inv_hom_id := by
                  ext u
                  exact Prod.ext rfl (d4RawGroup.inv_mul g₀) }⟩
    have hφ_comm :
        hoQuotient.map φ ≫ hoQuotient.map fFun =
        hoQuotient.map φ ≫ hoQuotient.map gFun :=
      Quotient.sound hφ_iso
    rcases hPB.2 ⟨b2⟩ (hoQuotient.map φ) (hoQuotient.map φ) hφ_comm with ⟨w, ⟨hw1, _⟩, _⟩
    refine Quotient.inductionOn w (fun W hw1 => ?_) hw1
    rcases Quotient.exact hw1 with ⟨ηW⟩
    rcases hconn (W.obj ⟨()⟩) with ⟨γ⟩
    let t : (⟨()⟩ : b2.obj) ⟶ (⟨()⟩ : b2.obj) := true
    let wt : W.obj ⟨()⟩ ⟶ W.obj ⟨()⟩ := W.map (X := ⟨()⟩) (Y := ⟨()⟩) t
    let ℓ : x₀ ⟶ x₀ := Groupoid.inv γ ≫ wt ≫ γ
    refine ⟨ℓ, ?_⟩
    have hnatW := @NatTrans.naturality _ _ _ _ _ _ ηW.hom ⟨()⟩ ⟨()⟩ t
    have hWtrue : E₁.map wt = a := by
      let c : k4RawGroup.carrier := ηW.hom.app ⟨()⟩
      let x : k4RawGroup.carrier := E₁.map wt
      have hxc : k4RawGroup.mul x c = k4RawGroup.mul a c := by
        rw [k4_mul_comm a c]
        exact hnatW
      have hcancel := congrArg (fun z => k4RawGroup.mul z (k4RawGroup.inv c)) hxc
      rw [k4RawGroup.mul_assoc, k4RawGroup.mul_assoc, k4RawGroup.mul_inv,
        k4RawGroup.mul_one, k4RawGroup.mul_one] at hcancel
      exact hcancel
    have hEγ : k4RawGroup.mul (E₁.map (Groupoid.inv γ)) (E₁.map γ) = k4RawGroup.one := by
      change E₁.map (Groupoid.inv γ) ≫ E₁.map γ = 𝟙 _
      rw [← E₁.map_comp, Groupoid.inv_comp, E₁.map_id]
    have hℓ_map : E₁.map ℓ = E₁.map (Groupoid.inv γ) ≫ E₁.map wt ≫ E₁.map γ := by
      simp [ℓ]
    rw [hℓ_map, hWtrue]
    let g1 : k4RawGroup.carrier := E₁.map (Groupoid.inv γ)
    let g2 : k4RawGroup.carrier := E₁.map γ
    have h12 : k4RawGroup.mul g1 g2 = k4RawGroup.one := hEγ
    change k4RawGroup.mul g1 (k4RawGroup.mul a g2) = a
    rw [k4_mul_comm a g2, ← k4RawGroup.mul_assoc, h12, k4RawGroup.one_mul]
  -- Step 4: Lift `a = (true, false)` (conjugated by `1`) and `b = (false, true)` (conjugated by `r`).
  rcases hlift_loop (true, false) (false, .c0) rfl with ⟨ℓ₁, hℓ₁⟩
  rcases hlift_loop (false, true) (false, .c1) rfl with ⟨ℓ₂, hℓ₂⟩
  have hprod : E₁.map (ℓ₁ ≫ ℓ₂) = (true, true) := by
    rw [E₁.map_comp, hℓ₁, hℓ₂]
    rfl
  have hu1 : uHom (E₁.map (ℓ₁ ≫ ℓ₂)) = d4RawGroup.one := by
    rw [hprod]; rfl
  have hv1 := hconj (ℓ₁ ≫ ℓ₂) hu1
  rw [hprod] at hv1
  have h20 : C4.c2 = C4.c0 := congrArg Prod.snd hv1
  exact C4.noConfusion h20

end OMA.S_mo_155422.Proof

theorem OMA.solution : type_of% @OMA.S_mo_155422.main :=
  ⟨OMA.S_mo_155422.Proof.part1_equiv_iff_isIso,
   OMA.S_mo_155422.Proof.part2_localization,
   OMA.S_mo_155422.Proof.part3_isoComma_not_pullback,
   OMA.S_mo_155422.Proof.part4_no_pullbacks⟩
