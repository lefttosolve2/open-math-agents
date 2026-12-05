import OMAStatements.S_mo_514816

open CategoryTheory CategoryTheory.Limits OMA.S_mo_514816

namespace OMA.P_mo_514816

universe v

lemma eqToHom_cancel_left {C : Type*} [Category C] {X Y Z : C} (h : X = Y) (f : X ⟶ Z) :
    eqToHom h ≫ eqToHom h.symm ≫ f = f := by
  subst h; simp

lemma eqToHom_cancel_left' {C : Type*} [Category C] {X Y Z : C} (h : X = Y) (f : Y ⟶ Z) :
    eqToHom h.symm ≫ eqToHom h ≫ f = f := by
  subst h; simp

lemma eqToHom_symm_id_eq {C : Type*} [Category C] {X Y : C} (h : X = Y) :
    eqToHom h.symm ≫ 𝟙 X ≫ eqToHom h = 𝟙 Y := by
  subst h; simp

lemma eqToHom_conj_eq {C : Type*} [Category C] {X Y X' Y' : C}
    (h1 : X = X') (h2 : Y = Y') {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : eqToHom h1.symm ≫ f ≫ eqToHom h2 = g) :
    f ≫ eqToHom h2 = eqToHom h1 ≫ g := by
  subst h1; subst h2; simpa using h

lemma eqToHom_conj_of_eq {C : Type*} [Category C] {X Y X' Y' : C}
    (h1 : X = X') (h2 : Y = Y') {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : f ≫ eqToHom h2 = eqToHom h1 ≫ g) :
    eqToHom h1.symm ≫ f ≫ eqToHom h2 = g := by
  subst h1; subst h2; simpa using h

lemma eqToHom_conj_symm {C : Type*} [Category C] {X Y X' Y' : C}
    (h1 : X = X') (h2 : Y = Y') {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : f ≫ eqToHom h2 = eqToHom h1 ≫ g) :
    g ≫ eqToHom h2.symm = eqToHom h1.symm ≫ f := by
  subst h1; subst h2; simpa using h.symm

lemma eqToHom_comp_conj {C : Type*} [Category C] {X Y Z X' Y' Z' : C}
    (h1 : X = X') (h2 : Y = Y') (h3 : Z = Z') (f : X ⟶ Y) (g : Y ⟶ Z) :
    eqToHom h1.symm ≫ (f ≫ g) ≫ eqToHom h3 =
      (eqToHom h1.symm ≫ f ≫ eqToHom h2) ≫ (eqToHom h2.symm ≫ g ≫ eqToHom h3) := by
  subst h1; subst h2; subst h3; simp

lemma eqToHom_conj_naturality {C : Type*} [Category C]
    {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C}
    (e1 : X₂ = X₁) (e2 : Y₂ = Y₁) (h11 : X₁ = Z₁) (h12 : Y₁ = Z₂)
    (h21 : X₂ = Z₁) (h22 : Y₂ = Z₂)
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (hf : f₂ = eqToHom e1 ≫ f₁ ≫ eqToHom e2.symm) :
    eqToHom h21.symm ≫ f₂ ≫ eqToHom h22 = eqToHom h11.symm ≫ f₁ ≫ eqToHom h12 := by
  subst e1; subst e2; subst h11; subst h12; simpa using hf

lemma eqToHom_conj_id_comm {C : Type*} [Category C] {X Y Z : C}
    (h1 : X = Z) (h2 : Y = Z) {f : X ⟶ Y} {g : Z ⟶ Z}
    (h : f ≫ eqToHom h2 = eqToHom h1 ≫ g) :
    (eqToHom h1.symm ≫ f ≫ eqToHom h2) ≫ 𝟙 Z = 𝟙 Z ≫ g := by
  subst h1; subst h2; simpa using h

lemma eqToHom_id_trans {C : Type*} [Category C] {X Y : C} (h1 : X = Y) (h2 : Y = X) :
    𝟙 X = eqToHom h1 ≫ 𝟙 Y ≫ eqToHom h2 := by
  subst h1; simp

lemma eqToHom_trans_left {C : Type*} [Category C] {W X Y Z : C}
    (h1 : W = X) (h2 : X = Y) (h12 : W = Y) (f : Y ⟶ Z) :
    eqToHom h12 ≫ f = eqToHom h1 ≫ eqToHom h2 ≫ f := by
  subst h1; subst h2; simp

lemma eqToHom_comp_mid {C : Type*} [Category C] {A B B' C₁ C₂ D E : C}
    (hA : A = B) (hC1 : C₁ = B') (hC2 : B' = C₂) (hC : C₁ = C₂) (hE : D = E)
    (f : B ⟶ C₁) (g : C₂ ⟶ D) :
    (eqToHom hA ≫ f ≫ eqToHom hC1) ≫ eqToHom hC2 ≫ g ≫ eqToHom hE =
      eqToHom hA ≫ (f ≫ eqToHom hC ≫ g) ≫ eqToHom hE := by
  subst hA; subst hC1; subst hC2; subst hE; simp

/-! ### 1. Explicit strict pullback of small categories -/

structure StrictPB {A B C : Cat.{v, v}} (f : A ⟶ C) (g : B ⟶ C) where
  fstObj : A
  sndObj : B
  eq : f.toFunctor.obj fstObj = g.toFunctor.obj sndObj

structure StrictPBHom {A B C : Cat.{v, v}} {f : A ⟶ C} {g : B ⟶ C}
    (p q : StrictPB f g) where
  fstMap : p.fstObj ⟶ q.fstObj
  sndMap : p.sndObj ⟶ q.sndObj
  comm : f.toFunctor.map fstMap ≫ eqToHom q.eq = eqToHom p.eq ≫ g.toFunctor.map sndMap

lemma StrictPBHom.ext {A B C : Cat.{v, v}} {f : A ⟶ C} {g : B ⟶ C}
    {p q : StrictPB f g} {m₁ m₂ : StrictPBHom p q}
    (h1 : m₁.fstMap = m₂.fstMap) (h2 : m₁.sndMap = m₂.sndMap) : m₁ = m₂ := by
  cases m₁; cases m₂; simp_all

instance {A B C : Cat.{v, v}} (f : A ⟶ C) (g : B ⟶ C) : SmallCategory (StrictPB f g) where
  Hom := StrictPBHom
  id p := ⟨𝟙 p.fstObj, 𝟙 p.sndObj, by simp⟩
  comp m₁ m₂ := ⟨m₁.fstMap ≫ m₂.fstMap, m₁.sndMap ≫ m₂.sndMap, by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, m₂.comm, ← Category.assoc, m₁.comm,
      Category.assoc]⟩
  id_comp m := StrictPBHom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id m := StrictPBHom.ext (Category.comp_id _) (Category.comp_id _)
  assoc m₁ m₂ m₃ := StrictPBHom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

def StrictPB.fstF {A B C : Cat.{v, v}} (f : A ⟶ C) (g : B ⟶ C) : StrictPB f g ⥤ A where
  obj p := p.fstObj
  map m := m.fstMap

def StrictPB.sndF {A B C : Cat.{v, v}} (f : A ⟶ C) (g : B ⟶ C) : StrictPB f g ⥤ B where
  obj p := p.sndObj
  map m := m.sndMap

def StrictPB.fst {A B C : Cat.{v, v}} (f : A ⟶ C) (g : B ⟶ C) : Cat.of (StrictPB f g) ⟶ A :=
  Cat.Hom.ofFunctor (C := Cat.of (StrictPB f g)) (StrictPB.fstF f g)

def StrictPB.snd {A B C : Cat.{v, v}} (f : A ⟶ C) (g : B ⟶ C) : Cat.of (StrictPB f g) ⟶ B :=
  Cat.Hom.ofFunctor (C := Cat.of (StrictPB f g)) (StrictPB.sndF f g)

lemma StrictPB.condition {A B C : Cat.{v, v}} (f : A ⟶ C) (g : B ⟶ C) :
    StrictPB.fst f g ≫ f = StrictPB.snd f g ≫ g := by
  apply Cat.Hom.ext
  change StrictPB.fstF f g ⋙ f.toFunctor = StrictPB.sndF f g ⋙ g.toFunctor
  refine Functor.hext (fun p => p.eq) (fun p q m => ?_)
  change HEq (f.toFunctor.map m.fstMap) (g.toFunctor.map m.sndMap)
  rw [← conj_eqToHom_iff_heq (f.toFunctor.map m.fstMap) (g.toFunctor.map m.sndMap) p.eq q.eq]
  have hc := congrArg (fun t => t ≫ eqToHom q.eq.symm) m.comm
  simpa [Category.assoc] using hc

def StrictPB.liftF {A B C D : Cat.{v, v}} {f : A ⟶ C} {g : B ⟶ C}
    (u : D ⟶ A) (w : D ⟶ B) (h : u ≫ f = w ≫ g) : D ⥤ StrictPB f g where
  obj d :=
    { fstObj := u.toFunctor.obj d
      sndObj := w.toFunctor.obj d
      eq := Functor.congr_obj (congrArg Cat.Hom.toFunctor h) d }
  map {d₁ d₂} m :=
    { fstMap := u.toFunctor.map m
      sndMap := w.toFunctor.map m
      comm := by
        have hm := Functor.congr_hom (congrArg Cat.Hom.toFunctor h) m
        dsimp at hm
        rw [hm]
        simp }
  map_id d := StrictPBHom.ext (u.toFunctor.map_id d) (w.toFunctor.map_id d)
  map_comp m₁ m₂ := StrictPBHom.ext (u.toFunctor.map_comp m₁ m₂) (w.toFunctor.map_comp m₁ m₂)

def StrictPB.lift {A B C D : Cat.{v, v}} {f : A ⟶ C} {g : B ⟶ C}
    (u : D ⟶ A) (w : D ⟶ B) (h : u ≫ f = w ≫ g) : D ⟶ Cat.of (StrictPB f g) :=
  Cat.Hom.ofFunctor (D := Cat.of (StrictPB f g)) (StrictPB.liftF u w h)

@[simp]
lemma StrictPB.lift_fst {A B C D : Cat.{v, v}} {f : A ⟶ C} {g : B ⟶ C}
    (u : D ⟶ A) (w : D ⟶ B) (h : u ≫ f = w ≫ g) :
    StrictPB.lift u w h ≫ StrictPB.fst f g = u := by
  apply Cat.Hom.ext
  change StrictPB.liftF u w h ⋙ StrictPB.fstF f g = u.toFunctor
  exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

@[simp]
lemma StrictPB.lift_fst_assoc {A B C D E : Cat.{v, v}} {f : A ⟶ C} {g : B ⟶ C}
    (u : D ⟶ A) (w : D ⟶ B) (h : u ≫ f = w ≫ g) (k : A ⟶ E) :
    StrictPB.lift u w h ≫ StrictPB.fst f g ≫ k = u ≫ k := by
  rw [← Category.assoc, StrictPB.lift_fst]

@[simp]
lemma StrictPB.lift_snd {A B C D : Cat.{v, v}} {f : A ⟶ C} {g : B ⟶ C}
    (u : D ⟶ A) (w : D ⟶ B) (h : u ≫ f = w ≫ g) :
    StrictPB.lift u w h ≫ StrictPB.snd f g = w := by
  apply Cat.Hom.ext
  change StrictPB.liftF u w h ⋙ StrictPB.sndF f g = w.toFunctor
  exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

lemma StrictPB.eqToHom_fst {A B C : Cat.{v, v}} {f : A ⟶ C} {g : B ⟶ C}
    {p q : Cat.of (StrictPB f g)} (h : p = q) :
    (eqToHom h : p ⟶ q).fstMap = eqToHom (congrArg StrictPB.fstObj h) := by
  subst h; rfl

lemma StrictPB.eqToHom_snd {A B C : Cat.{v, v}} {f : A ⟶ C} {g : B ⟶ C}
    {p q : Cat.of (StrictPB f g)} (h : p = q) :
    (eqToHom h : p ⟶ q).sndMap = eqToHom (congrArg StrictPB.sndObj h) := by
  subst h; rfl

def StrictPB.isLimit {A B C : Cat.{v, v}} (f : A ⟶ C) (g : B ⟶ C) :
    IsLimit (PullbackCone.mk (StrictPB.fst f g) (StrictPB.snd f g) (StrictPB.condition f g)) :=
  PullbackCone.IsLimit.mk (StrictPB.condition f g)
    (fun s => StrictPB.lift s.fst s.snd s.condition)
    (fun s => StrictPB.lift_fst s.fst s.snd s.condition)
    (fun s => StrictPB.lift_snd s.fst s.snd s.condition)
    (fun s m hm1 hm2 => by
      apply Cat.Hom.ext
      have h1 : m.toFunctor ⋙ StrictPB.fstF f g = s.fst.toFunctor :=
        congrArg Cat.Hom.toFunctor hm1
      have h2 : m.toFunctor ⋙ StrictPB.sndF f g = s.snd.toFunctor :=
        congrArg Cat.Hom.toFunctor hm2
      have hobj : ∀ d : s.pt, m.toFunctor.obj d =
          (StrictPB.liftF s.fst s.snd s.condition).obj d := by
        intro d
        have ha : (m.toFunctor.obj d).fstObj = s.fst.toFunctor.obj d := Functor.congr_obj h1 d
        have hb : (m.toFunctor.obj d).sndObj = s.snd.toFunctor.obj d := Functor.congr_obj h2 d
        cases hm : m.toFunctor.obj d with
        | mk a b eq =>
          rw [hm] at ha hb
          dsimp at ha hb
          subst ha; subst hb; rfl
      change m.toFunctor = StrictPB.liftF s.fst s.snd s.condition
      refine Functor.hext hobj (fun d₁ d₂ k => ?_)
      rw [← conj_eqToHom_iff_heq (m.toFunctor.map k)
        ((StrictPB.liftF s.fst s.snd s.condition).map k) (hobj d₁) (hobj d₂)]
      apply StrictPBHom.ext
      · have hk1 := Functor.congr_hom h1 k
        change (m.toFunctor.map k).fstMap =
          eqToHom (Functor.congr_obj h1 d₁) ≫ s.fst.toFunctor.map k ≫
            eqToHom (Functor.congr_obj h1 d₂).symm at hk1
        change (m.toFunctor.map k).fstMap =
          (eqToHom (hobj d₁)).fstMap ≫ s.fst.toFunctor.map k ≫ (eqToHom (hobj d₂).symm).fstMap
        rw [StrictPB.eqToHom_fst (h := hobj d₁), StrictPB.eqToHom_fst (h := (hobj d₂).symm)]
        exact hk1
      · have hk2 := Functor.congr_hom h2 k
        change (m.toFunctor.map k).sndMap =
          eqToHom (Functor.congr_obj h2 d₁) ≫ s.snd.toFunctor.map k ≫
            eqToHom (Functor.congr_obj h2 d₂).symm at hk2
        change (m.toFunctor.map k).sndMap =
          (eqToHom (hobj d₁)).sndMap ≫ s.snd.toFunctor.map k ≫ (eqToHom (hobj d₂).symm).sndMap
        rw [StrictPB.eqToHom_snd (h := hobj d₁), StrictPB.eqToHom_snd (h := (hobj d₂).symm)]
        exact hk2)

def strictOverPullback {E B : Cat.{v, v}} (F : E ⟶ B) : Over B ⥤ Over E where
  obj A := Over.mk (StrictPB.snd A.hom F)
  map {A₁ A₂} u :=
    Over.homMk
      (StrictPB.lift (StrictPB.fst A₁.hom F ≫ u.left) (StrictPB.snd A₁.hom F)
        (by rw [Category.assoc, Over.w, StrictPB.condition]))
      (StrictPB.lift_snd _ _ _)
  map_id A := by
    apply Over.OverMorphism.ext
    apply (StrictPB.isLimit A.hom F).hom_ext
    rintro (_ | _ | _)
    · change StrictPB.lift _ _ _ ≫ (StrictPB.fst A.hom F ≫ A.hom) =
        𝟙 (Cat.of (StrictPB A.hom F)) ≫ (StrictPB.fst A.hom F ≫ A.hom)
      rw [← Category.assoc, StrictPB.lift_fst, Over.id_left, Category.comp_id, Category.id_comp]
    · change StrictPB.lift _ _ _ ≫ StrictPB.fst A.hom F =
        𝟙 (Cat.of (StrictPB A.hom F)) ≫ StrictPB.fst A.hom F
      rw [StrictPB.lift_fst, Over.id_left, Category.comp_id, Category.id_comp]
    · change StrictPB.lift _ _ _ ≫ StrictPB.snd A.hom F =
        𝟙 (Cat.of (StrictPB A.hom F)) ≫ StrictPB.snd A.hom F
      rw [StrictPB.lift_snd, Category.id_comp]
  map_comp {A₁ A₂ A₃} u₁ u₂ := by
    apply Over.OverMorphism.ext
    apply (StrictPB.isLimit A₃.hom F).hom_ext
    rintro (_ | _ | _)
    · change StrictPB.lift _ _ _ ≫ (StrictPB.fst A₃.hom F ≫ A₃.hom) =
        (StrictPB.lift _ _ _ ≫ StrictPB.lift _ _ _) ≫ (StrictPB.fst A₃.hom F ≫ A₃.hom)
      simp only [Over.comp_left, Category.assoc, StrictPB.lift_fst_assoc]
    · change StrictPB.lift _ _ _ ≫ StrictPB.fst A₃.hom F =
        (StrictPB.lift _ _ _ ≫ StrictPB.lift _ _ _) ≫ StrictPB.fst A₃.hom F
      simp only [Over.comp_left, Category.assoc, StrictPB.lift_fst, StrictPB.lift_fst_assoc]
    · change StrictPB.lift _ _ _ ≫ StrictPB.snd A₃.hom F =
        (StrictPB.lift _ _ _ ≫ StrictPB.lift _ _ _) ≫ StrictPB.snd A₃.hom F
      simp only [Category.assoc, StrictPB.lift_snd]

lemma pullback_naturality_aux {C : Type*} [Category C] [HasPullbacks C]
    {E B : C} (F : E ⟶ B) {A₁ A₂ : Over B} (u : A₁ ⟶ A₂)
    {c₁ : PullbackCone A₁.hom F} {c₂ : PullbackCone A₂.hom F}
    (lim₁ : IsLimit c₁) (lim₂ : IsLimit c₂)
    (m : c₁.pt ⟶ c₂.pt) (hm1 : m ≫ c₂.fst = c₁.fst ≫ u.left) (hm2 : m ≫ c₂.snd = c₁.snd) :
    ((Over.pullback F).map u).left ≫
      (IsLimit.conePointUniqueUpToIso (limit.isLimit (cospan A₂.hom F)) lim₂).hom =
    (IsLimit.conePointUniqueUpToIso (limit.isLimit (cospan A₁.hom F)) lim₁).hom ≫ m := by
  have hL1 : (IsLimit.conePointUniqueUpToIso (limit.isLimit (cospan A₁.hom F)) lim₁).hom ≫ c₁.fst =
      pullback.fst A₁.hom F :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.left
  have hR1 : (IsLimit.conePointUniqueUpToIso (limit.isLimit (cospan A₁.hom F)) lim₁).hom ≫ c₁.snd =
      pullback.snd A₁.hom F :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.right
  have hL2 : (IsLimit.conePointUniqueUpToIso (limit.isLimit (cospan A₂.hom F)) lim₂).hom ≫ c₂.fst =
      pullback.fst A₂.hom F :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.left
  have hR2 : (IsLimit.conePointUniqueUpToIso (limit.isLimit (cospan A₂.hom F)) lim₂).hom ≫ c₂.snd =
      pullback.snd A₂.hom F :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.right
  apply PullbackCone.IsLimit.hom_ext lim₂
  · calc (((Over.pullback F).map u).left ≫
            (IsLimit.conePointUniqueUpToIso (limit.isLimit (cospan A₂.hom F)) lim₂).hom) ≫ c₂.fst
        = ((Over.pullback F).map u).left ≫
            ((IsLimit.conePointUniqueUpToIso (limit.isLimit (cospan A₂.hom F)) lim₂).hom ≫ c₂.fst) :=
          Category.assoc _ _ _
      _ = ((Over.pullback F).map u).left ≫ pullback.fst A₂.hom F := by rw [hL2]
      _ = pullback.fst A₁.hom F ≫ u.left := by simp [Over.pullback]; exact pullback.lift_fst _ _ _
      _ = ((IsLimit.conePointUniqueUpToIso (limit.isLimit (cospan A₁.hom F)) lim₁).hom ≫ c₁.fst) ≫ u.left := by
          rw [hL1]
      _ = (IsLimit.conePointUniqueUpToIso (limit.isLimit (cospan A₁.hom F)) lim₁).hom ≫ (c₁.fst ≫ u.left) :=
          Category.assoc _ _ _
      _ = (IsLimit.conePointUniqueUpToIso (limit.isLimit (cospan A₁.hom F)) lim₁).hom ≫ (m ≫ c₂.fst) := by
          rw [hm1]
      _ = ((IsLimit.conePointUniqueUpToIso (limit.isLimit (cospan A₁.hom F)) lim₁).hom ≫ m) ≫ c₂.fst :=
          (Category.assoc _ _ _).symm
  · calc (((Over.pullback F).map u).left ≫
            (IsLimit.conePointUniqueUpToIso (limit.isLimit (cospan A₂.hom F)) lim₂).hom) ≫ c₂.snd
        = ((Over.pullback F).map u).left ≫
            ((IsLimit.conePointUniqueUpToIso (limit.isLimit (cospan A₂.hom F)) lim₂).hom ≫ c₂.snd) :=
          Category.assoc _ _ _
      _ = ((Over.pullback F).map u).left ≫ pullback.snd A₂.hom F := by rw [hR2]
      _ = pullback.snd A₁.hom F := by simp [Over.pullback]; exact pullback.lift_snd _ _ _
      _ = (IsLimit.conePointUniqueUpToIso (limit.isLimit (cospan A₁.hom F)) lim₁).hom ≫ c₁.snd := hR1.symm
      _ = (IsLimit.conePointUniqueUpToIso (limit.isLimit (cospan A₁.hom F)) lim₁).hom ≫ (m ≫ c₂.snd) := by
          rw [hm2]
      _ = ((IsLimit.conePointUniqueUpToIso (limit.isLimit (cospan A₁.hom F)) lim₁).hom ≫ m) ≫ c₂.snd :=
          (Category.assoc _ _ _).symm

noncomputable def strictOverPullbackIso {E B : Cat.{v, v}} (F : E ⟶ B) :
    Over.pullback F ≅ strictOverPullback F :=
  NatIso.ofComponents
    (fun A =>
      Over.isoMk
        (IsLimit.conePointUniqueUpToIso (limit.isLimit (cospan A.hom F)) (StrictPB.isLimit A.hom F))
        (IsLimit.conePointUniqueUpToIso_hom_comp
          (limit.isLimit (cospan A.hom F)) (StrictPB.isLimit A.hom F) WalkingCospan.right))
    (fun {A₁ A₂} u =>
      Over.OverMorphism.ext
        (pullback_naturality_aux F u
          (StrictPB.isLimit A₁.hom F) (StrictPB.isLimit A₂.hom F)
          ((strictOverPullback F).map u).left (StrictPB.lift_fst _ _ _) (StrictPB.lift_snd _ _ _)))

lemma isExponentiable_of_strictLeftAdjoint {E B : Cat.{v, v}} (F : E ⟶ B)
    (h : (strictOverPullback F).IsLeftAdjoint) : IsExponentiableFunctor F :=
  Functor.isLeftAdjoint_of_iso (strictOverPullbackIso F).symm

/-! ### 2. Small categories One, Two, Three, and C_S -/

inductive OneObj : Type v
  | pt : OneObj

instance : SmallCategory OneObj.{v} where
  Hom _ _ := PUnit.{v + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

abbrev OneCat : Cat.{v, v} := Cat.of OneObj.{v}

inductive TwoObj : Type v
  | f : TwoObj
  | t : TwoObj

inductive TwoHom : TwoObj.{v} → TwoObj.{v} → Type v
  | id (b : TwoObj.{v}) : TwoHom b b
  | e : TwoHom .f .t

def TwoHom.comp : ∀ {a b c : TwoObj.{v}}, TwoHom a b → TwoHom b c → TwoHom a c
  | _, _, _, .id _, g => g
  | _, _, _, f, .id _ => f

instance : SmallCategory TwoObj.{v} where
  Hom := TwoHom
  id := TwoHom.id
  comp := TwoHom.comp
  id_comp := by intro _ _ f; cases f <;> rfl
  comp_id := by intro _ _ f; cases f <;> rfl
  assoc := by intro _ _ _ _ f g k; cases f <;> cases g <;> cases k <;> rfl

abbrev TwoCat : Cat.{v, v} := Cat.of TwoObj.{v}

lemma TwoHom.subsingleton {a b : TwoObj.{v}} (f g : TwoHom a b) : f = g := by
  cases f <;> cases g <;> rfl

lemma TwoHom.no_tf (f : TwoHom.{v} .t .f) : False := by cases f

def i0F : OneObj.{v} ⥤ TwoObj.{v} where
  obj _ := .f
  map _ := TwoHom.id .f

def i1F : OneObj.{v} ⥤ TwoObj.{v} where
  obj _ := .t
  map _ := TwoHom.id .t

def i0Hom : OneCat.{v} ⟶ TwoCat.{v} := Cat.Hom.ofFunctor (C := OneCat) (D := TwoCat) i0F
def i1Hom : OneCat.{v} ⟶ TwoCat.{v} := Cat.Hom.ofFunctor (C := OneCat) (D := TwoCat) i1F

lemma two_hom_eq {A : Cat.{v, v}} (F : A ⟶ TwoCat.{v}) {a₁ a₂ : A} (m : a₁ ⟶ a₂)
    {b₁ b₂ : TwoObj.{v}} (h1 : F.toFunctor.obj a₁ = b₁) (h2 : F.toFunctor.obj a₂ = b₂)
    (t : TwoHom b₁ b₂) :
    F.toFunctor.map m ≫ eqToHom h2 = eqToHom h1 ≫ t :=
  eqToHom_conj_eq (C := TwoCat) h1 h2 (TwoHom.subsingleton _ _)

lemma two_no_tf {A : Cat.{v, v}} (F : A ⟶ TwoCat.{v}) {a₁ a₂ : A} (m : a₁ ⟶ a₂)
    (h1 : F.toFunctor.obj a₁ = .t) (h2 : F.toFunctor.obj a₂ = .f) : False :=
  TwoHom.no_tf (eqToHom h1.symm ≫ F.toFunctor.map m ≫ eqToHom h2)

/-! ### 3. Exponentiability of i0Hom via unit/counit -/

inductive R0Obj (D : Over OneCat.{v}) : Type v
  | some (d : D.left) : R0Obj D
  | top : R0Obj D

def R0Hom (D : Over OneCat.{v}) : R0Obj D → R0Obj D → Type v
  | .some d₁, .some d₂ => d₁ ⟶ d₂
  | .some _, .top => PUnit.{v + 1}
  | .top, .some _ => PEmpty.{v + 1}
  | .top, .top => PUnit.{v + 1}

instance (D : Over OneCat.{v}) : SmallCategory (R0Obj D) where
  Hom := R0Hom D
  id
    | .some d => 𝟙 d
    | .top => PUnit.unit
  comp {x y z} f g := by
    cases x <;> cases y <;> cases z
    · exact f ≫ g
    · exact PUnit.unit
    · exact PEmpty.elim g
    · exact PUnit.unit
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim g
    · exact PUnit.unit
  id_comp := by
    intro x y f
    cases x <;> cases y
    · exact Category.id_comp f
    · rfl
    · exact PEmpty.elim f
    · rfl
  comp_id := by
    intro x y f
    cases x <;> cases y
    · exact Category.comp_id f
    · rfl
    · exact PEmpty.elim f
    · rfl
  assoc := by
    intro w x y z f g h
    cases w <;> cases x <;> cases y <;> cases z
    · exact Category.assoc f g h
    all_goals first | rfl | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h

def R0Proj (D : Over OneCat.{v}) : R0Obj D ⥤ TwoObj.{v} where
  obj
    | .some _ => .f
    | .top => .t
  map {x y} f := by
    cases x <;> cases y
    · exact TwoHom.id .f
    · exact TwoHom.e
    · exact PEmpty.elim f
    · exact TwoHom.id .t
  map_id x := by cases x <;> rfl
  map_comp {x y z} f g := by
    cases x <;> cases y <;> cases z
    all_goals first | rfl | exact PEmpty.elim f | exact PEmpty.elim g

def R0ProjHom (D : Over OneCat.{v}) : Cat.of (R0Obj D) ⟶ TwoCat.{v} :=
  Cat.Hom.ofFunctor (C := Cat.of (R0Obj D)) (D := TwoCat) (R0Proj D)

def R0Map {D₁ D₂ : Over OneCat.{v}} (u : D₁ ⟶ D₂) : R0Obj D₁ ⥤ R0Obj D₂ where
  obj
    | .some d => .some (u.left.toFunctor.obj d)
    | .top => .top
  map {x y} f := by
    cases x <;> cases y
    · exact u.left.toFunctor.map f
    · exact PUnit.unit
    · exact PEmpty.elim f
    · exact PUnit.unit
  map_id x := by cases x <;> [exact u.left.toFunctor.map_id _; rfl]
  map_comp {x y z} f g := by
    cases x <;> cases y <;> cases z
    · exact u.left.toFunctor.map_comp f g
    all_goals first | rfl | exact PEmpty.elim f | exact PEmpty.elim g

def R0Functor : Over OneCat.{v} ⥤ Over TwoCat.{v} where
  obj D := Over.mk (R0ProjHom D)
  map {D₁ D₂} u :=
    Over.homMk (Cat.Hom.ofFunctor (C := Cat.of (R0Obj D₁)) (D := Cat.of (R0Obj D₂)) (R0Map u)) (by
      apply Cat.Hom.ext
      change R0Map u ⋙ R0Proj D₂ = R0Proj D₁
      refine Functor.hext (fun x => by cases x <;> rfl) (fun x y f => ?_)
      cases x <;> cases y
      all_goals first | rfl | exact PEmpty.elim f)
  map_id D := by
    apply Over.OverMorphism.ext; apply Cat.Hom.ext
    refine Functor.hext (fun x => by cases x <;> rfl) (fun x y f => ?_)
    cases x <;> cases y
    all_goals first | rfl | exact PEmpty.elim f
  map_comp u₁ u₂ := by
    apply Over.OverMorphism.ext; apply Cat.Hom.ext
    refine Functor.hext (fun x => by cases x <;> rfl) (fun x y f => ?_)
    cases x <;> cases y
    all_goals first | rfl | exact PEmpty.elim f

def R0UnitObjAux (A : Over TwoCat.{v}) (a : A.left) :
    ∀ (b : TwoObj.{v}), A.hom.toFunctor.obj a = b → R0Obj ((strictOverPullback i0Hom).obj A)
  | .f, h => R0Obj.some ⟨a, .pt, h⟩
  | .t, _ => R0Obj.top

def R0UnitObj (A : Over TwoCat.{v}) (a : A.left) : R0Obj ((strictOverPullback i0Hom).obj A) :=
  R0UnitObjAux A a (A.hom.toFunctor.obj a) rfl

def R0UnitMapAux (A : Over TwoCat.{v}) {a₁ a₂ : A.left} (m : a₁ ⟶ a₂) :
    ∀ {b₁ b₂ : TwoObj.{v}} (h1 : A.hom.toFunctor.obj a₁ = b₁) (h2 : A.hom.toFunctor.obj a₂ = b₂),
      R0UnitObjAux A a₁ b₁ h1 ⟶ R0UnitObjAux A a₂ b₂ h2
  | .f, .f, h1, h2 => ⟨m, PUnit.unit, two_hom_eq A.hom m h1 h2 (TwoHom.id .f)⟩
  | .f, .t, _, _ => PUnit.unit
  | .t, .f, h1, h2 => False.elim (two_no_tf A.hom m h1 h2)
  | .t, .t, _, _ => PUnit.unit

def R0UnitF (A : Over TwoCat.{v}) : A.left ⥤ R0Obj ((strictOverPullback i0Hom).obj A) where
  obj := R0UnitObj A
  map m := R0UnitMapAux A m rfl rfl
  map_id a := by
    have aux : ∀ (b : TwoObj.{v}) (h : A.hom.toFunctor.obj a = b),
        R0UnitMapAux A (𝟙 a) h h = 𝟙 (R0UnitObjAux A a b h) := by
      intro b h; cases b <;> rfl
    exact aux _ rfl
  map_comp {a₁ a₂ a₃} m₁ m₂ := by
    have aux : ∀ {b₁ b₂ b₃ : TwoObj.{v}} (h1 : A.hom.toFunctor.obj a₁ = b₁)
        (h2 : A.hom.toFunctor.obj a₂ = b₂) (h3 : A.hom.toFunctor.obj a₃ = b₃),
        R0UnitMapAux A (m₁ ≫ m₂) h1 h3 = R0UnitMapAux A m₁ h1 h2 ≫ R0UnitMapAux A m₂ h2 h3 := by
      intro b₁ b₂ b₃ h1 h2 h3
      cases b₁ <;> cases b₂ <;> cases b₃
      · rfl
      · rfl
      · exact False.elim (two_no_tf A.hom m₂ h2 h3)
      · rfl
      · exact False.elim (two_no_tf A.hom m₁ h1 h2)
      · exact False.elim (two_no_tf A.hom m₁ h1 h2)
      · exact False.elim (two_no_tf A.hom m₂ h2 h3)
      · rfl
    exact aux rfl rfl rfl

def R0Unit : 𝟭 (Over TwoCat.{v}) ⟶ strictOverPullback i0Hom.{v} ⋙ R0Functor.{v} where
  app A := Over.homMk (Cat.Hom.ofFunctor (D := Cat.of (R0Obj _)) (R0UnitF A)) (by
    apply Cat.Hom.ext
    change R0UnitF A ⋙ R0Proj _ = A.hom.toFunctor
    have hobj : ∀ a : A.left, (R0Proj _).obj (R0UnitObj A a) = A.hom.toFunctor.obj a := by
      intro a
      have aux : ∀ (b : TwoObj.{v}) (h : A.hom.toFunctor.obj a = b),
          (R0Proj _).obj (R0UnitObjAux A a b h) = b := by intro b h; cases b <;> rfl
      exact aux _ rfl
    refine Functor.hext hobj (fun a₁ a₂ m => ?_)
    dsimp [R0UnitF]
    rw [← conj_eqToHom_iff_heq _ _ (hobj a₁) (hobj a₂)]
    exact TwoHom.subsingleton _ _)
  naturality {A₁ A₂} u := by
    apply Over.OverMorphism.ext; apply Cat.Hom.ext
    have hw : u.left.toFunctor ⋙ A₂.hom.toFunctor = A₁.hom.toFunctor :=
      congrArg Cat.Hom.toFunctor (Over.w u)
    have hobjAux : ∀ (a : A₁.left) (b : TwoObj.{v})
        (h2 : A₂.hom.toFunctor.obj (u.left.toFunctor.obj a) = b)
        (h1 : A₁.hom.toFunctor.obj a = b),
        R0UnitObjAux A₂ (u.left.toFunctor.obj a) b h2 =
          (R0Map ((strictOverPullback i0Hom).map u)).obj (R0UnitObjAux A₁ a b h1) := by
      intro a b h2 h1; cases b <;> rfl
    have hobj : ∀ a : A₁.left,
        R0UnitObj A₂ (u.left.toFunctor.obj a) =
          (R0Map ((strictOverPullback i0Hom).map u)).obj (R0UnitObj A₁ a) := by
      intro a
      have hsub : ∀ {b₁ b₂ : TwoObj.{v}} (h1 : A₁.hom.toFunctor.obj a = b₁)
          (h2 : A₂.hom.toFunctor.obj (u.left.toFunctor.obj a) = b₂), b₂ = b₁ →
          R0UnitObjAux A₂ (u.left.toFunctor.obj a) b₂ h2 =
            (R0Map ((strictOverPullback i0Hom).map u)).obj (R0UnitObjAux A₁ a b₁ h1) := by
        intro b₁ b₂ h1 h2 heq; subst heq; exact hobjAux a b₂ h2 h1
      exact hsub rfl rfl (Functor.congr_obj hw a)
    refine Functor.hext hobj (fun a₁ a₂ m => ?_)
    have hmapAux : ∀ {b11 b12 b21 b22 : TwoObj.{v}}
        (h11 : A₁.hom.toFunctor.obj a₁ = b11) (h12 : A₁.hom.toFunctor.obj a₂ = b12)
        (h21 : A₂.hom.toFunctor.obj (u.left.toFunctor.obj a₁) = b21)
        (h22 : A₂.hom.toFunctor.obj (u.left.toFunctor.obj a₂) = b22),
        b21 = b11 → b22 = b12 →
        HEq (R0UnitMapAux A₂ (u.left.toFunctor.map m) h21 h22)
          ((R0Map ((strictOverPullback i0Hom).map u)).map (R0UnitMapAux A₁ m h11 h12)) := by
      intro b11 b12 b21 b22 h11 h12 h21 h22 e1 e2
      subst e1; subst e2
      cases b21 <;> cases b22
      · exact heq_of_eq (StrictPBHom.ext rfl rfl)
      · exact HEq.rfl
      · exact False.elim (two_no_tf A₁.hom m h11 h12)
      · exact HEq.rfl
    exact hmapAux rfl rfl rfl rfl (Functor.congr_obj hw a₁) (Functor.congr_obj hw a₂)

def R0CounitObj (D : Over OneCat.{v}) (p : StrictPB (R0ProjHom D) i0Hom) : D.left :=
  match p.fstObj, p.eq with
  | .some d, _ => d

def R0CounitMap (D : Over OneCat.{v}) {p q : StrictPB (R0ProjHom D) i0Hom}
    (m : p ⟶ q) : R0CounitObj D p ⟶ R0CounitObj D q := by
  cases p with | mk x u₁ eq₁ =>
  cases q with | mk y u₂ eq₂ =>
  cases x with
  | top => cases eq₁
  | some d₁ =>
    cases y with
    | top => cases eq₂
    | some d₂ => exact m.fstMap

def R0CounitF (D : Over OneCat.{v}) : StrictPB (R0ProjHom D) i0Hom ⥤ D.left where
  obj := R0CounitObj D
  map := R0CounitMap D
  map_id p := by cases p with | mk x _ eq => cases x with | top => cases eq | some _ => rfl
  map_comp {p q r} m₁ m₂ := by
    cases p with | mk x _ eq₁ =>
    cases q with | mk y _ eq₂ =>
    cases r with | mk z _ eq₃ =>
    cases x with | top => cases eq₁ | some _ =>
    cases y with | top => cases eq₂ | some _ =>
    cases z with | top => cases eq₃ | some _ => rfl

def R0Counit : R0Functor.{v} ⋙ strictOverPullback i0Hom.{v} ⟶ 𝟭 (Over OneCat.{v}) where
  app D := Over.homMk (Cat.Hom.ofFunctor (C := Cat.of (StrictPB (R0ProjHom D) i0Hom)) (R0CounitF D)) (by
    apply Cat.Hom.ext
    change R0CounitF D ⋙ D.hom.toFunctor = StrictPB.sndF (R0ProjHom D) i0Hom
    refine Functor.hext (fun p => by
      change D.hom.toFunctor.obj (R0CounitObj D p) = p.sndObj
      cases D.hom.toFunctor.obj (R0CounitObj D p); cases p.sndObj; rfl) (fun _ _ _ => HEq.rfl))
  naturality {D₁ D₂} u := by
    apply Over.OverMorphism.ext; apply Cat.Hom.ext
    have hcond : (StrictPB.fst (R0ProjHom D₁) i0Hom ≫
        Cat.Hom.ofFunctor (C := Cat.of (R0Obj D₁)) (D := Cat.of (R0Obj D₂)) (R0Map u)) ≫
        R0ProjHom D₂ = StrictPB.snd (R0ProjHom D₁) i0Hom ≫ i0Hom := by
      have hw : Cat.Hom.ofFunctor (C := Cat.of (R0Obj D₁)) (D := Cat.of (R0Obj D₂)) (R0Map u) ≫
          R0ProjHom D₂ = R0ProjHom D₁ := Over.w (R0Functor.map u)
      rw [Category.assoc, hw, StrictPB.condition]
    change StrictPB.liftF (StrictPB.fst (R0ProjHom D₁) i0Hom ≫
        Cat.Hom.ofFunctor (C := Cat.of (R0Obj D₁)) (D := Cat.of (R0Obj D₂)) (R0Map u))
        (StrictPB.snd (R0ProjHom D₁) i0Hom) hcond ⋙ R0CounitF D₂ =
      R0CounitF D₁ ⋙ u.left.toFunctor
    have hobj : ∀ p : StrictPB (R0ProjHom D₁) i0Hom,
        R0CounitObj D₂ ((StrictPB.liftF (StrictPB.fst (R0ProjHom D₁) i0Hom ≫
          Cat.Hom.ofFunctor (C := Cat.of (R0Obj D₁)) (D := Cat.of (R0Obj D₂)) (R0Map u))
          (StrictPB.snd (R0ProjHom D₁) i0Hom) hcond).obj p) =
          u.left.toFunctor.obj (R0CounitObj D₁ p) := by
      intro p; cases p with | mk x _ eq => cases x with | top => cases eq | some _ => rfl
    refine Functor.hext hobj (fun p q m => ?_)
    cases p with | mk x _ eq₁ =>
    cases q with | mk y _ eq₂ =>
    cases x with | top => cases eq₁ | some _ =>
    cases y with | top => cases eq₂ | some _ => rfl

def i0Adj : strictOverPullback i0Hom.{v} ⊣ R0Functor.{v} :=
  Adjunction.mkOfUnitCounit
    { unit := R0Unit
      counit := R0Counit
      left_triangle := by
        ext A : 2
        apply Over.OverMorphism.ext; apply Cat.Hom.ext
        have hcond : (StrictPB.fst A.hom i0Hom ≫
            Cat.Hom.ofFunctor (D := Cat.of (R0Obj _)) (R0UnitF A)) ≫
            R0ProjHom ((strictOverPullback i0Hom).obj A) = StrictPB.snd A.hom i0Hom ≫ i0Hom := by
          have hw : Cat.Hom.ofFunctor (D := Cat.of (R0Obj _)) (R0UnitF A) ≫
              R0ProjHom ((strictOverPullback i0Hom).obj A) = A.hom := Over.w (R0Unit.app A)
          rw [Category.assoc, hw, StrictPB.condition]
        dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
          Functor.whiskerLeft_app, NatTrans.id_app, Functor.comp_obj, Functor.id_obj,
          strictOverPullback, R0Functor, R0Unit, R0Counit, Over.comp_left, Over.id_left,
          Over.homMk_left, Category.id_comp, Category.comp_id]
        change StrictPB.liftF (StrictPB.fst A.hom i0Hom ≫
            Cat.Hom.ofFunctor (D := Cat.of (R0Obj _)) (R0UnitF A))
            (StrictPB.snd A.hom i0Hom) hcond ⋙
            R0CounitF ((strictOverPullback i0Hom).obj A) = 𝟭 _
        have hobj : ∀ p : StrictPB A.hom i0Hom,
            R0CounitObj ((strictOverPullback i0Hom).obj A)
              ((StrictPB.liftF (StrictPB.fst A.hom i0Hom ≫
                Cat.Hom.ofFunctor (D := Cat.of (R0Obj _)) (R0UnitF A))
                (StrictPB.snd A.hom i0Hom) hcond).obj p) = p := by
          intro p
          cases p with | mk a u eq =>
          cases u
          have aux : ∀ (b : TwoObj.{v}) (h : A.hom.toFunctor.obj a = b) (e : b = .f),
              R0CounitObj ((strictOverPullback i0Hom).obj A)
                ⟨R0UnitObjAux A a b h, .pt, by cases b <;> [rfl; cases e]⟩ = ⟨a, .pt, h.trans e⟩ := by
            intro b h e; subst e; rfl
          exact aux _ rfl eq
        refine Functor.hext hobj (fun p q m => ?_)
        cases p with | mk a₁ u₁ eq₁ =>
        cases q with | mk a₂ u₂ eq₂ =>
        cases u₁; cases u₂
        have aux : ∀ {b₁ b₂ : TwoObj.{v}} (h1 : A.hom.toFunctor.obj a₁ = b₁)
            (h2 : A.hom.toFunctor.obj a₂ = b₂) (e1 : b₁ = .f) (e2 : b₂ = .f)
            (fm : a₁ ⟶ a₂) (cm : _),
            HEq (R0CounitMap ((strictOverPullback i0Hom).obj A)
              (p := ⟨R0UnitObjAux A a₁ b₁ h1, OneObj.pt, by cases b₁ <;> [rfl; cases e1]⟩)
              (q := ⟨R0UnitObjAux A a₂ b₂ h2, OneObj.pt, by cases b₂ <;> [rfl; cases e2]⟩)
              ⟨R0UnitMapAux A fm h1 h2, PUnit.unit, by subst e1; subst e2; exact TwoHom.subsingleton _ _⟩)
              (⟨fm, PUnit.unit, cm⟩ : StrictPBHom (f := A.hom) (g := i0Hom)
                ⟨a₁, OneObj.pt, h1.trans e1⟩ ⟨a₂, OneObj.pt, h2.trans e2⟩) := by
          intro b₁ b₂ h1 h2 e1 e2 fm cm
          subst e1; subst e2
          exact heq_of_eq (StrictPBHom.ext rfl rfl)
        rcases m with ⟨fm, sm, cm⟩; change PUnit at sm; cases sm; exact aux rfl rfl eq₁ eq₂ fm cm
      right_triangle := by
        ext D : 2
        apply Over.OverMorphism.ext; apply Cat.Hom.ext
        change (R0UnitF (R0Functor.obj D) ⋙ 𝟭 _) ⋙ R0Map (R0Counit.app D) = 𝟭 _
        have hobj : ∀ x : R0Obj D,
            (R0Map (R0Counit.app D)).obj (R0UnitObj (R0Functor.obj D) x) = x := by
          intro x; cases x <;> rfl
        refine Functor.hext hobj (fun x y f => ?_)
        cases x <;> cases y
        · rfl
        · rfl
        · exact PEmpty.elim f
        · rfl }

lemma i0_isExponentiable : IsExponentiableFunctor i0Hom.{v} :=
  isExponentiable_of_strictLeftAdjoint i0Hom.{v} ⟨R0Functor.{v}, ⟨i0Adj⟩⟩

/-! ### 4. Exponentiability of i1Hom via unit/counit (dual of R0) -/

inductive R1Obj (D : Over OneCat.{v}) : Type v
  | bot : R1Obj D
  | some (d : D.left) : R1Obj D

def R1Hom (D : Over OneCat.{v}) : R1Obj D → R1Obj D → Type v
  | .bot, .bot => PUnit.{v + 1}
  | .bot, .some _ => PUnit.{v + 1}
  | .some _, .bot => PEmpty.{v + 1}
  | .some d₁, .some d₂ => d₁ ⟶ d₂

instance (D : Over OneCat.{v}) : SmallCategory (R1Obj D) where
  Hom := R1Hom D
  id
    | .bot => PUnit.unit
    | .some d => 𝟙 d
  comp {x y z} f g := by
    cases x <;> cases y <;> cases z
    · exact PUnit.unit
    · exact PUnit.unit
    · exact PEmpty.elim g
    · exact PUnit.unit
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim g
    · exact f ≫ g
  id_comp := by
    intro x y f
    cases x <;> cases y
    · rfl
    · rfl
    · exact PEmpty.elim f
    · exact Category.id_comp f
  comp_id := by
    intro x y f
    cases x <;> cases y
    · rfl
    · rfl
    · exact PEmpty.elim f
    · exact Category.comp_id f
  assoc := by
    intro w x y z f g h
    cases w <;> cases x <;> cases y <;> cases z
    all_goals first | exact Category.assoc f g h | rfl | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h

def R1Proj (D : Over OneCat.{v}) : R1Obj D ⥤ TwoObj.{v} where
  obj
    | .bot => .f
    | .some _ => .t
  map {x y} f := by
    cases x <;> cases y
    · exact TwoHom.id .f
    · exact TwoHom.e
    · exact PEmpty.elim f
    · exact TwoHom.id .t
  map_id x := by cases x <;> rfl
  map_comp {x y z} f g := by
    cases x <;> cases y <;> cases z
    all_goals first | rfl | exact PEmpty.elim f | exact PEmpty.elim g

def R1ProjHom (D : Over OneCat.{v}) : Cat.of (R1Obj D) ⟶ TwoCat.{v} :=
  Cat.Hom.ofFunctor (C := Cat.of (R1Obj D)) (D := TwoCat) (R1Proj D)

def R1Map {D₁ D₂ : Over OneCat.{v}} (u : D₁ ⟶ D₂) : R1Obj D₁ ⥤ R1Obj D₂ where
  obj
    | .bot => .bot
    | .some d => .some (u.left.toFunctor.obj d)
  map {x y} f := by
    cases x <;> cases y
    · exact PUnit.unit
    · exact PUnit.unit
    · exact PEmpty.elim f
    · exact u.left.toFunctor.map f
  map_id x := by cases x <;> [rfl; exact u.left.toFunctor.map_id _]
  map_comp {x y z} f g := by
    cases x <;> cases y <;> cases z
    all_goals first | exact u.left.toFunctor.map_comp f g | rfl | exact PEmpty.elim f

def R1Functor : Over OneCat.{v} ⥤ Over TwoCat.{v} where
  obj D := Over.mk (R1ProjHom D)
  map {D₁ D₂} u :=
    Over.homMk (Cat.Hom.ofFunctor (C := Cat.of (R1Obj D₁)) (D := Cat.of (R1Obj D₂)) (R1Map u)) (by
      apply Cat.Hom.ext
      change R1Map u ⋙ R1Proj D₂ = R1Proj D₁
      refine Functor.hext (fun x => by cases x <;> rfl) (fun x y f => ?_)
      cases x <;> cases y
      all_goals first | rfl | exact PEmpty.elim f)
  map_id D := by
    apply Over.OverMorphism.ext; apply Cat.Hom.ext
    refine Functor.hext (fun x => by cases x <;> rfl) (fun x y f => ?_)
    cases x <;> cases y
    all_goals first | rfl | exact PEmpty.elim f
  map_comp u₁ u₂ := by
    apply Over.OverMorphism.ext; apply Cat.Hom.ext
    refine Functor.hext (fun x => by cases x <;> rfl) (fun x y f => ?_)
    cases x <;> cases y
    all_goals first | rfl | exact PEmpty.elim f

def R1UnitObjAux (A : Over TwoCat.{v}) (a : A.left) :
    ∀ (b : TwoObj.{v}), A.hom.toFunctor.obj a = b → R1Obj ((strictOverPullback i1Hom).obj A)
  | .f, _ => R1Obj.bot
  | .t, h => R1Obj.some ⟨a, .pt, h⟩

def R1UnitObj (A : Over TwoCat.{v}) (a : A.left) : R1Obj ((strictOverPullback i1Hom).obj A) :=
  R1UnitObjAux A a (A.hom.toFunctor.obj a) rfl

def R1UnitMapAux (A : Over TwoCat.{v}) {a₁ a₂ : A.left} (m : a₁ ⟶ a₂) :
    ∀ {b₁ b₂ : TwoObj.{v}} (h1 : A.hom.toFunctor.obj a₁ = b₁) (h2 : A.hom.toFunctor.obj a₂ = b₂),
      R1UnitObjAux A a₁ b₁ h1 ⟶ R1UnitObjAux A a₂ b₂ h2
  | .f, .f, _, _ => PUnit.unit
  | .f, .t, _, _ => PUnit.unit
  | .t, .f, h1, h2 => False.elim (two_no_tf A.hom m h1 h2)
  | .t, .t, h1, h2 => ⟨m, PUnit.unit, two_hom_eq A.hom m h1 h2 (TwoHom.id .t)⟩

def R1UnitF (A : Over TwoCat.{v}) : A.left ⥤ R1Obj ((strictOverPullback i1Hom).obj A) where
  obj := R1UnitObj A
  map m := R1UnitMapAux A m rfl rfl
  map_id a := by
    have aux : ∀ (b : TwoObj.{v}) (h : A.hom.toFunctor.obj a = b),
        R1UnitMapAux A (𝟙 a) h h = 𝟙 (R1UnitObjAux A a b h) := by
      intro b h; cases b <;> rfl
    exact aux _ rfl
  map_comp {a₁ a₂ a₃} m₁ m₂ := by
    have aux : ∀ {b₁ b₂ b₃ : TwoObj.{v}} (h1 : A.hom.toFunctor.obj a₁ = b₁)
        (h2 : A.hom.toFunctor.obj a₂ = b₂) (h3 : A.hom.toFunctor.obj a₃ = b₃),
        R1UnitMapAux A (m₁ ≫ m₂) h1 h3 = R1UnitMapAux A m₁ h1 h2 ≫ R1UnitMapAux A m₂ h2 h3 := by
      intro b₁ b₂ b₃ h1 h2 h3
      cases b₁ <;> cases b₂ <;> cases b₃
      · rfl
      · rfl
      · exact False.elim (two_no_tf A.hom m₂ h2 h3)
      · rfl
      · exact False.elim (two_no_tf A.hom m₁ h1 h2)
      · exact False.elim (two_no_tf A.hom m₁ h1 h2)
      · exact False.elim (two_no_tf A.hom m₂ h2 h3)
      · rfl
    exact aux rfl rfl rfl

def R1Unit : 𝟭 (Over TwoCat.{v}) ⟶ strictOverPullback i1Hom.{v} ⋙ R1Functor.{v} where
  app A := Over.homMk (Cat.Hom.ofFunctor (D := Cat.of (R1Obj _)) (R1UnitF A)) (by
    apply Cat.Hom.ext
    change R1UnitF A ⋙ R1Proj _ = A.hom.toFunctor
    have hobj : ∀ a : A.left, (R1Proj _).obj (R1UnitObj A a) = A.hom.toFunctor.obj a := by
      intro a
      have aux : ∀ (b : TwoObj.{v}) (h : A.hom.toFunctor.obj a = b),
          (R1Proj _).obj (R1UnitObjAux A a b h) = b := by intro b h; cases b <;> rfl
      exact aux _ rfl
    refine Functor.hext hobj (fun a₁ a₂ m => ?_)
    dsimp [R1UnitF]
    rw [← conj_eqToHom_iff_heq _ _ (hobj a₁) (hobj a₂)]
    exact TwoHom.subsingleton _ _)
  naturality {A₁ A₂} u := by
    apply Over.OverMorphism.ext; apply Cat.Hom.ext
    have hw : u.left.toFunctor ⋙ A₂.hom.toFunctor = A₁.hom.toFunctor :=
      congrArg Cat.Hom.toFunctor (Over.w u)
    have hobjAux : ∀ (a : A₁.left) (b : TwoObj.{v})
        (h2 : A₂.hom.toFunctor.obj (u.left.toFunctor.obj a) = b)
        (h1 : A₁.hom.toFunctor.obj a = b),
        R1UnitObjAux A₂ (u.left.toFunctor.obj a) b h2 =
          (R1Map ((strictOverPullback i1Hom).map u)).obj (R1UnitObjAux A₁ a b h1) := by
      intro a b h2 h1; cases b <;> rfl
    have hobj : ∀ a : A₁.left,
        R1UnitObj A₂ (u.left.toFunctor.obj a) =
          (R1Map ((strictOverPullback i1Hom).map u)).obj (R1UnitObj A₁ a) := by
      intro a
      have hsub : ∀ {b₁ b₂ : TwoObj.{v}} (h1 : A₁.hom.toFunctor.obj a = b₁)
          (h2 : A₂.hom.toFunctor.obj (u.left.toFunctor.obj a) = b₂), b₂ = b₁ →
          R1UnitObjAux A₂ (u.left.toFunctor.obj a) b₂ h2 =
            (R1Map ((strictOverPullback i1Hom).map u)).obj (R1UnitObjAux A₁ a b₁ h1) := by
        intro b₁ b₂ h1 h2 heq; subst heq; exact hobjAux a b₂ h2 h1
      exact hsub rfl rfl (Functor.congr_obj hw a)
    refine Functor.hext hobj (fun a₁ a₂ m => ?_)
    have hmapAux : ∀ {b11 b12 b21 b22 : TwoObj.{v}}
        (h11 : A₁.hom.toFunctor.obj a₁ = b11) (h12 : A₁.hom.toFunctor.obj a₂ = b12)
        (h21 : A₂.hom.toFunctor.obj (u.left.toFunctor.obj a₁) = b21)
        (h22 : A₂.hom.toFunctor.obj (u.left.toFunctor.obj a₂) = b22),
        b21 = b11 → b22 = b12 →
        HEq (R1UnitMapAux A₂ (u.left.toFunctor.map m) h21 h22)
          ((R1Map ((strictOverPullback i1Hom).map u)).map (R1UnitMapAux A₁ m h11 h12)) := by
      intro b11 b12 b21 b22 h11 h12 h21 h22 e1 e2
      subst e1; subst e2
      cases b21 <;> cases b22
      · exact HEq.rfl
      · exact HEq.rfl
      · exact False.elim (two_no_tf A₁.hom m h11 h12)
      · exact heq_of_eq (StrictPBHom.ext rfl rfl)
    exact hmapAux rfl rfl rfl rfl (Functor.congr_obj hw a₁) (Functor.congr_obj hw a₂)

def R1CounitObj (D : Over OneCat.{v}) (p : StrictPB (R1ProjHom D) i1Hom) : D.left :=
  match p.fstObj, p.eq with
  | .some d, _ => d

def R1CounitMap (D : Over OneCat.{v}) {p q : StrictPB (R1ProjHom D) i1Hom}
    (m : p ⟶ q) : R1CounitObj D p ⟶ R1CounitObj D q := by
  cases p with | mk x u₁ eq₁ =>
  cases q with | mk y u₂ eq₂ =>
  cases x with
  | bot => cases eq₁
  | some d₁ =>
    cases y with
    | bot => cases eq₂
    | some d₂ => exact m.fstMap

def R1CounitF (D : Over OneCat.{v}) : StrictPB (R1ProjHom D) i1Hom ⥤ D.left where
  obj := R1CounitObj D
  map := R1CounitMap D
  map_id p := by cases p with | mk x _ eq => cases x with | bot => cases eq | some _ => rfl
  map_comp {p q r} m₁ m₂ := by
    cases p with | mk x _ eq₁ =>
    cases q with | mk y _ eq₂ =>
    cases r with | mk z _ eq₃ =>
    cases x with | bot => cases eq₁ | some _ =>
    cases y with | bot => cases eq₂ | some _ =>
    cases z with | bot => cases eq₃ | some _ => rfl

def R1Counit : R1Functor.{v} ⋙ strictOverPullback i1Hom.{v} ⟶ 𝟭 (Over OneCat.{v}) where
  app D := Over.homMk (Cat.Hom.ofFunctor (C := Cat.of (StrictPB (R1ProjHom D) i1Hom)) (R1CounitF D)) (by
    apply Cat.Hom.ext
    change R1CounitF D ⋙ D.hom.toFunctor = StrictPB.sndF (R1ProjHom D) i1Hom
    refine Functor.hext (fun p => by
      change D.hom.toFunctor.obj (R1CounitObj D p) = p.sndObj
      cases D.hom.toFunctor.obj (R1CounitObj D p); cases p.sndObj; rfl) (fun _ _ _ => HEq.rfl))
  naturality {D₁ D₂} u := by
    apply Over.OverMorphism.ext; apply Cat.Hom.ext
    have hcond : (StrictPB.fst (R1ProjHom D₁) i1Hom ≫
        Cat.Hom.ofFunctor (C := Cat.of (R1Obj D₁)) (D := Cat.of (R1Obj D₂)) (R1Map u)) ≫
        R1ProjHom D₂ = StrictPB.snd (R1ProjHom D₁) i1Hom ≫ i1Hom := by
      have hw : Cat.Hom.ofFunctor (C := Cat.of (R1Obj D₁)) (D := Cat.of (R1Obj D₂)) (R1Map u) ≫
          R1ProjHom D₂ = R1ProjHom D₁ := Over.w (R1Functor.map u)
      rw [Category.assoc, hw, StrictPB.condition]
    change StrictPB.liftF (StrictPB.fst (R1ProjHom D₁) i1Hom ≫
        Cat.Hom.ofFunctor (C := Cat.of (R1Obj D₁)) (D := Cat.of (R1Obj D₂)) (R1Map u))
        (StrictPB.snd (R1ProjHom D₁) i1Hom) hcond ⋙ R1CounitF D₂ =
      R1CounitF D₁ ⋙ u.left.toFunctor
    have hobj : ∀ p : StrictPB (R1ProjHom D₁) i1Hom,
        R1CounitObj D₂ ((StrictPB.liftF (StrictPB.fst (R1ProjHom D₁) i1Hom ≫
          Cat.Hom.ofFunctor (C := Cat.of (R1Obj D₁)) (D := Cat.of (R1Obj D₂)) (R1Map u))
          (StrictPB.snd (R1ProjHom D₁) i1Hom) hcond).obj p) =
          u.left.toFunctor.obj (R1CounitObj D₁ p) := by
      intro p; cases p with | mk x _ eq => cases x with | bot => cases eq | some _ => rfl
    refine Functor.hext hobj (fun p q m => ?_)
    cases p with | mk x _ eq₁ =>
    cases q with | mk y _ eq₂ =>
    cases x with | bot => cases eq₁ | some _ =>
    cases y with | bot => cases eq₂ | some _ => rfl

def i1Adj : strictOverPullback i1Hom.{v} ⊣ R1Functor.{v} :=
  Adjunction.mkOfUnitCounit
    { unit := R1Unit
      counit := R1Counit
      left_triangle := by
        ext A : 2
        apply Over.OverMorphism.ext; apply Cat.Hom.ext
        have hcond : (StrictPB.fst A.hom i1Hom ≫
            Cat.Hom.ofFunctor (D := Cat.of (R1Obj _)) (R1UnitF A)) ≫
            R1ProjHom ((strictOverPullback i1Hom).obj A) = StrictPB.snd A.hom i1Hom ≫ i1Hom := by
          have hw : Cat.Hom.ofFunctor (D := Cat.of (R1Obj _)) (R1UnitF A) ≫
              R1ProjHom ((strictOverPullback i1Hom).obj A) = A.hom := Over.w (R1Unit.app A)
          rw [Category.assoc, hw, StrictPB.condition]
        dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
          Functor.whiskerLeft_app, NatTrans.id_app, Functor.comp_obj, Functor.id_obj,
          strictOverPullback, R1Functor, R1Unit, R1Counit, Over.comp_left, Over.id_left,
          Over.homMk_left, Category.id_comp, Category.comp_id]
        change StrictPB.liftF (StrictPB.fst A.hom i1Hom ≫
            Cat.Hom.ofFunctor (D := Cat.of (R1Obj _)) (R1UnitF A))
            (StrictPB.snd A.hom i1Hom) hcond ⋙
            R1CounitF ((strictOverPullback i1Hom).obj A) = 𝟭 _
        have hobj : ∀ p : StrictPB A.hom i1Hom,
            R1CounitObj ((strictOverPullback i1Hom).obj A)
              ((StrictPB.liftF (StrictPB.fst A.hom i1Hom ≫
                Cat.Hom.ofFunctor (D := Cat.of (R1Obj _)) (R1UnitF A))
                (StrictPB.snd A.hom i1Hom) hcond).obj p) = p := by
          intro p
          cases p with | mk a u eq =>
          cases u
          have aux : ∀ (b : TwoObj.{v}) (h : A.hom.toFunctor.obj a = b) (e : b = .t),
              R1CounitObj ((strictOverPullback i1Hom).obj A)
                ⟨R1UnitObjAux A a b h, .pt, by cases b <;> [cases e; rfl]⟩ = ⟨a, .pt, h.trans e⟩ := by
            intro b h e; subst e; rfl
          exact aux _ rfl eq
        refine Functor.hext hobj (fun p q m => ?_)
        cases p with | mk a₁ u₁ eq₁ =>
        cases q with | mk a₂ u₂ eq₂ =>
        cases u₁; cases u₂
        have aux : ∀ {b₁ b₂ : TwoObj.{v}} (h1 : A.hom.toFunctor.obj a₁ = b₁)
            (h2 : A.hom.toFunctor.obj a₂ = b₂) (e1 : b₁ = .t) (e2 : b₂ = .t)
            (fm : a₁ ⟶ a₂) (cm : _),
            HEq (R1CounitMap ((strictOverPullback i1Hom).obj A)
              (p := ⟨R1UnitObjAux A a₁ b₁ h1, OneObj.pt, by cases b₁ <;> [cases e1; rfl]⟩)
              (q := ⟨R1UnitObjAux A a₂ b₂ h2, OneObj.pt, by cases b₂ <;> [cases e2; rfl]⟩)
              ⟨R1UnitMapAux A fm h1 h2, PUnit.unit, by subst e1; subst e2; exact TwoHom.subsingleton _ _⟩)
              (⟨fm, PUnit.unit, cm⟩ : StrictPBHom (f := A.hom) (g := i1Hom)
                ⟨a₁, OneObj.pt, h1.trans e1⟩ ⟨a₂, OneObj.pt, h2.trans e2⟩) := by
          intro b₁ b₂ h1 h2 e1 e2 fm cm
          subst e1; subst e2
          exact heq_of_eq (StrictPBHom.ext rfl rfl)
        rcases m with ⟨fm, sm, cm⟩; change PUnit at sm; cases sm; exact aux rfl rfl eq₁ eq₂ fm cm
      right_triangle := by
        ext D : 2
        apply Over.OverMorphism.ext; apply Cat.Hom.ext
        change (R1UnitF (R1Functor.obj D) ⋙ 𝟭 _) ⋙ R1Map (R1Counit.app D) = 𝟭 _
        have hobj : ∀ x : R1Obj D,
            (R1Map (R1Counit.app D)).obj (R1UnitObj (R1Functor.obj D) x) = x := by
          intro x; cases x <;> rfl
        refine Functor.hext hobj (fun x y f => ?_)
        cases x <;> cases y
        · rfl
        · rfl
        · exact PEmpty.elim f
        · rfl }

lemma i1_isExponentiable : IsExponentiableFunctor i1Hom.{v} :=
  isExponentiable_of_strictLeftAdjoint i1Hom.{v} ⟨R1Functor.{v}, ⟨i1Adj⟩⟩

/-! ### 5. The target category C_S and exponentiable functor F_S : Two -> C_S -/

abbrev CSObj (S : Type v) : Type v := Option S

inductive CSHom (S : Type v) : CSObj S → CSObj S → Type v
  | id (X : CSObj S) : CSHom S X X
  | h : CSHom S none none
  | sink (X Y : CSObj S) : CSHom S X Y

def CSHom.comp {S : Type v} : ∀ {X Y Z : CSObj S}, CSHom S X Y → CSHom S Y Z → CSHom S X Z
  | _, _, _, .id _, g => g
  | _, _, _, f, .id _ => f
  | _, _, _, _, _ => .sink _ _

instance (S : Type v) : SmallCategory (CSObj S) where
  Hom := CSHom S
  id := CSHom.id
  comp := CSHom.comp
  id_comp := by intro _ _ f; cases f <;> rfl
  comp_id := by intro _ _ f; cases f <;> rfl
  assoc := by intro _ _ _ _ f g k; cases f <;> cases g <;> cases k <;> rfl

abbrev CSCat (S : Type v) : Cat.{v, v} := Cat.of (CSObj S)

def FSF (S : Type v) : TwoObj.{v} ⥤ CSObj S where
  obj _ := none
  map
    | .id _ => CSHom.id none
    | .e => CSHom.h
  map_id _ := rfl
  map_comp {a b c} f g := by
    change TwoHom a b at f; change TwoHom b c at g
    cases f <;> cases g <;> rfl

def FSHom (S : Type v) : TwoCat.{v} ⟶ CSCat S :=
  Cat.Hom.ofFunctor (C := TwoCat) (D := CSCat S) (FSF S)

lemma i0_FS (S : Type v) : i0Hom.{v} ≫ FSHom S = i1Hom.{v} ≫ FSHom S := by
  apply Cat.Hom.ext
  change i0F ⋙ FSF S = i1F ⋙ FSF S
  exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

/-! ### 6. Right adjoint RSFunctor S for FSHom S via unit/counit -/

structure FiberObj (D : Over TwoCat.{v}) (b : TwoObj.{v}) : Type v where
  val : D.left
  eq : D.hom.toFunctor.obj val = b

abbrev FiberHom {D : Over TwoCat.{v}} {b₁ b₂ : TwoObj.{v}}
    (x : FiberObj D b₁) (y : FiberObj D b₂) (t : TwoHom b₁ b₂) : Type v :=
  { m : x.val ⟶ y.val // D.hom.toFunctor.map m ≫ eqToHom y.eq = eqToHom x.eq ≫ t }

inductive RSObj (D : Over TwoCat.{v}) (S : Type v) : Type v
  | pair (d0 : FiberObj D .f) (d1 : FiberObj D .t) : RSObj D S
  | pt (s : S) : RSObj D S

def RSProjObj {D : Over TwoCat.{v}} {S : Type v} : RSObj D S → CSObj S
  | .pair _ _ => none
  | .pt s => some s

def RSHomOverNone (D : Over TwoCat.{v}) {S : Type v}
    (p0 q0 : FiberObj D .f) (p1 q1 : FiberObj D .t) : CSHom S none none → Type v
  | .id _ => FiberHom p0 q0 (TwoHom.id .f) × FiberHom p1 q1 (TwoHom.id .t)
  | .h => FiberHom p0 q1 TwoHom.e
  | .sink _ _ => PUnit.{v + 1}

def RSHomOver (D : Over TwoCat.{v}) {S : Type v} :
    ∀ {X Y : RSObj D S}, CSHom S (RSProjObj X) (RSProjObj Y) → Type v
  | .pair p0 p1, .pair q0 q1, u => RSHomOverNone D p0 q0 p1 q1 u
  | .pair _ _, .pt _, _ => PUnit.{v + 1}
  | .pt _, .pair _ _, _ => PUnit.{v + 1}
  | .pt _, .pt _, _ => PUnit.{v + 1}

abbrev RSHom (D : Over TwoCat.{v}) (S : Type v) (X Y : RSObj D S) : Type v :=
  Σ u : CSHom S (RSProjObj X) (RSProjObj Y), RSHomOver D u

def RSHom.idOver (D : Over TwoCat.{v}) {S : Type v} :
    ∀ X : RSObj D S, RSHomOver D (CSHom.id (RSProjObj X))
  | .pair p0 p1 =>
      (⟨𝟙 p0.val, two_hom_eq D.hom (𝟙 p0.val) p0.eq p0.eq (TwoHom.id .f)⟩,
       ⟨𝟙 p1.val, two_hom_eq D.hom (𝟙 p1.val) p1.eq p1.eq (TwoHom.id .t)⟩)
  | .pt _ => PUnit.unit

def RSHom.compOverNone (D : Over TwoCat.{v}) {S : Type v}
    {p0 q0 r0 : FiberObj D .f} {p1 q1 r1 : FiberObj D .t} :
    ∀ (u w : CSHom S none none),
      RSHomOverNone D p0 q0 p1 q1 u → RSHomOverNone D q0 r0 q1 r1 w →
      RSHomOverNone D p0 r0 p1 r1 (CSHom.comp u w)
  | .id _, .id _, α, β =>
      (⟨α.1.1 ≫ β.1.1, two_hom_eq D.hom (α.1.1 ≫ β.1.1) p0.eq r0.eq (TwoHom.id .f)⟩,
       ⟨α.2.1 ≫ β.2.1, two_hom_eq D.hom (α.2.1 ≫ β.2.1) p1.eq r1.eq (TwoHom.id .t)⟩)
  | .id _, .h, α, β =>
      ⟨α.1.1 ≫ β.1, two_hom_eq D.hom (α.1.1 ≫ β.1) p0.eq r1.eq TwoHom.e⟩
  | .h, .id _, α, β =>
      ⟨α.1 ≫ β.2.1, two_hom_eq D.hom (α.1 ≫ β.2.1) p0.eq r1.eq TwoHom.e⟩
  | .id _, .sink _ _, _, _ => PUnit.unit
  | .sink _ _, .id _, _, _ => PUnit.unit
  | .h, .h, _, _ => PUnit.unit
  | .h, .sink _ _, _, _ => PUnit.unit
  | .sink _ _, .h, _, _ => PUnit.unit
  | .sink _ _, .sink _ _, _, _ => PUnit.unit

def RSHom.compOver (D : Over TwoCat.{v}) {S : Type v} :
    ∀ {X Y Z : RSObj D S} (u : CSHom S (RSProjObj X) (RSProjObj Y))
      (w : CSHom S (RSProjObj Y) (RSProjObj Z)),
      RSHomOver D u → RSHomOver D w → RSHomOver D (CSHom.comp u w)
  | .pair _ _, .pair _ _, .pair _ _, u, w, α, β => RSHom.compOverNone D u w α β
  | .pair _ _, .pt _, .pair _ _, .sink _ _, .sink _ _, _, _ => PUnit.unit
  | .pair _ _, .pair _ _, .pt _, _, _, _, _ => PUnit.unit
  | .pair _ _, .pt _, .pt _, _, _, _, _ => PUnit.unit
  | .pt _, .pair _ _, .pair _ _, _, _, _, _ => PUnit.unit
  | .pt _, .pair _ _, .pt _, _, _, _, _ => PUnit.unit
  | .pt _, .pt _, .pair _ _, _, _, _, _ => PUnit.unit
  | .pt _, .pt _, .pt _, _, _, _, _ => PUnit.unit

instance (D : Over TwoCat.{v}) (S : Type v) : SmallCategory (RSObj D S) where
  Hom := RSHom D S
  id X := ⟨CSHom.id (RSProjObj X), RSHom.idOver D X⟩
  comp f g := ⟨CSHom.comp f.1 g.1, RSHom.compOver D f.1 g.1 f.2 g.2⟩
  id_comp := by
    intro X Y f
    rcases f with ⟨u, α⟩
    cases X <;> cases Y
    · cases u
      · exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (Category.id_comp _))
          (Subtype.ext (Category.id_comp _))))
      · exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Category.id_comp _)))
      · rfl
    all_goals cases u <;> rfl
  comp_id := by
    intro X Y f
    rcases f with ⟨u, α⟩
    cases X <;> cases Y
    · cases u
      · exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (Category.comp_id _))
          (Subtype.ext (Category.comp_id _))))
      · exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Category.comp_id _)))
      · rfl
    all_goals cases u <;> rfl
  assoc := by
    intro W X Y Z f g h
    rcases f with ⟨u1, α1⟩; rcases g with ⟨u2, α2⟩; rcases h with ⟨u3, α3⟩
    cases W <;> cases X <;> cases Y <;> cases Z
    · cases u1 <;> cases u2 <;> cases u3
      · exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (Category.assoc _ _ _))
          (Subtype.ext (Category.assoc _ _ _))))
      · exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Category.assoc _ _ _)))
      · rfl
      · exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Category.assoc _ _ _)))
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Category.assoc _ _ _)))
      all_goals rfl
    all_goals cases u1 <;> cases u2 <;> cases u3 <;> rfl

def RSProj (D : Over TwoCat.{v}) (S : Type v) : RSObj D S ⥤ CSObj S where
  obj := RSProjObj
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

def RSProjHom (D : Over TwoCat.{v}) (S : Type v) : Cat.of (RSObj D S) ⟶ CSCat S :=
  Cat.Hom.ofFunctor (C := Cat.of (RSObj D S)) (D := CSCat S) (RSProj D S)

def RSMapObj {D₁ D₂ : Over TwoCat.{v}} (S : Type v) (u : D₁ ⟶ D₂) : RSObj D₁ S → RSObj D₂ S
  | .pair p0 p1 =>
      .pair
        ⟨u.left.toFunctor.obj p0.val,
          (Functor.congr_obj (congrArg Cat.Hom.toFunctor (Over.w u)) p0.val).trans p0.eq⟩
        ⟨u.left.toFunctor.obj p1.val,
          (Functor.congr_obj (congrArg Cat.Hom.toFunctor (Over.w u)) p1.val).trans p1.eq⟩
  | .pt s => .pt s

def RSMapHomOverNone {D₁ D₂ : Over TwoCat.{v}} (S : Type v) (u : D₁ ⟶ D₂)
    {p0 q0 : FiberObj D₁ .f} {p1 q1 : FiberObj D₁ .t} :
    ∀ (k : CSHom S none none),
      RSHomOverNone D₁ p0 q0 p1 q1 k →
      RSHom D₂ S (RSMapObj S u (.pair p0 p1)) (RSMapObj S u (.pair q0 q1))
  | .id _, α =>
      ⟨CSHom.id none,
        (⟨u.left.toFunctor.map α.1.1, two_hom_eq D₂.hom _ _ _ (TwoHom.id .f)⟩,
         ⟨u.left.toFunctor.map α.2.1, two_hom_eq D₂.hom _ _ _ (TwoHom.id .t)⟩)⟩
  | .h, α =>
      ⟨CSHom.h, ⟨u.left.toFunctor.map α.1, two_hom_eq D₂.hom _ _ _ TwoHom.e⟩⟩
  | .sink _ _, _ => ⟨CSHom.sink none none, PUnit.unit⟩

def RSMapHom {D₁ D₂ : Over TwoCat.{v}} (S : Type v) (u : D₁ ⟶ D₂) :
    ∀ {X Y : RSObj D₁ S}, RSHom D₁ S X Y → RSHom D₂ S (RSMapObj S u X) (RSMapObj S u Y)
  | .pair _ _, .pair _ _, ⟨k, α⟩ => RSMapHomOverNone S u k α
  | .pair _ _, .pt _, ⟨k, _⟩ => ⟨k, PUnit.unit⟩
  | .pt _, .pair _ _, ⟨k, _⟩ => ⟨k, PUnit.unit⟩
  | .pt _, .pt _, ⟨k, _⟩ => ⟨k, PUnit.unit⟩

def RSMap {D₁ D₂ : Over TwoCat.{v}} (S : Type v) (u : D₁ ⟶ D₂) : RSObj D₁ S ⥤ RSObj D₂ S where
  obj := RSMapObj S u
  map := RSMapHom S u
  map_id X := by
    cases X
    · exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (u.left.toFunctor.map_id _))
        (Subtype.ext (u.left.toFunctor.map_id _))))
    · rfl
  map_comp {X Y Z} f g := by
    rcases f with ⟨k1, α1⟩; rcases g with ⟨k2, α2⟩
    cases X <;> cases Y <;> cases Z
    · cases k1 <;> cases k2
      · exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (u.left.toFunctor.map_comp _ _))
          (Subtype.ext (u.left.toFunctor.map_comp _ _))))
      · exact Sigma.ext rfl (heq_of_eq (Subtype.ext (u.left.toFunctor.map_comp _ _)))
      · rfl
      · exact Sigma.ext rfl (heq_of_eq (Subtype.ext (u.left.toFunctor.map_comp _ _)))
      all_goals rfl
    all_goals cases k1 <;> cases k2 <;> rfl

def RSFunctor (S : Type v) : Over TwoCat.{v} ⥤ Over (CSCat S) where
  obj D := Over.mk (RSProjHom D S)
  map {D₁ D₂} u :=
    Over.homMk (Cat.Hom.ofFunctor (C := Cat.of (RSObj D₁ S)) (D := Cat.of (RSObj D₂ S)) (RSMap S u))
      (by
        apply Cat.Hom.ext
        change RSMap S u ⋙ RSProj D₂ S = RSProj D₁ S
        refine Functor.hext (fun X => by cases X <;> rfl) (fun X Y f => ?_)
        rcases f with ⟨k, α⟩
        cases X <;> cases Y <;> cases k <;> rfl)
  map_id D := by
    apply Over.OverMorphism.ext; apply Cat.Hom.ext
    refine Functor.hext (fun X => by cases X <;> rfl) (fun X Y f => ?_)
    rcases f with ⟨k, α⟩
    cases X <;> cases Y
    · cases k
      · exact heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))))
      · exact heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext rfl)))
      · rfl
    all_goals cases k <;> rfl
  map_comp u₁ u₂ := by
    apply Over.OverMorphism.ext; apply Cat.Hom.ext
    refine Functor.hext (fun X => by cases X <;> rfl) (fun X Y f => ?_)
    rcases f with ⟨k, α⟩
    cases X <;> cases Y
    · cases k
      · exact heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))))
      · exact heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext rfl)))
      · rfl
    all_goals cases k <;> rfl

def RSUnitObjAux (S : Type v) (A : Over (CSCat S)) (a : A.left) :
    ∀ (o : CSObj S), A.hom.toFunctor.obj a = o →
      RSObj ((strictOverPullback (FSHom S)).obj A) S
  | none, h => RSObj.pair ⟨⟨a, .f, h⟩, rfl⟩ ⟨⟨a, .t, h⟩, rfl⟩
  | some s, _ => RSObj.pt s

def RSUnitObj (S : Type v) (A : Over (CSCat S)) (a : A.left) :
    RSObj ((strictOverPullback (FSHom S)).obj A) S :=
  RSUnitObjAux S A a (A.hom.toFunctor.obj a) rfl

lemma RSUnitObjAux_proj (S : Type v) (A : Over (CSCat S)) (a : A.left)
    (o : CSObj S) (h : A.hom.toFunctor.obj a = o) :
    RSProjObj (RSUnitObjAux S A a o h) = o := by
  cases o <;> rfl

def RSUnitMapOverNone (S : Type v) (A : Over (CSCat S)) {a₁ a₂ : A.left} (m : a₁ ⟶ a₂)
    (h1 : A.hom.toFunctor.obj a₁ = none) (h2 : A.hom.toFunctor.obj a₂ = none) :
    ∀ (k : CSHom S none none),
      (eqToHom (C := CSCat S) h1.symm ≫ A.hom.toFunctor.map m ≫ eqToHom (C := CSCat S) h2) = k →
      RSHomOverNone ((strictOverPullback (FSHom S)).obj A)
        ⟨⟨a₁, .f, h1⟩, rfl⟩ ⟨⟨a₂, .f, h2⟩, rfl⟩
        ⟨⟨a₁, .t, h1⟩, rfl⟩ ⟨⟨a₂, .t, h2⟩, rfl⟩ k
  | .id _, hk =>
      have hc := eqToHom_conj_eq (C := CSCat S) h1 h2 hk
      (⟨⟨m, TwoHom.id .f, hc⟩, rfl⟩, ⟨⟨m, TwoHom.id .t, hc⟩, rfl⟩)
  | .h, hk =>
      have hc := eqToHom_conj_eq (C := CSCat S) h1 h2 hk
      ⟨⟨m, TwoHom.e, hc⟩, rfl⟩
  | .sink _ _, _ => PUnit.unit

def RSUnitMapAux (S : Type v) (A : Over (CSCat S)) {a₁ a₂ : A.left} (m : a₁ ⟶ a₂) :
    ∀ {o₁ o₂ : CSObj S} (h1 : A.hom.toFunctor.obj a₁ = o₁) (h2 : A.hom.toFunctor.obj a₂ = o₂),
      RSUnitObjAux S A a₁ o₁ h1 ⟶ RSUnitObjAux S A a₂ o₂ h2
  | none, none, h1, h2 =>
      ⟨eqToHom (C := CSCat S) h1.symm ≫ A.hom.toFunctor.map m ≫ eqToHom (C := CSCat S) h2,
        RSUnitMapOverNone S A m h1 h2 _ rfl⟩
  | none, some _, h1, h2 =>
      ⟨eqToHom (C := CSCat S) h1.symm ≫ A.hom.toFunctor.map m ≫ eqToHom (C := CSCat S) h2, PUnit.unit⟩
  | some _, none, h1, h2 =>
      ⟨eqToHom (C := CSCat S) h1.symm ≫ A.hom.toFunctor.map m ≫ eqToHom (C := CSCat S) h2, PUnit.unit⟩
  | some _, some _, h1, h2 =>
      ⟨eqToHom (C := CSCat S) h1.symm ≫ A.hom.toFunctor.map m ≫ eqToHom (C := CSCat S) h2, PUnit.unit⟩

lemma RSUnitMapAux_fst (S : Type v) (A : Over (CSCat S)) {a₁ a₂ : A.left} (m : a₁ ⟶ a₂)
    {o₁ o₂ : CSObj S} (h1 : A.hom.toFunctor.obj a₁ = o₁) (h2 : A.hom.toFunctor.obj a₂ = o₂) :
    HEq (RSUnitMapAux S A m h1 h2).1 (eqToHom h1.symm ≫ A.hom.toFunctor.map m ≫ eqToHom h2) := by
  cases o₁ <;> cases o₂ <;> rfl

lemma RSUnitMapOverNone_heq {S : Type v} {A : Over (CSCat S)} {a₁ a₂ : A.left}
    {m : a₁ ⟶ a₂} {h1 : A.hom.toFunctor.obj a₁ = none} {h2 : A.hom.toFunctor.obj a₂ = none}
    {k k' : CSHom S none none} (heq : k = k')
    (hk : (eqToHom (C := CSCat S) h1.symm ≫ A.hom.toFunctor.map m ≫ eqToHom (C := CSCat S) h2) = k)
    {β : RSHomOverNone ((strictOverPullback (FSHom S)).obj A)
      ⟨⟨a₁, .f, h1⟩, rfl⟩ ⟨⟨a₂, .f, h2⟩, rfl⟩
      ⟨⟨a₁, .t, h1⟩, rfl⟩ ⟨⟨a₂, .t, h2⟩, rfl⟩ k'}
    (hβ : RSUnitMapOverNone S A m h1 h2 k' (hk.trans heq) = β) :
    HEq (RSUnitMapOverNone S A m h1 h2 k hk) β := by
  subst heq; exact heq_of_eq hβ

def RSUnitF (S : Type v) (A : Over (CSCat S)) :
    A.left ⥤ RSObj ((strictOverPullback (FSHom S)).obj A) S where
  obj := RSUnitObj S A
  map m := RSUnitMapAux S A m rfl rfl
  map_id a := by
    have aux : ∀ (o : CSObj S) (h : A.hom.toFunctor.obj a = o),
        RSUnitMapAux S A (𝟙 a) h h = 𝟙 (RSUnitObjAux S A a o h) := by
      intro o h
      have hid : (eqToHom (C := CSCat S) h.symm ≫ A.hom.toFunctor.map (𝟙 a) ≫
          eqToHom (C := CSCat S) h) = CSHom.id o := by
        rw [CategoryTheory.Functor.map_id]; exact eqToHom_symm_id_eq (C := CSCat S) h
      cases o with
      | some s =>
        exact Sigma.ext hid (heq_of_eq rfl)
      | none =>
        exact Sigma.ext hid (RSUnitMapOverNone_heq hid rfl rfl)
    exact aux _ rfl
  map_comp {a₁ a₂ a₃} m₁ m₂ := by
    have aux : ∀ {o₁ o₂ o₃ : CSObj S} (h1 : A.hom.toFunctor.obj a₁ = o₁)
        (h2 : A.hom.toFunctor.obj a₂ = o₂) (h3 : A.hom.toFunctor.obj a₃ = o₃),
        RSUnitMapAux S A (m₁ ≫ m₂) h1 h3 =
          RSUnitMapAux S A m₁ h1 h2 ≫ RSUnitMapAux S A m₂ h2 h3 := by
      intro o₁ o₂ o₃ h1 h2 h3
      have hcomp : (eqToHom (C := CSCat S) h1.symm ≫ A.hom.toFunctor.map (m₁ ≫ m₂) ≫
          eqToHom (C := CSCat S) h3) =
        CSHom.comp (eqToHom (C := CSCat S) h1.symm ≫ A.hom.toFunctor.map m₁ ≫
            eqToHom (C := CSCat S) h2)
          (eqToHom (C := CSCat S) h2.symm ≫ A.hom.toFunctor.map m₂ ≫
            eqToHom (C := CSCat S) h3) := by
        change _ = (eqToHom (C := CSCat S) h1.symm ≫ A.hom.toFunctor.map m₁ ≫
            eqToHom (C := CSCat S) h2) ≫
          (eqToHom (C := CSCat S) h2.symm ≫ A.hom.toFunctor.map m₂ ≫
            eqToHom (C := CSCat S) h3)
        rw [CategoryTheory.Functor.map_comp]
        exact eqToHom_comp_conj (C := CSCat S) h1 h2 h3 _ _
      cases o₁ <;> cases o₃
      · cases o₂ with
        | some s =>
          have aux2 : ∀ (k1 : CSHom S none (some s)) (k2 : CSHom S (some s) none),
              (eqToHom (C := CSCat S) h1.symm ≫ A.hom.toFunctor.map (m₁ ≫ m₂) ≫
                eqToHom (C := CSCat S) h3) = CSHom.comp k1 k2 →
              HEq (RSUnitMapOverNone S A (m₁ ≫ m₂) h1 h3 _ rfl)
                (RSHom.compOver ((strictOverPullback (FSHom S)).obj A)
                  (X := RSUnitObjAux S A a₁ none h1) (Y := RSUnitObjAux S A a₂ (some s) h2)
                  (Z := RSUnitObjAux S A a₃ none h3) k1 k2 PUnit.unit PUnit.unit) := by
            intro k1 k2 hk; cases k1; cases k2
            exact RSUnitMapOverNone_heq hk rfl rfl
          exact Sigma.ext hcomp (aux2 _ _ hcomp)
        | none =>
          have aux2 : ∀ (k1 k2 : CSHom S none none)
              (hk1 : (eqToHom (C := CSCat S) h1.symm ≫ A.hom.toFunctor.map m₁ ≫
                eqToHom (C := CSCat S) h2) = k1)
              (hk2 : (eqToHom (C := CSCat S) h2.symm ≫ A.hom.toFunctor.map m₂ ≫
                eqToHom (C := CSCat S) h3) = k2),
              (eqToHom (C := CSCat S) h1.symm ≫ A.hom.toFunctor.map (m₁ ≫ m₂) ≫
                eqToHom (C := CSCat S) h3) = CSHom.comp k1 k2 →
              HEq (RSUnitMapOverNone S A (m₁ ≫ m₂) h1 h3 _ rfl)
                (RSHom.compOverNone ((strictOverPullback (FSHom S)).obj A) k1 k2
                  (RSUnitMapOverNone S A m₁ h1 h2 k1 hk1)
                  (RSUnitMapOverNone S A m₂ h2 h3 k2 hk2)) := by
            intro k1 k2 hk1 hk2 hk12
            cases k1 <;> cases k2 <;> exact RSUnitMapOverNone_heq hk12 rfl rfl
          exact Sigma.ext hcomp (aux2 _ _ rfl rfl hcomp)
      · cases o₂ <;> exact Sigma.ext hcomp (heq_of_eq rfl)
      · cases o₂ <;> exact Sigma.ext hcomp (heq_of_eq rfl)
      · cases o₂ <;> exact Sigma.ext hcomp (heq_of_eq rfl)
    exact aux rfl rfl rfl

def RSUnit (S : Type v) :
    𝟭 (Over (CSCat S)) ⟶ strictOverPullback (FSHom S) ⋙ RSFunctor S where
  app A := Over.homMk (Cat.Hom.ofFunctor (D := Cat.of (RSObj _ S)) (RSUnitF S A)) (by
    apply Cat.Hom.ext
    change RSUnitF S A ⋙ RSProj _ S = A.hom.toFunctor
    refine Functor.hext (fun a => RSUnitObjAux_proj S A a _ rfl) (fun a₁ a₂ m => ?_)
    have h := RSUnitMapAux_fst S A m rfl rfl
    change HEq (RSUnitMapAux S A m rfl rfl).1 (A.hom.toFunctor.map m)
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h)
  naturality {A₁ A₂} u := by
    apply Over.OverMorphism.ext; apply Cat.Hom.ext
    have hw : u.left.toFunctor ⋙ A₂.hom.toFunctor = A₁.hom.toFunctor :=
      congrArg Cat.Hom.toFunctor (Over.w u)
    have hobjAux : ∀ (a : A₁.left) {o₁ o₂ : CSObj S}
        (h1 : A₁.hom.toFunctor.obj a = o₁)
        (h2 : A₂.hom.toFunctor.obj (u.left.toFunctor.obj a) = o₂), o₂ = o₁ →
        RSUnitObjAux S A₂ (u.left.toFunctor.obj a) o₂ h2 =
          RSMapObj S ((strictOverPullback (FSHom S)).map u) (RSUnitObjAux S A₁ a o₁ h1) := by
      intro a o₁ o₂ h1 h2 heq; subst heq; cases o₂ <;> rfl
    have hobj : ∀ a : A₁.left,
        RSUnitObj S A₂ (u.left.toFunctor.obj a) =
          RSMapObj S ((strictOverPullback (FSHom S)).map u) (RSUnitObj S A₁ a) :=
      fun a => hobjAux a rfl rfl (Functor.congr_obj hw a)
    refine Functor.hext hobj (fun a₁ a₂ m => ?_)
    have hmapAux : ∀ {o11 o12 o21 o22 : CSObj S}
        (h11 : A₁.hom.toFunctor.obj a₁ = o11) (h12 : A₁.hom.toFunctor.obj a₂ = o12)
        (h21 : A₂.hom.toFunctor.obj (u.left.toFunctor.obj a₁) = o21)
        (h22 : A₂.hom.toFunctor.obj (u.left.toFunctor.obj a₂) = o22),
        o21 = o11 → o22 = o12 →
        HEq (RSUnitMapAux S A₂ (u.left.toFunctor.map m) h21 h22)
          ((RSMap S ((strictOverPullback (FSHom S)).map u)).map (RSUnitMapAux S A₁ m h11 h12)) := by
      intro o11 o12 o21 o22 h11 h12 h21 h22 e1 e2
      subst e1; subst e2
      have hmap_eq : A₂.hom.toFunctor.map (u.left.toFunctor.map m) =
          eqToHom (Functor.congr_obj hw a₁) ≫ A₁.hom.toFunctor.map m ≫
            eqToHom (Functor.congr_obj hw a₂).symm := Functor.congr_hom hw m
      have hk_eq : (eqToHom h21.symm ≫ A₂.hom.toFunctor.map (u.left.toFunctor.map m) ≫
          eqToHom h22 : CSHom S o21 o22) =
          eqToHom h11.symm ≫ A₁.hom.toFunctor.map m ≫ eqToHom h12 :=
        eqToHom_conj_naturality (C := CSCat S) (Functor.congr_obj hw a₁) (Functor.congr_obj hw a₂)
          h11 h12 h21 h22 (A₁.hom.toFunctor.map m) (A₂.hom.toFunctor.map (u.left.toFunctor.map m))
          hmap_eq
      cases o21 <;> cases o22
      · have aux2 : ∀ (k1 k2 : CSHom S none none)
            (hk1 : (eqToHom (C := CSCat S) h11.symm ≫ A₁.hom.toFunctor.map m ≫
              eqToHom (C := CSCat S) h12) = k1)
            (hk2 : (eqToHom (C := CSCat S) h21.symm ≫ A₂.hom.toFunctor.map (u.left.toFunctor.map m) ≫
              eqToHom (C := CSCat S) h22) = k2),
            k2 = k1 →
            HEq (⟨k2, RSUnitMapOverNone S A₂ (u.left.toFunctor.map m) h21 h22 k2 hk2⟩ :
                RSUnitObjAux S A₂ (u.left.toFunctor.obj a₁) none h21 ⟶
                RSUnitObjAux S A₂ (u.left.toFunctor.obj a₂) none h22)
              (RSMapHomOverNone S ((strictOverPullback (FSHom S)).map u) k1
                (RSUnitMapOverNone S A₁ m h11 h12 k1 hk1)) := by
          intro k1 k2 hk1 hk2 heq
          subst heq
          cases k2
          · exact heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext
              (Subtype.ext (StrictPBHom.ext rfl rfl)) (Subtype.ext (StrictPBHom.ext rfl rfl)))))
          · exact heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext (StrictPBHom.ext rfl rfl))))
          · rfl
        exact aux2 _ _ rfl rfl hk_eq
      · exact heq_of_eq (Sigma.ext hk_eq (heq_of_eq rfl))
      · exact heq_of_eq (Sigma.ext hk_eq (heq_of_eq rfl))
      · exact heq_of_eq (Sigma.ext hk_eq (heq_of_eq rfl))
    exact hmapAux rfl rfl rfl rfl (Functor.congr_obj hw a₁) (Functor.congr_obj hw a₂)

def RSCounitObj (S : Type v) (D : Over TwoCat.{v})
    (p : StrictPB (RSProjHom D S) (FSHom S)) : D.left :=
  match p.fstObj, p.sndObj, p.eq with
  | .pair d0 _, .f, _ => d0.val
  | .pair _ d1, .t, _ => d1.val

lemma CSHom.eq_of_id_comm {S : Type v} {u w : CSHom S none none}
    {h1 h2 : (none : CSCat S) = none}
    (hc : (u : (none : CSCat S) ⟶ none) ≫ eqToHom h2 =
      eqToHom h1 ≫ (w : (none : CSCat S) ⟶ none)) : u = w := by
  simpa using hc

def RSCounitMap (S : Type v) (D : Over TwoCat.{v})
    {p q : StrictPB (RSProjHom D S) (FSHom S)} (m : p ⟶ q) :
    RSCounitObj S D p ⟶ RSCounitObj S D q :=
  match p, q with
  | ⟨.pair _ _, b₁, _⟩, ⟨.pair _ _, b₂, _⟩ =>
      match b₁, b₂, m with
      | .f, .f, ⟨⟨u, α⟩, t, hc⟩ =>
          match u, α, (CSHom.eq_of_id_comm hc).trans
              (congrArg (FSF S).map (TwoHom.subsingleton t (TwoHom.id .f))) with
          | .id _, α, _ => α.1.1
      | .t, .t, ⟨⟨u, α⟩, t, hc⟩ =>
          match u, α, (CSHom.eq_of_id_comm hc).trans
              (congrArg (FSF S).map (TwoHom.subsingleton t (TwoHom.id .t))) with
          | .id _, α, _ => α.2.1
      | .f, .t, ⟨⟨u, α⟩, t, hc⟩ =>
          match u, α, (CSHom.eq_of_id_comm hc).trans
              (congrArg (FSF S).map (TwoHom.subsingleton t TwoHom.e)) with
          | .h, α, _ => α.1
      | .t, .f, ⟨_, t, _⟩ => False.elim (TwoHom.no_tf t)

def RSCounitF (S : Type v) (D : Over TwoCat.{v}) :
    StrictPB (RSProjHom D S) (FSHom S) ⥤ D.left where
  obj := RSCounitObj S D
  map := RSCounitMap S D
  map_id p := by
    cases p with | mk X b eq =>
    cases X with | pt s => cases eq | pair _ _ =>
    cases b <;> rfl
  map_comp {p q r} m₁ m₂ := by
    cases p with | mk X b₁ eq₁ =>
    cases q with | mk Y b₂ eq₂ =>
    cases r with | mk Z b₃ eq₃ =>
    cases X with | pt s => cases eq₁ | pair _ _ =>
    cases Y with | pt s => cases eq₂ | pair _ _ =>
    cases Z with | pt s => cases eq₃ | pair _ _ =>
    rcases m₁ with ⟨⟨u1, α1⟩, t1, hc1⟩
    rcases m₂ with ⟨⟨u2, α2⟩, t2, hc2⟩
    have hu1 : u1 = (FSF S).map t1 := CSHom.eq_of_id_comm hc1
    have hu2 : u2 = (FSF S).map t2 := CSHom.eq_of_id_comm hc2
    change TwoHom b₁ b₂ at t1; change TwoHom b₂ b₃ at t2
    cases t1 <;> cases t2
    · cases b₁ <;> (dsimp [FSF] at hu1 hu2; subst hu1; subst hu2; rfl)
    · dsimp [FSF] at hu1 hu2; subst hu1; subst hu2; rfl
    · dsimp [FSF] at hu1 hu2; subst hu1; subst hu2; rfl

lemma heq_of_two_eq {X Y X' Y' : TwoCat.{v}} (h1 : X = X') (h2 : Y = Y')
    (f : X ⟶ Y) (g : X' ⟶ Y') : HEq f g := by
  subst h1; subst h2; exact heq_of_eq (TwoHom.subsingleton _ _)

def RSCounit (S : Type v) :
    RSFunctor S ⋙ strictOverPullback (FSHom S) ⟶ 𝟭 (Over TwoCat.{v}) where
  app D :=
    Over.homMk (Cat.Hom.ofFunctor (C := Cat.of (StrictPB (RSProjHom D S) (FSHom S))) (RSCounitF S D))
      (by
        apply Cat.Hom.ext
        change RSCounitF S D ⋙ D.hom.toFunctor = StrictPB.sndF _ _
        have hobj : ∀ p : StrictPB (RSProjHom D S) (FSHom S),
            D.hom.toFunctor.obj (RSCounitObj S D p) = p.sndObj := by
          intro p
          cases p with | mk X b eq =>
          cases X with | pt s => cases eq | pair p0 p1 =>
          cases b; exact p0.eq; exact p1.eq
        refine Functor.hext hobj (fun p q m => ?_)
        exact heq_of_two_eq (hobj p) (hobj q) _ _)
  naturality {D₁ D₂} u := by
    apply Over.OverMorphism.ext; apply Cat.Hom.ext
    have hcond : (StrictPB.fst (RSProjHom D₁ S) (FSHom S) ≫
        Cat.Hom.ofFunctor (C := Cat.of (RSObj D₁ S)) (D := Cat.of (RSObj D₂ S)) (RSMap S u)) ≫
        RSProjHom D₂ S = StrictPB.snd (RSProjHom D₁ S) (FSHom S) ≫ FSHom S := by
      have hw : Cat.Hom.ofFunctor (C := Cat.of (RSObj D₁ S)) (D := Cat.of (RSObj D₂ S)) (RSMap S u) ≫
          RSProjHom D₂ S = RSProjHom D₁ S := Over.w ((RSFunctor S).map u)
      rw [Category.assoc, hw, StrictPB.condition]
    change StrictPB.liftF (StrictPB.fst (RSProjHom D₁ S) (FSHom S) ≫
        Cat.Hom.ofFunctor (C := Cat.of (RSObj D₁ S)) (D := Cat.of (RSObj D₂ S)) (RSMap S u))
        (StrictPB.snd (RSProjHom D₁ S) (FSHom S)) hcond ⋙ RSCounitF S D₂ =
      RSCounitF S D₁ ⋙ u.left.toFunctor
    have hobj : ∀ p : StrictPB (RSProjHom D₁ S) (FSHom S),
        RSCounitObj S D₂
          ((StrictPB.liftF (StrictPB.fst (RSProjHom D₁ S) (FSHom S) ≫
            Cat.Hom.ofFunctor (C := Cat.of (RSObj D₁ S)) (D := Cat.of (RSObj D₂ S)) (RSMap S u))
            (StrictPB.snd (RSProjHom D₁ S) (FSHom S)) hcond).obj p) =
          u.left.toFunctor.obj (RSCounitObj S D₁ p) := by
      intro p
      cases p with | mk X b eq =>
      cases X with | pt s => cases eq | pair _ _ => cases b <;> rfl
    refine Functor.hext hobj (fun p q m => ?_)
    cases p with | mk X b₁ eq₁ =>
    cases q with | mk Y b₂ eq₂ =>
    cases X with | pt s => cases eq₁ | pair _ _ =>
    cases Y with | pt s => cases eq₂ | pair _ _ =>
    rcases m with ⟨⟨k, α⟩, t, hc⟩
    have hk : k = (FSF S).map t := CSHom.eq_of_id_comm hc
    change TwoHom b₁ b₂ at t
    cases t with
    | id =>
      cases b₁ <;> (dsimp [FSF] at hk; subst hk; rfl)
    | e =>
      dsimp [FSF] at hk; subst hk; rfl

def FSAdj (S : Type v) : strictOverPullback (FSHom S) ⊣ RSFunctor S :=
  Adjunction.mkOfUnitCounit
    { unit := RSUnit S
      counit := RSCounit S
      left_triangle := by
        ext A : 2
        apply Over.OverMorphism.ext; apply Cat.Hom.ext
        have hcond : (StrictPB.fst A.hom (FSHom S) ≫
            Cat.Hom.ofFunctor (D := Cat.of (RSObj _ S)) (RSUnitF S A)) ≫
            RSProjHom ((strictOverPullback (FSHom S)).obj A) S =
            StrictPB.snd A.hom (FSHom S) ≫ FSHom S := by
          have hw : Cat.Hom.ofFunctor (D := Cat.of (RSObj _ S)) (RSUnitF S A) ≫
              RSProjHom ((strictOverPullback (FSHom S)).obj A) S = A.hom :=
            Over.w ((RSUnit S).app A)
          rw [Category.assoc, hw, StrictPB.condition]
        dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
          Functor.whiskerLeft_app, NatTrans.id_app, Functor.comp_obj, Functor.id_obj,
          strictOverPullback, RSFunctor, RSUnit, RSCounit, Over.comp_left, Over.id_left,
          Over.homMk_left, Category.id_comp, Category.comp_id]
        change StrictPB.liftF (StrictPB.fst A.hom (FSHom S) ≫
            Cat.Hom.ofFunctor (D := Cat.of (RSObj _ S)) (RSUnitF S A))
            (StrictPB.snd A.hom (FSHom S)) hcond ⋙
            RSCounitF S ((strictOverPullback (FSHom S)).obj A) = 𝟭 _
        have hobj : ∀ p : StrictPB A.hom (FSHom S),
            RSCounitObj S ((strictOverPullback (FSHom S)).obj A)
              ((StrictPB.liftF (StrictPB.fst A.hom (FSHom S) ≫
                Cat.Hom.ofFunctor (D := Cat.of (RSObj _ S)) (RSUnitF S A))
                (StrictPB.snd A.hom (FSHom S)) hcond).obj p) = p := by
          intro p
          cases p with | mk a b eq =>
          have aux : ∀ (o : CSObj S) (h : A.hom.toFunctor.obj a = o) (e : o = none),
              RSCounitObj S ((strictOverPullback (FSHom S)).obj A)
                ⟨RSUnitObjAux S A a o h, b, by cases o <;> [rfl; cases e]⟩ = ⟨a, b, h.trans e⟩ := by
            intro o h e; subst e; cases b <;> rfl
          exact aux _ rfl eq
        refine Functor.hext hobj (fun p q m => ?_)
        cases p with | mk a₁ b₁ eq₁ =>
        cases q with | mk a₂ b₂ eq₂ =>
        rcases m with ⟨fm, t, cm⟩
        have aux : ∀ {o₁ o₂ : CSObj S} (h1 : A.hom.toFunctor.obj a₁ = o₁)
            (h2 : A.hom.toFunctor.obj a₂ = o₂) (e1 : o₁ = none) (e2 : o₂ = none)
            (cm : A.hom.toFunctor.map fm ≫ eqToHom (h2.trans e2) =
              eqToHom (h1.trans e1) ≫ (FSF S).map t),
            HEq (RSCounitMap S ((strictOverPullback (FSHom S)).obj A)
              (p := ⟨RSUnitObjAux S A a₁ o₁ h1, b₁, by cases o₁ <;> [rfl; cases e1]⟩)
              (q := ⟨RSUnitObjAux S A a₂ o₂ h2, b₂, by cases o₂ <;> [rfl; cases e2]⟩)
              ⟨RSUnitMapAux S A fm h1 h2, t, by
                subst e1; subst e2
                exact eqToHom_conj_id_comm (C := CSCat S) h1 h2 cm⟩)
              (⟨fm, t, cm⟩ : StrictPBHom (f := A.hom) (g := FSHom S)
                ⟨a₁, b₁, h1.trans e1⟩ ⟨a₂, b₂, h2.trans e2⟩) := by
          intro o₁ o₂ h1 h2 e1 e2 cm
          subst e1; subst e2
          have hk : (eqToHom h1.symm ≫ A.hom.toFunctor.map fm ≫ eqToHom h2 : CSHom S none none) =
              (FSF S).map t :=
            eqToHom_conj_of_eq (C := CSCat S) h1 h2 cm
          have aux2 : ∀ (k : CSHom S none none)
              (hk' : (eqToHom (C := CSCat S) h1.symm ≫ A.hom.toFunctor.map fm ≫
                eqToHom (C := CSCat S) h2) = k)
              (hc : (k : (none : CSCat S) ⟶ none) ≫ 𝟙 (none : CSCat S) =
                𝟙 (none : CSCat S) ≫ (FSF S).map t),
              k = (FSF S).map t →
              HEq (RSCounitMap S ((strictOverPullback (FSHom S)).obj A)
                (p := ⟨RSUnitObjAux S A a₁ none h1, b₁, rfl⟩)
                (q := ⟨RSUnitObjAux S A a₂ none h2, b₂, rfl⟩)
                ⟨⟨k, RSUnitMapOverNone S A fm h1 h2 k hk'⟩, t, hc⟩)
                (⟨fm, t, cm⟩ : StrictPBHom (f := A.hom) (g := FSHom S)
                  ⟨a₁, b₁, h1⟩ ⟨a₂, b₂, h2⟩) := by
            intro k hk' hc hkt
            change TwoHom b₁ b₂ at t
            cases t with
            | id =>
              dsimp [FSF] at hkt; subst hkt
              cases b₁ <;> exact heq_of_eq (StrictPBHom.ext rfl rfl)
            | e =>
              dsimp [FSF] at hkt; subst hkt
              exact heq_of_eq (StrictPBHom.ext rfl rfl)
          exact aux2 _ rfl _ hk
        exact aux rfl rfl eq₁ eq₂ cm
      right_triangle := by
        ext D : 2
        apply Over.OverMorphism.ext; apply Cat.Hom.ext
        dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_inv_app,
          Functor.whiskerLeft_app, NatTrans.id_app, Functor.comp_obj, Functor.id_obj,
          strictOverPullback, RSFunctor, RSUnit, RSCounit, Over.comp_left, Over.id_left,
          Over.homMk_left, Category.id_comp, Category.comp_id]
        change RSUnitF S ((RSFunctor S).obj D) ⋙ RSMap S ((RSCounit S).app D) = 𝟭 _
        have hobj : ∀ X : RSObj D S,
            RSMapObj S ((RSCounit S).app D) (RSUnitObj S ((RSFunctor S).obj D) X) = X := by
          intro X; cases X <;> rfl
        refine Functor.hext hobj (fun X Y f => ?_)
        rcases f with ⟨k, α⟩
        cases X <;> cases Y
        · cases k
          · exact heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))))
          · exact heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext rfl)))
          · rfl
        all_goals cases k <;> rfl }

lemma FS_isExponentiable (S : Type v) : IsExponentiableFunctor (FSHom S) :=
  isExponentiable_of_strictLeftAdjoint (FSHom S) ⟨RSFunctor S, ⟨FSAdj S⟩⟩

/-! ### 7. Pushout of two composable arrows in Over (CSCat S) and surjectivity on S -/

inductive ThreeObj : Type v
  | p0 : ThreeObj
  | p1 : ThreeObj
  | p2 : ThreeObj

inductive ThreeHom : ThreeObj.{v} → ThreeObj.{v} → Type v
  | id (i : ThreeObj.{v}) : ThreeHom i i
  | e01 : ThreeHom .p0 .p1
  | e12 : ThreeHom .p1 .p2
  | e02 : ThreeHom .p0 .p2

def ThreeHom.comp : ∀ {a b c : ThreeObj.{v}}, ThreeHom a b → ThreeHom b c → ThreeHom a c
  | _, _, _, .id _, g => g
  | _, _, _, f, .id _ => f
  | _, _, _, .e01, .e12 => .e02

instance : SmallCategory ThreeObj.{v} where
  Hom := ThreeHom
  id := ThreeHom.id
  comp := ThreeHom.comp
  id_comp := by intro _ _ f; cases f <;> rfl
  comp_id := by intro _ _ f; cases f <;> rfl
  assoc := by intro _ _ _ _ f g k; cases f <;> cases g <;> cases k <;> rfl

abbrev ThreeCat : Cat.{v, v} := Cat.of ThreeObj.{v}

def inlF : TwoObj.{v} ⥤ ThreeObj.{v} where
  obj
    | .f => .p0
    | .t => .p1
  map
    | .id .f => ThreeHom.id .p0
    | .id .t => ThreeHom.id .p1
    | .e => ThreeHom.e01
  map_id b := by cases b <;> rfl
  map_comp {a b c} f g := by
    change TwoHom a b at f; change TwoHom b c at g
    cases f <;> cases g <;> (try cases a) <;> rfl

def inrF : TwoObj.{v} ⥤ ThreeObj.{v} where
  obj
    | .f => .p1
    | .t => .p2
  map
    | .id .f => ThreeHom.id .p1
    | .id .t => ThreeHom.id .p2
    | .e => ThreeHom.e12
  map_id b := by cases b <;> rfl
  map_comp {a b c} f g := by
    change TwoHom a b at f; change TwoHom b c at g
    cases f <;> cases g <;> (try cases a) <;> rfl

def w0F (S : Type v) (s : S) : OneObj.{v} ⥤ CSObj S where
  obj _ := some s
  map _ := CSHom.id (some s)

def w1F (S : Type v) (s : S) : TwoObj.{v} ⥤ CSObj S where
  obj
    | .f => none
    | .t => some s
  map
    | .id .f => CSHom.id none
    | .id .t => CSHom.id (some s)
    | .e => CSHom.sink none (some s)
  map_id b := by cases b <;> rfl
  map_comp {a b c} f g := by
    change TwoHom a b at f; change TwoHom b c at g
    cases f <;> cases g <;> (try cases a) <;> rfl

def w2F (S : Type v) (s : S) : TwoObj.{v} ⥤ CSObj S where
  obj
    | .f => some s
    | .t => none
  map
    | .id .f => CSHom.id (some s)
    | .id .t => CSHom.id none
    | .e => CSHom.sink (some s) none
  map_id b := by cases b <;> rfl
  map_comp {a b c} f g := by
    change TwoHom a b at f; change TwoHom b c at g
    cases f <;> cases g <;> (try cases a) <;> rfl

def w3F (S : Type v) (s : S) : ThreeObj.{v} ⥤ CSObj S where
  obj
    | .p0 => none
    | .p1 => some s
    | .p2 => none
  map
    | .id .p0 => CSHom.id none
    | .id .p1 => CSHom.id (some s)
    | .id .p2 => CSHom.id none
    | .e01 => CSHom.sink none (some s)
    | .e12 => CSHom.sink (some s) none
    | .e02 => CSHom.sink none none
  map_id i := by cases i <;> rfl
  map_comp {a b c} f g := by
    change ThreeHom a b at f; change ThreeHom b c at g
    cases f <;> cases g <;> (try cases a) <;> rfl

def W0 (S : Type v) (s : S) : Over (CSCat S) :=
  Over.mk (Cat.Hom.ofFunctor (C := OneCat) (D := CSCat S) (w0F S s))
def W1 (S : Type v) (s : S) : Over (CSCat S) :=
  Over.mk (Cat.Hom.ofFunctor (C := TwoCat) (D := CSCat S) (w1F S s))
def W2 (S : Type v) (s : S) : Over (CSCat S) :=
  Over.mk (Cat.Hom.ofFunctor (C := TwoCat) (D := CSCat S) (w2F S s))
def W3 (S : Type v) (s : S) : Over (CSCat S) :=
  Over.mk (Cat.Hom.ofFunctor (C := ThreeCat) (D := CSCat S) (w3F S s))

def spanL (S : Type v) (s : S) : W0 S s ⟶ W1 S s :=
  Over.homMk i1Hom (by apply Cat.Hom.ext; exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl))

def spanR (S : Type v) (s : S) : W0 S s ⟶ W2 S s :=
  Over.homMk i0Hom (by apply Cat.Hom.ext; exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl))

def coconeInl (S : Type v) (s : S) : W1 S s ⟶ W3 S s :=
  Over.homMk (Cat.Hom.ofFunctor (C := TwoCat) (D := ThreeCat) inlF) (by
    apply Cat.Hom.ext
    refine Functor.hext (fun b => by cases b <;> rfl) (fun b₁ b₂ f => ?_)
    change TwoHom b₁ b₂ at f
    cases f with
    | id => cases b₁ <;> rfl
    | e => rfl)

def coconeInr (S : Type v) (s : S) : W2 S s ⟶ W3 S s :=
  Over.homMk (Cat.Hom.ofFunctor (C := TwoCat) (D := ThreeCat) inrF) (by
    apply Cat.Hom.ext
    refine Functor.hext (fun b => by cases b <;> rfl) (fun b₁ b₂ f => ?_)
    change TwoHom b₁ b₂ at f
    cases f with
    | id => cases b₁ <;> rfl
    | e => rfl)

lemma coconeEq (S : Type v) (s : S) :
    spanL S s ≫ coconeInl S s = spanR S s ≫ coconeInr S s := by
  apply Over.OverMorphism.ext; apply Cat.Hom.ext
  exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

def W3DescF {S : Type v} {s : S} (c : PushoutCocone (spanL S s) (spanR S s)) :
    ThreeObj.{v} ⥤ c.pt.left :=
  have h1 : c.inl.left.toFunctor.obj .t = c.inr.left.toFunctor.obj .f := by
    have hc : (spanL S s ≫ c.inl).left.toFunctor = (spanR S s ≫ c.inr).left.toFunctor :=
      congrArg (fun t => t.left.toFunctor) c.condition
    exact Functor.congr_obj hc .pt
  { obj := fun
      | .p0 => c.inl.left.toFunctor.obj .f
      | .p1 => c.inl.left.toFunctor.obj .t
      | .p2 => c.inr.left.toFunctor.obj .t
    map := fun
      | .id .p0 => 𝟙 _
      | .id .p1 => 𝟙 _
      | .id .p2 => 𝟙 _
      | .e01 => c.inl.left.toFunctor.map TwoHom.e
      | .e12 => eqToHom h1 ≫ c.inr.left.toFunctor.map TwoHom.e
      | .e02 => c.inl.left.toFunctor.map TwoHom.e ≫ eqToHom h1 ≫ c.inr.left.toFunctor.map TwoHom.e
    map_id := fun i => by cases i <;> rfl
    map_comp := fun {i j k} f g => by
      change ThreeHom i j at f; change ThreeHom j k at g
      cases f <;> cases g <;> (try cases i)
      all_goals first | exact (Category.id_comp _).symm | exact (Category.comp_id _).symm | rfl }

lemma heq_of_cs_eq {S : Type v} {X Y X' Y' : CSCat S} (h1 : X = X') (h2 : Y = Y')
    {f : X ⟶ Y} {g : CSHom S X' Y'}
    (h : eqToHom h1.symm ≫ f ≫ eqToHom h2 = g) :
    HEq f g := by
  subst h1; subst h2
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact heq_of_eq h

lemma cs_comp_eq {S : Type v} {A : Cat.{v, v}} (G : A ⟶ CSCat S) {a b c : A}
    (f : a ⟶ b) (g : b ⟶ c) {o₁ o₂ o₃ : CSCat S}
    (h1 : G.toFunctor.obj a = o₁) (h2 : G.toFunctor.obj b = o₂) (h3 : G.toFunctor.obj c = o₃)
    {u : o₁ ⟶ o₂} {w : o₂ ⟶ o₃}
    (hf : G.toFunctor.map f ≫ eqToHom h2 = eqToHom h1 ≫ u)
    (hg : G.toFunctor.map g ≫ eqToHom h3 = eqToHom h2 ≫ w) :
    G.toFunctor.map (f ≫ g) ≫ eqToHom h3 = eqToHom h1 ≫ (u ≫ w) := by
  rw [Functor.map_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

lemma cs_functor_eq_map {S : Type v} {A B : Cat.{v, v}}
    {F : A ⟶ B} {G : B ⟶ CSCat S} {H : A ⟶ CSCat S}
    (h : F.toFunctor ⋙ G.toFunctor = H.toFunctor)
    {a₁ a₂ : A} (m : a₁ ⟶ a₂) :
    G.toFunctor.map (F.toFunctor.map m) ≫ eqToHom (Functor.congr_obj h a₂) =
      eqToHom (Functor.congr_obj h a₁) ≫ H.toFunctor.map m := by
  have hm := Functor.congr_hom h m
  change G.toFunctor.map (F.toFunctor.map m) = _ at hm
  rw [hm, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

lemma cs_eqToHom_comp {S : Type v} {A : Cat.{v, v}} (G : A ⟶ CSCat S)
    {a b c : A} (h : a = b) (g : b ⟶ c) {o₁ o₂ : CSCat S}
    (ha : G.toFunctor.obj a = o₁) (hb : G.toFunctor.obj b = o₁) (hc : G.toFunctor.obj c = o₂)
    {u : o₁ ⟶ o₂}
    (hg : G.toFunctor.map g ≫ eqToHom hc = eqToHom hb ≫ u) :
    G.toFunctor.map (eqToHom h ≫ g) ≫ eqToHom hc = eqToHom ha ≫ u := by
  subst h; simpa using hg

lemma cs_comp_eqToHom {S : Type v} {A : Cat.{v, v}} (G : A ⟶ CSCat S)
    {a b c : A} (g : a ⟶ b) (h : b = c) {o₁ o₂ : CSCat S}
    (ha : G.toFunctor.obj a = o₁) (hb : G.toFunctor.obj b = o₂) (hc : G.toFunctor.obj c = o₂)
    {u : o₁ ⟶ o₂}
    (hg : G.toFunctor.map g ≫ eqToHom hb = eqToHom ha ≫ u) :
    G.toFunctor.map (g ≫ eqToHom h) ≫ eqToHom hc = eqToHom ha ≫ u := by
  subst h; simpa using hg

def W3IsColimit (S : Type v) (s : S) :
    IsColimit (PushoutCocone.mk (coconeInl S s) (coconeInr S s) (coconeEq S s)) :=
  PushoutCocone.IsColimit.mk (coconeEq S s)
    (fun c =>
      Over.homMk (Cat.Hom.ofFunctor (C := ThreeCat) (W3DescF c)) (by
        apply Cat.Hom.ext
        have hwl : c.inl.left.toFunctor ⋙ c.pt.hom.toFunctor = (W1 S s).hom.toFunctor :=
          congrArg Cat.Hom.toFunctor (Over.w c.inl)
        have hwr : c.inr.left.toFunctor ⋙ c.pt.hom.toFunctor = (W2 S s).hom.toFunctor :=
          congrArg Cat.Hom.toFunctor (Over.w c.inr)
        have h1 : c.inl.left.toFunctor.obj .t = c.inr.left.toFunctor.obj .f :=
          Functor.congr_obj (congrArg (fun t => t.left.toFunctor) c.condition) .pt
        have hobj : ∀ i : ThreeObj.{v},
            c.pt.hom.toFunctor.obj ((W3DescF c).obj i) = (w3F S s).obj i := by
          rintro (_ | _ | _)
          · exact Functor.congr_obj hwl .f
          · exact Functor.congr_obj hwl .t
          · exact Functor.congr_obj hwr .t
        change W3DescF c ⋙ c.pt.hom.toFunctor = w3F S s
        refine Functor.hext hobj (fun i j f => ?_)
        refine heq_of_cs_eq (hobj i) (hobj j) ?_
        change ThreeHom i j at f
        cases f with
        | id =>
          have hid : (W3DescF c ⋙ c.pt.hom.toFunctor).map (ThreeHom.id i) =
              𝟙 ((W3DescF c ⋙ c.pt.hom.toFunctor).obj i) :=
            (W3DescF c ⋙ c.pt.hom.toFunctor).map_id i
          rw [hid]
          cases i <;> exact eqToHom_symm_id_eq (C := CSCat S) (hobj _)
        | e01 =>
          have hm := cs_functor_eq_map hwl (TwoHom.e : (.f : TwoCat) ⟶ .t)
          exact eqToHom_conj_of_eq (C := CSCat S) (hobj .p0) (hobj .p1) hm
        | e12 =>
          have hm := cs_functor_eq_map hwr (TwoHom.e : (.f : TwoCat) ⟶ .t)
          have h12 : c.pt.hom.toFunctor.map ((W3DescF c).map ThreeHom.e12) ≫ eqToHom (hobj .p2) =
              eqToHom (hobj .p1) ≫ (CSHom.sink (some s) none : (some s : CSCat S) ⟶ none) :=
            cs_eqToHom_comp c.pt.hom h1 (c.inr.left.toFunctor.map (TwoHom.e : (.f : TwoCat) ⟶ .t))
              (hobj .p1) (Functor.congr_obj hwr .f) (hobj .p2) hm
          exact eqToHom_conj_of_eq (C := CSCat S) (hobj .p1) (hobj .p2) h12
        | e02 =>
          have hm1 := cs_functor_eq_map hwl (TwoHom.e : (.f : TwoCat) ⟶ .t)
          have hm2 := cs_functor_eq_map hwr (TwoHom.e : (.f : TwoCat) ⟶ .t)
          have h12 : c.pt.hom.toFunctor.map ((W3DescF c).map ThreeHom.e12) ≫ eqToHom (hobj .p2) =
              eqToHom (hobj .p1) ≫ (CSHom.sink (some s) none : (some s : CSCat S) ⟶ none) :=
            cs_eqToHom_comp c.pt.hom h1 (c.inr.left.toFunctor.map (TwoHom.e : (.f : TwoCat) ⟶ .t))
              (hobj .p1) (Functor.congr_obj hwr .f) (hobj .p2) hm2
          have h02 : c.pt.hom.toFunctor.map ((W3DescF c).map ThreeHom.e02) ≫ eqToHom (hobj .p2) =
              eqToHom (hobj .p0) ≫ (CSHom.sink none none : (none : CSCat S) ⟶ none) := by
            have hcomp : (W3DescF c).map ThreeHom.e02 =
                (W3DescF c).map ThreeHom.e01 ≫ (W3DescF c).map ThreeHom.e12 :=
              (W3DescF c).map_comp ThreeHom.e01 ThreeHom.e12
            rw [hcomp]
            exact cs_comp_eq c.pt.hom ((W3DescF c).map ThreeHom.e01) ((W3DescF c).map ThreeHom.e12)
              (hobj .p0) (hobj .p1) (hobj .p2) hm1 h12
          exact eqToHom_conj_of_eq (C := CSCat S) (hobj .p0) (hobj .p2) h02))
    (fun c => by
      apply Over.OverMorphism.ext; apply Cat.Hom.ext
      refine Functor.hext (fun b => by cases b <;> rfl) (fun b₁ b₂ f => ?_)
      change TwoHom b₁ b₂ at f
      cases f with
      | id =>
        cases b₁
        · exact heq_of_eq (c.inl.left.toFunctor.map_id .f).symm
        · exact heq_of_eq (c.inl.left.toFunctor.map_id .t).symm
      | e => rfl)
    (fun c => by
      apply Over.OverMorphism.ext; apply Cat.Hom.ext
      have h1 : c.inl.left.toFunctor.obj .t = c.inr.left.toFunctor.obj .f :=
        Functor.congr_obj (congrArg (fun t => t.left.toFunctor) c.condition) .pt
      have hobj : ∀ b : TwoObj.{v},
          (W3DescF c).obj (inrF.obj b) = c.inr.left.toFunctor.obj b := by
        rintro (_ | _)
        · exact h1
        · rfl
      change inrF ⋙ W3DescF c = c.inr.left.toFunctor
      refine Functor.hext hobj (fun b₁ b₂ f => ?_)
      rw [← conj_eqToHom_iff_heq _ _ (hobj b₁) (hobj b₂)]
      change TwoHom b₁ b₂ at f
      cases f with
      | id =>
        have hid : c.inr.left.toFunctor.map (TwoHom.id b₁) = 𝟙 (c.inr.left.toFunctor.obj b₁) :=
          c.inr.left.toFunctor.map_id b₁
        rw [hid]
        cases b₁
        · exact eqToHom_id_trans (hobj .f) (hobj .f).symm
        · exact eqToHom_id_trans (hobj .t) (hobj .t).symm
      | e => simp [W3DescF, inrF])
    (fun c m hm1 hm2 => by
      apply Over.OverMorphism.ext; apply Cat.Hom.ext
      have h1 : inlF ⋙ m.left.toFunctor = c.inl.left.toFunctor :=
        congrArg (fun t => t.left.toFunctor) hm1
      have h2 : inrF ⋙ m.left.toFunctor = c.inr.left.toFunctor :=
        congrArg (fun t => t.left.toFunctor) hm2
      have hobj : ∀ i : ThreeObj.{v}, m.left.toFunctor.obj i = (W3DescF c).obj i := by
        rintro (_ | _ | _)
        · exact Functor.congr_obj h1 .f
        · exact Functor.congr_obj h1 .t
        · exact Functor.congr_obj h2 .t
      change m.left.toFunctor = W3DescF c
      refine Functor.hext hobj (fun i j f => ?_)
      rw [← conj_eqToHom_iff_heq _ _ (hobj i) (hobj j)]
      change ThreeHom i j at f
      cases f with
      | id =>
        have hid : m.left.toFunctor.map (ThreeHom.id i) = 𝟙 (m.left.toFunctor.obj i) :=
          m.left.toFunctor.map_id i
        rw [hid]
        cases i <;> exact eqToHom_id_trans (hobj _) (hobj _).symm
      | e01 =>
        have hm1' : m.left.toFunctor.map ThreeHom.e01 =
            eqToHom (Functor.congr_obj h1 .f) ≫ c.inl.left.toFunctor.map TwoHom.e ≫
              eqToHom (Functor.congr_obj h1 .t).symm := Functor.congr_hom h1 TwoHom.e
        rw [hm1']; rfl
      | e12 =>
        have hm2' : m.left.toFunctor.map ThreeHom.e12 =
            eqToHom (Functor.congr_obj h2 .f) ≫ c.inr.left.toFunctor.map TwoHom.e ≫
              eqToHom (Functor.congr_obj h2 .t).symm := Functor.congr_hom h2 TwoHom.e
        rw [hm2']; dsimp [W3DescF]
        rw [Category.assoc]
        exact eqToHom_trans_left (hobj .p1) _ (Functor.congr_obj h2 .f) _
      | e02 =>
        have hm1' : m.left.toFunctor.map ThreeHom.e01 =
            eqToHom (Functor.congr_obj h1 .f) ≫ c.inl.left.toFunctor.map TwoHom.e ≫
              eqToHom (Functor.congr_obj h1 .t).symm := Functor.congr_hom h1 TwoHom.e
        have hm2' : m.left.toFunctor.map ThreeHom.e12 =
            eqToHom (Functor.congr_obj h2 .f) ≫ c.inr.left.toFunctor.map TwoHom.e ≫
              eqToHom (Functor.congr_obj h2 .t).symm := Functor.congr_hom h2 TwoHom.e
        have hcomp : m.left.toFunctor.map ThreeHom.e02 =
            m.left.toFunctor.map ThreeHom.e01 ≫ m.left.toFunctor.map ThreeHom.e12 :=
          m.left.toFunctor.map_comp ThreeHom.e01 ThreeHom.e12
        rw [hcomp, hm1', hm2']; dsimp [W3DescF]
        exact eqToHom_comp_mid (hobj .p0) (Functor.congr_obj h1 .t).symm
          (Functor.congr_obj h2 .f) _ (hobj .p2).symm _ _)

/-! ### 8. Surjectivity of any exponentiable G : Q -> CSCat S on `some s` -/

lemma exponentiable_hits_some {Q : Cat.{v, v}} {S : Type v} (G : Q ⟶ CSCat S)
    (hExp : IsExponentiableFunctor G) (x : Q) (m : x ⟶ x)
    (hx : G.toFunctor.obj x = (none : CSCat S))
    (hm : G.toFunctor.map m ≫ eqToHom hx =
      eqToHom hx ≫ (CSHom.sink none none : (none : CSCat S) ⟶ none))
    (s : S) : ∃ a : Q, G.toFunctor.obj a = some s := by
  by_contra hno
  push Not at hno
  have : (Over.pullback G).IsLeftAdjoint := hExp
  have : (strictOverPullback G).IsLeftAdjoint :=
    Functor.isLeftAdjoint_of_iso (strictOverPullbackIso G)
  let hColim := isColimitOfPreserves (strictOverPullback G) (W3IsColimit S s)
  let Tag : Type v := ULift.{v} Bool
  let TOver : Over Q :=
    Over.mk (Cat.Hom.ofFunctor (C := Cat.of (Q × Discrete Tag))
      (CategoryTheory.Prod.fst Q (Discrete Tag)))
  let tagL : (strictOverPullback G).obj (W1 S s) ⟶ TOver :=
    Over.homMk
      (Cat.Hom.ofFunctor (C := Cat.of (StrictPB (W1 S s).hom G)) (D := Cat.of (Q × Discrete Tag))
        { obj := fun p => (p.sndObj, ⟨⟨false⟩⟩)
          map := fun k => (k.sndMap, 𝟙 _) })
      (by apply Cat.Hom.ext; exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl))
  let tagR : (strictOverPullback G).obj (W2 S s) ⟶ TOver :=
    Over.homMk
      (Cat.Hom.ofFunctor (C := Cat.of (StrictPB (W2 S s).hom G)) (D := Cat.of (Q × Discrete Tag))
        { obj := fun p => (p.sndObj, ⟨⟨true⟩⟩)
          map := fun k => (k.sndMap, 𝟙 _) })
      (by apply Cat.Hom.ext; exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl))
  have hEmpty : IsEmpty (StrictPB (W0 S s).hom G) :=
    ⟨fun p => hno p.sndObj p.eq.symm⟩
  let compCocone : Cocone (span (spanL S s) (spanR S s) ⋙ strictOverPullback G) :=
    { pt := TOver
      ι :=
        { app := fun
            | .none =>
                Over.homMk
                  (Cat.Hom.ofFunctor (C := Cat.of (StrictPB (W0 S s).hom G))
                    (D := Cat.of (Q × Discrete Tag))
                    { obj := fun p => hEmpty.elim p
                      map := fun {p} _ => hEmpty.elim p
                      map_id := fun p => hEmpty.elim p
                      map_comp := fun {p} _ _ => hEmpty.elim p })
                  (by
                    apply Cat.Hom.ext
                    exact Functor.hext (fun p => hEmpty.elim p) (fun p => hEmpty.elim p))
            | .some .left => tagL
            | .some .right => tagR
          naturality := fun {i j} f => by
            change WalkingSpan.Hom i j at f
            cases f with
            | id _ => simp
            | init _ =>
              apply Over.OverMorphism.ext; apply Cat.Hom.ext
              exact Functor.hext (fun p => hEmpty.elim p) (fun p => hEmpty.elim p) } }
  let desc : (strictOverPullback G).obj (W3 S s) ⟶ TOver := hColim.desc compCocone
  have hfacL : (strictOverPullback G).map (coconeInl S s) ≫ desc = tagL :=
    hColim.fac compCocone (some WalkingPair.left)
  have hfacR : (strictOverPullback G).map (coconeInr S s) ≫ desc = tagR :=
    hColim.fac compCocone (some WalkingPair.right)
  let p0 : StrictPB (W3 S s).hom G := ⟨.p0, x, hx.symm⟩
  let p2 : StrictPB (W3 S s).hom G := ⟨.p2, x, hx.symm⟩
  let edge : p0 ⟶ p2 :=
    ⟨ThreeHom.e02, m, eqToHom_conj_symm (C := CSCat S) hx hx hm⟩
  have hd0 : desc.left.toFunctor.obj p0 = (x, ⟨⟨false⟩⟩) :=
    Functor.congr_obj (congrArg (fun t => t.left.toFunctor) hfacL)
      (⟨.f, x, hx.symm⟩ : StrictPB (W1 S s).hom G)
  have hd2 : desc.left.toFunctor.obj p2 = (x, ⟨⟨true⟩⟩) :=
    Functor.congr_obj (congrArg (fun t => t.left.toFunctor) hfacR)
      (⟨.t, x, hx.symm⟩ : StrictPB (W2 S s).hom G)
  have hmor : (x, (⟨⟨false⟩⟩ : Discrete Tag)) ⟶ (x, (⟨⟨true⟩⟩ : Discrete Tag)) :=
    eqToHom hd0.symm ≫ desc.left.toFunctor.map edge ≫ eqToHom hd2
  have hbool : (⟨false⟩ : Tag) = ⟨true⟩ := Discrete.eq_of_hom hmor.2
  cases hbool

/-! ### 9. Main disproof via coequalizer in CatExp and Cantor's diagonal argument -/

theorem disproof_aux : ¬ IsLocallyPresentable.{v} CatExp.{v} := by
  intro hLP
  obtain ⟨κ, _, hCLP⟩ := IsLocallyPresentable.exists_cardinal CatExp.{v}
  have : HasColimitsOfSize.{v, v} CatExp.{v} := hCLP.toHasColimitsOfSize
  have : HasColimitsOfSize.{0, 0} CatExp.{v} := hasColimitsOfSizeShrink.{0, 0} CatExp.{v}
  let i0Exp : (⟨OneCat.{v}⟩ : CatExp.{v}) ⟶ ⟨TwoCat.{v}⟩ := ⟨i0Hom.{v}, i0_isExponentiable⟩
  let i1Exp : (⟨OneCat.{v}⟩ : CatExp.{v}) ⟶ ⟨TwoCat.{v}⟩ := ⟨i1Hom.{v}, i1_isExponentiable⟩
  let Q : CatExp.{v} := coequalizer i0Exp i1Exp
  let q : (⟨TwoCat.{v}⟩ : CatExp.{v}) ⟶ Q := coequalizer.π i0Exp i1Exp
  let S : Type v := Set Q.of
  let FSExp : (⟨TwoCat.{v}⟩ : CatExp.{v}) ⟶ ⟨CSCat S⟩ := ⟨FSHom S, FS_isExponentiable S⟩
  have hcond : i0Exp ≫ FSExp = i1Exp ≫ FSExp := Subtype.ext (i0_FS S)
  let barF : Q ⟶ ⟨CSCat S⟩ := coequalizer.desc FSExp hcond
  have hfac : q ≫ barF = FSExp := coequalizer.π_desc FSExp hcond
  let qH : TwoCat.{v} ⟶ Q.of := q.val
  let barFH : Q.of ⟶ CSCat S := barF.val
  have hq_eq : qH.toFunctor.obj .f = qH.toFunctor.obj .t := by
    have h := congrArg (fun t => t.val.toFunctor) (coequalizer.condition i0Exp i1Exp)
    exact Functor.congr_obj h .pt
  let x : Q.of := qH.toFunctor.obj .f
  let f : x ⟶ x := qH.toFunctor.map TwoHom.e ≫ eqToHom hq_eq.symm
  let m : x ⟶ x := f ≫ f
  have hfacF : qH.toFunctor ⋙ barFH.toFunctor = (FSHom S).toFunctor :=
    congrArg (fun t => t.val.toFunctor) hfac
  have hx : barFH.toFunctor.obj x = (none : CSCat S) := Functor.congr_obj hfacF .f
  have hf_map : barFH.toFunctor.map f ≫ eqToHom hx =
      eqToHom hx ≫ (CSHom.h : (none : CSCat S) ⟶ none) :=
    cs_comp_eqToHom barFH (qH.toFunctor.map (TwoHom.e : (.f : TwoCat) ⟶ .t)) hq_eq.symm
      hx (Functor.congr_obj hfacF .t) hx (cs_functor_eq_map hfacF (TwoHom.e : (.f : TwoCat) ⟶ .t))
  have hm_map : barFH.toFunctor.map m ≫ eqToHom hx =
      eqToHom hx ≫ (CSHom.sink none none : (none : CSCat S) ⟶ none) :=
    cs_comp_eq barFH f f hx hx hx hf_map hf_map
  let s0 : S := { a : Q.of | ∀ s : S, barFH.toFunctor.obj a = some s → a ∉ s }
  obtain ⟨a, ha⟩ := exponentiable_hits_some barFH barF.property x m hx hm_map s0
  have hnotin : a ∉ s0 := fun hmem => hmem s0 ha hmem
  have hin : a ∈ s0 := fun s hs => by
    have hss : s = s0 := Option.some.inj (hs.symm.trans ha)
    subst hss
    exact hnotin
  exact hnotin hin

end OMA.P_mo_514816

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514816.main) := fun h =>
  OMA.P_mo_514816.disproof_aux h.1
