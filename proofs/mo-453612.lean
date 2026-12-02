import OMAStatements.S_mo_453612
import Mathlib

namespace W270

open CategoryTheory Limits

universe v u v' u'

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] {ℬ : ObjectProperty 𝒜}

structure Pres (ℬ : ObjectProperty 𝒜) (X : 𝒜) where
  B1 : 𝒜
  B0 : 𝒜
  f : B1 ⟶ B0
  g : B0 ⟶ X
  w : f ≫ g = 0
  h1 : ℬ B1
  h0 : ℬ B0
  epi : Epi g
  ex : (ShortComplex.mk f g w).Exact

noncomputable def pr (X : (OMA.S_mo_453612.presented ℬ).FullSubcategory) : Pres ℬ X.obj :=
  Classical.choice (by
    obtain ⟨B1, B0, f, g, w, h1, h0, he, ex⟩ := X.property
    exact ⟨⟨B1, B0, f, g, w, h1, h0, he, ex⟩⟩)

variable {𝒟 : Type u'} [Category.{v'} 𝒟] [Preadditive 𝒟] [HasCokernels 𝒟]

abbrev bo (b : 𝒜) (hb : ℬ b) : ℬ.FullSubcategory := ⟨b, hb⟩

abbrev Fm (F : ℬ.FullSubcategory ⥤+ 𝒟) {b c : 𝒜} (hb : ℬ b) (hc : ℬ c) (m : b ⟶ c) :
    F.obj.obj (bo b hb) ⟶ F.obj.obj (bo c hc) :=
  F.obj.map (ObjectProperty.homMk m)

lemma Fm_comp (F : ℬ.FullSubcategory ⥤+ 𝒟) {b c d : 𝒜} (hb : ℬ b) (hc : ℬ c) (hd : ℬ d)
    (m : b ⟶ c) (m' : c ⟶ d) : Fm F hb hc m ≫ Fm F hc hd m' = Fm F hb hd (m ≫ m') := by
  simp only [Fm, ← Functor.map_comp]
  rfl

lemma Fm_add (F : ℬ.FullSubcategory ⥤+ 𝒟) {b c : 𝒜} (hb : ℬ b) (hc : ℬ c)
    (m m' : b ⟶ c) : Fm F hb hc (m + m') = Fm F hb hc m + Fm F hb hc m' := by
  have : F.obj.Additive := F.property
  simp only [Fm, ← Functor.map_add]
  rfl

lemma Fm_sub (F : ℬ.FullSubcategory ⥤+ 𝒟) {b c : 𝒜} (hb : ℬ b) (hc : ℬ c)
    (m m' : b ⟶ c) : Fm F hb hc (m - m') = Fm F hb hc m - Fm F hb hc m' := by
  have : F.obj.Additive := F.property
  simp only [Fm, ← Functor.map_sub]
  rfl

lemma Fm_zero (F : ℬ.FullSubcategory ⥤+ 𝒟) {b c : 𝒜} (hb : ℬ b) (hc : ℬ c) :
    Fm F hb hc (0 : b ⟶ c) = 0 := by
  have : F.obj.Additive := F.property
  rw [← Functor.map_zero F.obj (bo b hb) (bo c hc)]
  rfl

lemma Fm_id (F : ℬ.FullSubcategory ⥤+ 𝒟) {b : 𝒜} (hb : ℬ b) :
    Fm F hb hb (𝟙 b) = 𝟙 _ := by
  rw [← F.obj.map_id]
  rfl

lemma ck_ext {A B W : 𝒟} {f : A ⟶ B} {k l : cokernel f ⟶ W}
    (h : cokernel.π f ≫ k = cokernel.π f ≫ l) : k = l := (cancel_epi _).1 h

noncomputable abbrev Lo (F : ℬ.FullSubcategory ⥤+ 𝒟) {Y : 𝒜} (q : Pres ℬ Y) : 𝒟 :=
  cokernel (Fm F q.h1 q.h0 q.f)

lemma uniq (hproj : ∀ X, ℬ X → Projective X) (F : ℬ.FullSubcategory ⥤+ 𝒟) {Y b : 𝒜}
    (q : Pres ℬ Y) (hb : ℬ b) (h h' : b ⟶ q.B0) (e : h ≫ q.g = h' ≫ q.g) :
    Fm F hb q.h0 h ≫ cokernel.π (Fm F q.h1 q.h0 q.f) =
      Fm F hb q.h0 h' ≫ cokernel.π (Fm F q.h1 q.h0 q.f) := by
  have := hproj b hb
  have hz : (h - h') ≫ q.g = 0 := by rw [Preadditive.sub_comp, e, sub_self]
  have hk := q.ex.liftFromProjective_comp (h - h') hz
  rw [← sub_eq_zero, ← Preadditive.sub_comp, ← Fm_sub]
  rw [← hk]
  rw [← Fm_comp F hb q.h1 q.h0, Category.assoc, cokernel.condition, comp_zero]

noncomputable def E (hproj : ∀ X, ℬ X → Projective X) (F : ℬ.FullSubcategory ⥤+ 𝒟) {Y b : 𝒜}
    (q : Pres ℬ Y) (hb : ℬ b) (v : b ⟶ Y) : F.obj.obj (bo b hb) ⟶ Lo F q :=
  haveI := q.epi
  haveI := hproj b hb
  Fm F hb q.h0 (Projective.factorThru v q.g) ≫ cokernel.π _

lemma E_spec (hproj : ∀ X, ℬ X → Projective X) (F : ℬ.FullSubcategory ⥤+ 𝒟) {Y b : 𝒜}
    (q : Pres ℬ Y) (hb : ℬ b) (v : b ⟶ Y) (h : b ⟶ q.B0) (e : h ≫ q.g = v) :
    E hproj F q hb v = Fm F hb q.h0 h ≫ cokernel.π _ := by
  have := q.epi
  have := hproj b hb
  unfold E
  apply uniq hproj
  rw [Projective.factorThru_comp, e]

lemma E_comp (hproj : ∀ X, ℬ X → Projective X) (F : ℬ.FullSubcategory ⥤+ 𝒟) {Y b c : 𝒜}
    (q : Pres ℬ Y) (hb : ℬ b) (hc : ℬ c) (m : c ⟶ b) (v : b ⟶ Y) :
    E hproj F q hc (m ≫ v) = Fm F hc hb m ≫ E hproj F q hb v := by
  have := q.epi
  have := hproj b hb
  rw [E_spec hproj F q hb v (Projective.factorThru v q.g) (Projective.factorThru_comp _ _),
    ← Category.assoc, Fm_comp]
  apply E_spec
  rw [Category.assoc, Projective.factorThru_comp]

lemma E_add (hproj : ∀ X, ℬ X → Projective X) (F : ℬ.FullSubcategory ⥤+ 𝒟) {Y b : 𝒜}
    (q : Pres ℬ Y) (hb : ℬ b) (v v' : b ⟶ Y) :
    E hproj F q hb (v + v') = E hproj F q hb v + E hproj F q hb v' := by
  have := q.epi
  have := hproj b hb
  rw [E_spec hproj F q hb v (Projective.factorThru v q.g) (Projective.factorThru_comp _ _),
    E_spec hproj F q hb v' (Projective.factorThru v' q.g) (Projective.factorThru_comp _ _),
    ← Preadditive.add_comp, ← Fm_add]
  apply E_spec
  rw [Preadditive.add_comp, Projective.factorThru_comp, Projective.factorThru_comp]

lemma E_zero (hproj : ∀ X, ℬ X → Projective X) (F : ℬ.FullSubcategory ⥤+ 𝒟) {Y b : 𝒜}
    (q : Pres ℬ Y) (hb : ℬ b) : E hproj F q hb (0 : b ⟶ Y) = 0 := by
  rw [E_spec hproj F q hb 0 0 (zero_comp), Fm_zero, zero_comp]

lemma E_g (hproj : ∀ X, ℬ X → Projective X) (F : ℬ.FullSubcategory ⥤+ 𝒟) {Y : 𝒜}
    (q : Pres ℬ Y) : E hproj F q q.h0 q.g = cokernel.π _ := by
  rw [E_spec hproj F q q.h0 q.g (𝟙 _) (Category.id_comp _), Fm_id, Category.id_comp]


variable (hproj : ∀ X, ℬ X → Projective X) (F : ℬ.FullSubcategory ⥤+ 𝒟)

noncomputable def Lmap {X Y : (OMA.S_mo_453612.presented ℬ).FullSubcategory} (u : X ⟶ Y) :
    Lo F (pr X) ⟶ Lo F (pr Y) :=
  cokernel.desc _ (E hproj F (pr Y) (pr X).h0 ((pr X).g ≫ u.hom)) (by
    rw [← E_comp, ← Category.assoc, (pr X).w, zero_comp, E_zero])

lemma π_Lmap {X Y : (OMA.S_mo_453612.presented ℬ).FullSubcategory} (u : X ⟶ Y) :
    cokernel.π _ ≫ Lmap hproj F u = E hproj F (pr Y) (pr X).h0 ((pr X).g ≫ u.hom) :=
  cokernel.π_desc _ _ _

lemma E_Lmap {X Y : (OMA.S_mo_453612.presented ℬ).FullSubcategory} (u : X ⟶ Y) {b : 𝒜}
    (hb : ℬ b) (v : b ⟶ X.obj) :
    E hproj F (pr X) hb v ≫ Lmap hproj F u = E hproj F (pr Y) hb (v ≫ u.hom) := by
  have := (pr X).epi
  have := hproj b hb
  rw [E_spec hproj F (pr X) hb v (Projective.factorThru v (pr X).g)
    (Projective.factorThru_comp _ _), Category.assoc, π_Lmap, ← E_comp,
    ← Category.assoc, Projective.factorThru_comp]


noncomputable def LF : (OMA.S_mo_453612.presented ℬ).FullSubcategory ⥤ 𝒟 where
  obj X := Lo F (pr X)
  map u := Lmap hproj F u
  map_id X := by
    apply ck_ext
    rw [π_Lmap]
    simp only [ObjectProperty.FullSubcategory.id_hom, Category.comp_id, E_g]
  map_comp u u' := by
    apply ck_ext
    rw [π_Lmap, ← Category.assoc, π_Lmap, E_Lmap]
    simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc]

instance : (LF hproj F).Additive where
  map_add {X Y u u'} := by
    apply ck_ext
    change cokernel.π _ ≫ Lmap hproj F (u + u') =
      cokernel.π _ ≫ (Lmap hproj F u + Lmap hproj F u')
    rw [Preadditive.comp_add, π_Lmap, π_Lmap, π_Lmap, ← E_add]
    congr 1
    rw [← Preadditive.comp_add]
    rfl

noncomputable def LFa : (OMA.S_mo_453612.presented ℬ).FullSubcategory ⥤+ 𝒟 :=
  AdditiveFunctor.of (LF hproj F)


open OMA.S_mo_453612 in
noncomputable def eta [ℬ.ContainsZero] :
    F ⟶ (restriction ℬ 𝒟).obj (LFa hproj F) :=
  ObjectProperty.homMk
    { app := fun B => E hproj F (pr ((ObjectProperty.ιOfLE (le_presented ℬ)).obj B))
          B.property (𝟙 B.obj)
      naturality := by
        intro B B' m
        change F.obj.map m ≫ _ = _ ≫ Lmap hproj F _
        rw [E_Lmap]
        have h1 := E_comp hproj F (pr ((ObjectProperty.ιOfLE (le_presented ℬ)).obj B'))
          B'.property B.property m.hom (𝟙 B'.obj)
        rw [Category.comp_id] at h1
        simp only [ObjectProperty.ιOfLE_map, ObjectProperty.homMk_hom, Category.id_comp]
        exact h1.symm }


section beta
open OMA.S_mo_453612
variable [ℬ.ContainsZero] {G : (presented ℬ).FullSubcategory ⥤+ 𝒟}
  (α : F ⟶ (restriction ℬ 𝒟).obj G)

noncomputable def ga (Y : (presented ℬ).FullSubcategory) {b : 𝒜} (hb : ℬ b) (v : b ⟶ Y.obj) :
    F.obj.obj (bo b hb) ⟶ G.obj.obj Y :=
  α.hom.app (bo b hb) ≫
    G.obj.map (ObjectProperty.homMk v : (ObjectProperty.ιOfLE (le_presented ℬ)).obj (bo b hb) ⟶ Y)

lemma ga_comp (Y : (presented ℬ).FullSubcategory) {b c : 𝒜} (hb : ℬ b) (hc : ℬ c)
    (m : c ⟶ b) (v : b ⟶ Y.obj) :
    Fm F hc hb m ≫ ga F α Y hb v = ga F α Y hc (m ≫ v) := by
  unfold ga
  have := α.hom.naturality (ObjectProperty.homMk m : bo c hc ⟶ bo b hb)
  erw [← Category.assoc, this, Category.assoc, ← G.obj.map_comp]
  rfl

noncomputable def βapp (Y : (presented ℬ).FullSubcategory) : Lo F (pr Y) ⟶ G.obj.obj Y :=
  cokernel.desc _ (ga F α Y (pr Y).h0 (pr Y).g) (by
    have : G.obj.Additive := G.property
    rw [ga_comp, (pr Y).w]
    unfold ga
    rw [show (ObjectProperty.homMk 0 : (ObjectProperty.ιOfLE (le_presented ℬ)).obj
      (bo (pr Y).B1 (pr Y).h1) ⟶ Y) = 0 from rfl, Functor.map_zero]
    exact comp_zero)

lemma E_β (Y : (presented ℬ).FullSubcategory) {b : 𝒜} (hb : ℬ b) (v : b ⟶ Y.obj) :
    E hproj F (pr Y) hb v ≫ βapp F α Y = ga F α Y hb v := by
  have := (pr Y).epi
  have := hproj b hb
  rw [E_spec hproj F (pr Y) hb v (Projective.factorThru v (pr Y).g)
    (Projective.factorThru_comp _ _), Category.assoc, βapp, cokernel.π_desc, ga_comp,
    Projective.factorThru_comp]

noncomputable def β : LFa hproj F ⟶ G :=
  ObjectProperty.homMk
    { app := fun Y => βapp F α Y
      naturality := by
        intro X Y u
        apply ck_ext
        change cokernel.π _ ≫ Lmap hproj F u ≫ _ = _
        rw [← Category.assoc, π_Lmap, E_β]
        erw [← Category.assoc, βapp, cokernel.π_desc]
        unfold ga
        erw [Category.assoc, ← G.obj.map_comp]
        rfl }


lemma eta_β : eta hproj F ≫ (restriction ℬ 𝒟).map (β hproj F α) = α := by
  ext B
  change E hproj F (pr ((ObjectProperty.ιOfLE (le_presented ℬ)).obj B)) B.property (𝟙 B.obj) ≫
    βapp F α ((ObjectProperty.ιOfLE (le_presented ℬ)).obj B) = α.hom.app B
  rw [E_β]
  unfold ga
  erw [show (ObjectProperty.homMk (𝟙 B.obj) : (ObjectProperty.ιOfLE (le_presented ℬ)).obj
      (bo B.obj B.property) ⟶ (ObjectProperty.ιOfLE (le_presented ℬ)).obj B) = 𝟙 _ from rfl,
    G.obj.map_id, Category.comp_id]

lemma β_uniq (b' : LFa hproj F ⟶ G)
    (hb' : eta hproj F ≫ (restriction ℬ 𝒟).map b' = α) : b' = β hproj F α := by
  ext Y
  apply ck_ext
  change cokernel.π _ ≫ b'.hom.app Y = cokernel.π _ ≫ βapp F α Y
  erw [βapp, cokernel.π_desc]
  rw [← E_g hproj F (pr Y)]
  have e1 := E_Lmap hproj F (X := (ObjectProperty.ιOfLE (le_presented ℬ)).obj
    (bo (pr Y).B0 (pr Y).h0)) (Y := Y) (ObjectProperty.homMk (pr Y).g) (pr Y).h0 (𝟙 _)
  rw [Category.id_comp] at e1
  erw [← e1, Category.assoc]
  have n1 := b'.hom.naturality (X := (ObjectProperty.ιOfLE (le_presented ℬ)).obj
    (bo (pr Y).B0 (pr Y).h0)) (Y := Y) (ObjectProperty.homMk (pr Y).g)
  erw [n1, ← Category.assoc]
  have h2 := congrArg (fun t => t.hom.app (bo (pr Y).B0 (pr Y).h0)) hb'
  unfold ga
  exact congrArg (fun t => t ≫ G.obj.map (ObjectProperty.homMk (pr Y).g :
    (ObjectProperty.ιOfLE (le_presented ℬ)).obj (bo (pr Y).B0 (pr Y).h0) ⟶ Y)) h2

end beta

end W270

theorem OMA.solution : type_of% @OMA.S_mo_453612.main := by
  intro 𝒜 _ _ ℬ _ _ hproj 𝒟 _ _ _ _
  rw [CategoryTheory.isRightAdjoint_iff_hasInitial_structuredArrow]
  intro F
  exact CategoryTheory.Limits.IsInitial.hasInitial
    (CategoryTheory.Limits.IsInitial.ofUniqueHom
      (X := CategoryTheory.StructuredArrow.mk (W270.eta hproj F))
      (fun A => CategoryTheory.StructuredArrow.homMk (W270.β hproj F A.hom)
        (W270.eta_β hproj F A.hom))
      (fun A s => by
        ext1
        exact W270.β_uniq hproj F A.hom s.right (CategoryTheory.StructuredArrow.w s)))

