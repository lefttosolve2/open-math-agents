import OMAStatements.S_mo_354741
import Mathlib

namespace OMA.P_mo_354741

open CategoryTheory
open OMA.S_mo_354741

private structure CompObj {C T : Type 1} [LargeCategory.{0} C] [LargeCategory.{0} T]
    (F : C ⥤ T) : Type 1 where
  base : T
  comp : ConnectedComponents (StructuredArrow base F)

private lemma mapConnectedComponents_id {C T : Type 1} [LargeCategory.{0} C] [LargeCategory.{0} T]
    (F : C ⥤ T) {t : T} (α : ConnectedComponents (StructuredArrow t F)) :
    (StructuredArrow.map (𝟙 t)).mapConnectedComponents α = α := by
  induction α using Quotient.inductionOn' with
  | h s =>
    change Quotient.mk'' ((StructuredArrow.map (𝟙 t)).obj s) = Quotient.mk'' s
    simp

private lemma mapConnectedComponents_comp {C T : Type 1} [LargeCategory.{0} C] [LargeCategory.{0} T]
    (F : C ⥤ T) {t₁ t₂ t₃ : T} (h₁ : t₁ ⟶ t₂) (h₂ : t₂ ⟶ t₃)
    (α : ConnectedComponents (StructuredArrow t₃ F)) :
    (StructuredArrow.map (h₁ ≫ h₂)).mapConnectedComponents α =
      (StructuredArrow.map h₁).mapConnectedComponents
        ((StructuredArrow.map h₂).mapConnectedComponents α) := by
  induction α using Quotient.inductionOn' with
  | h s =>
    change Quotient.mk'' ((StructuredArrow.map (h₁ ≫ h₂)).obj s) =
      Quotient.mk'' ((StructuredArrow.map h₁).obj ((StructuredArrow.map h₂).obj s))
    simp

private instance compCat {C T : Type 1} [LargeCategory.{0} C] [LargeCategory.{0} T]
    (F : C ⥤ T) : LargeCategory.{0} (CompObj F) where
  Hom x y :=
    { h : x.base ⟶ y.base // (StructuredArrow.map h).mapConnectedComponents y.comp = x.comp }
  id x := ⟨𝟙 x.base, mapConnectedComponents_id F x.comp⟩
  comp {x y z} f g := ⟨f.1 ≫ g.1, by
    rw [mapConnectedComponents_comp F f.1 g.1 z.comp, g.2, f.2]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

private def compProj {C T : Type 1} [LargeCategory.{0} C] [LargeCategory.{0} T]
    (F : C ⥤ T) : CompObj F ⥤ T where
  obj x := x.base
  map f := f.1

private def compInit {C T : Type 1} [LargeCategory.{0} C] [LargeCategory.{0} T]
    (F : C ⥤ T) : C ⥤ CompObj F where
  obj c := ⟨F.obj c, Quotient.mk'' (StructuredArrow.mk (𝟙 (F.obj c)))⟩
  map {c₁ c₂} g := ⟨F.map g, by
    change Quotient.mk'' ((StructuredArrow.map (F.map g)).obj (StructuredArrow.mk (𝟙 (F.obj c₂)))) =
      Quotient.mk'' (StructuredArrow.mk (𝟙 (F.obj c₁)))
    have hmor : StructuredArrow.mk (𝟙 (F.obj c₁)) ⟶
        (StructuredArrow.map (F.map g)).obj (StructuredArrow.mk (𝟙 (F.obj c₂))) :=
      StructuredArrow.homMk g (by simp)
    exact (Quotient.sound' (Zigzag.of_hom hmor)).symm⟩
  map_id c := Subtype.ext (F.map_id c)
  map_comp g₁ g₂ := Subtype.ext (F.map_comp g₁ g₂)

private lemma compInit_comp_compProj {C T : Type 1} [LargeCategory.{0} C] [LargeCategory.{0} T]
    (F : C ⥤ T) : compInit F ⋙ compProj F = F := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
  change F.map _ = eqToHom rfl ≫ F.map _ ≫ eqToHom rfl
  simp

private lemma discreteLift_ext {E B : Type 1} [LargeCategory.{0} E] [LargeCategory.{0} B]
    {P : E ⥤ B} {e : E} {b : B} {f : b ⟶ P.obj e} {l₁ l₂ : DiscreteLift P e b f}
    (hsrc : l₁.src = l₂.src) (hhom : HEq l₁.hom l₂.hom) : l₁ = l₂ := by
  cases l₁
  cases l₂
  simp only at hsrc hhom
  cases hsrc
  cases hhom
  rfl

private lemma compProj_isDiscreteFibration {C T : Type 1} [LargeCategory.{0} C]
    [LargeCategory.{0} T] (F : C ⥤ T) : IsDiscreteFibration (compProj F) := by
  intro e b f
  refine ⟨⟨⟨b, (StructuredArrow.map f).mapConnectedComponents e.comp⟩, rfl, ⟨f, rfl⟩,
    by change f = eqToHom rfl ≫ f; simp⟩, ?_⟩
  rintro ⟨⟨b₁, α₁⟩, h₁, ⟨f₁, hf₁⟩, hmap⟩
  change b₁ = b at h₁
  subst h₁
  have hf_eq : f₁ = f := by
    have : f₁ = 𝟙 b₁ ≫ f := by simpa [compProj] using hmap
    simpa [Category.id_comp] using this
  have hsrc : (⟨b₁, α₁⟩ : CompObj F) = ⟨b₁, (StructuredArrow.map f).mapConnectedComponents e.comp⟩ := by
    congr 1
    rw [← hf_eq]
    exact hf₁.symm
  refine discreteLift_ext hsrc ?_
  have h1 : ∀ (x y : CompObj F) (hxy : x = y) (u : x ⟶ e) (v : y ⟶ e),
      HEq u.1 v.1 → HEq u v := by
    rintro x _ rfl ⟨u, hu⟩ ⟨v, hv⟩ huv
    cases eq_of_heq huv
    rfl
  exact h1 _ _ hsrc ⟨f₁, hf₁⟩ ⟨f, rfl⟩ (heq_of_eq hf_eq)

private def componentToStructuredArrow {C T : Type 1} [LargeCategory.{0} C]
    [LargeCategory.{0} T] (F : C ⥤ T) (x : CompObj F) :
    x.comp.Component ⥤ StructuredArrow x (compInit F) where
  obj s :=
    StructuredArrow.mk (Y := s.obj.right) ⟨s.obj.hom, by
      change Quotient.mk'' ((StructuredArrow.map s.obj.hom).obj
        (StructuredArrow.mk (𝟙 (F.obj s.obj.right)))) = x.comp
      have hEq : (StructuredArrow.map s.obj.hom).obj
          (StructuredArrow.mk (𝟙 (F.obj s.obj.right))) = s.obj := by
        rw [StructuredArrow.eq_mk s.obj]
        simp
      rw [hEq]
      exact s.property⟩
  map {s₁ s₂} φ :=
    StructuredArrow.homMk φ.hom.right (Subtype.ext (by
      change s₁.obj.hom ≫ F.map φ.hom.right = s₂.obj.hom
      exact φ.hom.w))
  map_id s := by
    ext
    rfl
  map_comp φ₁ φ₂ := by
    ext
    rfl

private def structuredArrowToComponent {C T : Type 1} [LargeCategory.{0} C]
    [LargeCategory.{0} T] (F : C ⥤ T) (x : CompObj F) :
    StructuredArrow x (compInit F) ⥤ x.comp.Component where
  obj u := ⟨StructuredArrow.mk u.hom.1, by
    have hu := u.hom.2
    change Quotient.mk'' ((StructuredArrow.map u.hom.1).obj
      (StructuredArrow.mk (𝟙 (F.obj u.right)))) = x.comp at hu
    have hEq : (StructuredArrow.map u.hom.1).obj (StructuredArrow.mk (𝟙 (F.obj u.right))) =
        StructuredArrow.mk u.hom.1 := by
      let h : x.base ⟶ F.obj u.right := u.hom.1
      change StructuredArrow.mk (h ≫ 𝟙 (F.obj u.right)) = StructuredArrow.mk h
      rw [Category.comp_id]
    rw [← hEq]
    exact hu⟩
  map {u₁ u₂} ψ :=
    ObjectProperty.homMk (StructuredArrow.homMk ψ.right (congr_arg Subtype.val ψ.w))
  map_id u := by
    ext
    rfl
  map_comp ψ₁ ψ₂ := by
    ext
    rfl

private def componentEquivStructuredArrow {C T : Type 1} [LargeCategory.{0} C]
    [LargeCategory.{0} T] (F : C ⥤ T) (x : CompObj F) :
    x.comp.Component ≌ StructuredArrow x (compInit F) where
  functor := componentToStructuredArrow F x
  inverse := structuredArrowToComponent F x
  unitIso := NatIso.ofComponents
    (fun s =>
      { hom := ObjectProperty.homMk (StructuredArrow.homMk (𝟙 s.obj.right) (by
          change s.obj.hom ≫ F.map (𝟙 s.obj.right) = s.obj.hom
          simp))
        inv := ObjectProperty.homMk (StructuredArrow.homMk (𝟙 s.obj.right) (by
          change s.obj.hom ≫ F.map (𝟙 s.obj.right) = s.obj.hom
          simp))
        hom_inv_id := by
          ext
          change 𝟙 s.obj.right ≫ 𝟙 s.obj.right = 𝟙 s.obj.right
          simp
        inv_hom_id := by
          ext
          change 𝟙 s.obj.right ≫ 𝟙 s.obj.right = 𝟙 s.obj.right
          simp })
    (fun {s₁ s₂} φ => by
      ext
      change φ.hom.right ≫ 𝟙 s₂.obj.right = 𝟙 s₁.obj.right ≫ φ.hom.right
      simp)
  counitIso := NatIso.ofComponents
    (fun u =>
      { hom := StructuredArrow.homMk (𝟙 u.right) (Subtype.ext (by
          let h : x.base ⟶ F.obj u.right := u.hom.1
          change h ≫ F.map (𝟙 u.right) = h
          simp))
        inv := StructuredArrow.homMk (𝟙 u.right) (Subtype.ext (by
          let h : x.base ⟶ F.obj u.right := u.hom.1
          change h ≫ F.map (𝟙 u.right) = h
          simp))
        hom_inv_id := by
          ext
          change 𝟙 u.right ≫ 𝟙 u.right = 𝟙 u.right
          simp
        inv_hom_id := by
          ext
          change 𝟙 u.right ≫ 𝟙 u.right = 𝟙 u.right
          simp })
    (fun {u₁ u₂} ψ => by
      ext
      change ψ.right ≫ 𝟙 u₂.right = 𝟙 u₁.right ≫ ψ.right
      simp)
  functor_unitIso_comp s := by
    ext
    change 𝟙 s.obj.right ≫ 𝟙 s.obj.right = 𝟙 s.obj.right
    simp

private lemma compInit_final {C T : Type 1} [LargeCategory.{0} C] [LargeCategory.{0} T]
    (F : C ⥤ T) : (compInit F).Final where
  out x := isConnected_of_equivalent (componentEquivStructuredArrow F x)

private lemma discreteFibration_faithful {E D : Type 1} [LargeCategory.{0} E]
    [LargeCategory.{0} D] {R : E ⥤ D} (hR : IsDiscreteFibration R)
    {e₁ e₂ : E} {g₁ g₂ : e₁ ⟶ e₂} (hg : R.map g₁ = R.map g₂) : g₁ = g₂ := by
  obtain ⟨l, huniq⟩ := hR e₂ (R.obj e₁) (R.map g₁)
  have h1 : (⟨e₁, rfl, g₁, by simp⟩ : DiscreteLift R e₂ (R.obj e₁) (R.map g₁)) = l :=
    huniq _
  have h2 : (⟨e₁, rfl, g₂, by simp [hg]⟩ : DiscreteLift R e₂ (R.obj e₁) (R.map g₁)) = l :=
    huniq _
  have h12 : (⟨e₁, rfl, g₁, by simp⟩ : DiscreteLift R e₂ (R.obj e₁) (R.map g₁)) =
      ⟨e₁, rfl, g₂, by simp [hg]⟩ := h1.trans h2.symm
  cases h12
  rfl

private lemma discreteFibration_unique_obj {E D : Type 1} [LargeCategory.{0} E]
    [LargeCategory.{0} D] {R : E ⥤ D} (hR : IsDiscreteFibration R)
    {e e₁ e₂ : E} {b : D} {f : b ⟶ R.obj e}
    (h₁ : R.obj e₁ = b) (h₂ : R.obj e₂ = b)
    (g₁ : e₁ ⟶ e) (g₂ : e₂ ⟶ e)
    (hg₁ : R.map g₁ = eqToHom h₁ ≫ f) (hg₂ : R.map g₂ = eqToHom h₂ ≫ f) :
    e₁ = e₂ := by
  obtain ⟨l, huniq⟩ := hR e b f
  have hx₁ : (⟨e₁, h₁, g₁, hg₁⟩ : DiscreteLift R e b f) = l := huniq _
  have hx₂ : (⟨e₂, h₂, g₂, hg₂⟩ : DiscreteLift R e b f) = l := huniq _
  exact congr_arg DiscreteLift.src (hx₁.trans hx₂.symm)

private lemma orthogonality {A B E D : Type 1} [LargeCategory.{0} A] [LargeCategory.{0} B]
    [LargeCategory.{0} E] [LargeCategory.{0} D]
    (L : A ⥤ B) (R : E ⥤ D) (H : A ⥤ E) (G : B ⥤ D)
    [hL : L.Final] (hR : IsDiscreteFibration R) (hsq : L ⋙ G = H ⋙ R) :
    ∃! (K : B ⥤ E), L ⋙ K = H ∧ K ⋙ R = G := by
  have sq_obj : ∀ a : A, G.obj (L.obj a) = R.obj (H.obj a) :=
    fun a => congr_arg (fun F : A ⥤ D => F.obj a) hsq
  have sq_map : ∀ {a₁ a₂ : A} (f : a₁ ⟶ a₂),
      G.map (L.map f) ≫ eqToHom (sq_obj a₂) = eqToHom (sq_obj a₁) ≫ R.map (H.map f) := by
    intro a₁ a₂ f
    have hc := CategoryTheory.Functor.congr_hom hsq f
    simp only [Functor.comp_map] at hc
    rw [hc]
    simp [Category.assoc]
  let liftData : ∀ {b : B} (s : StructuredArrow b L),
      DiscreteLift R (H.obj s.right) (G.obj b) (G.map s.hom ≫ eqToHom (sq_obj s.right)) :=
    fun {b} s => (hR (H.obj s.right) (G.obj b) (G.map s.hom ≫ eqToHom (sq_obj s.right))).choose
  have liftObj_const : ∀ {b : B} (s₁ s₂ : StructuredArrow b L),
      (liftData s₁).src = (liftData s₂).src := by
    intro b s₁ s₂
    have : IsConnected (StructuredArrow b L) := hL.out b
    obtain ⟨e₀, he₀⟩ := constant_of_preserves_morphisms'
      (fun s : StructuredArrow b L => (liftData s).src) (by
        intro t₁ t₂ φ
        refine discreteFibration_unique_obj hR (liftData t₁).obj_eq (liftData t₂).obj_eq
          ((liftData t₁).hom ≫ H.map φ.right) (liftData t₂).hom ?_ (liftData t₂).map_eq
        rw [R.map_comp, (liftData t₁).map_eq, Category.assoc, Category.assoc, ← sq_map φ.right,
          ← Category.assoc (G.map t₁.hom), ← G.map_comp]
        have hw : t₁.hom ≫ L.map φ.right = t₂.hom := φ.w
        rw [hw])
    exact (he₀ s₁).trans (he₀ s₂).symm
  have : ∀ b : B, Nonempty (StructuredArrow b L) := fun b => (hL.out b).is_nonempty
  let Kobj : B → E := fun b => (liftData (Classical.arbitrary (StructuredArrow b L))).src
  have Kobj_eq : ∀ {b : B} (s : StructuredArrow b L), Kobj b = (liftData s).src :=
    fun s => liftObj_const _ s
  have R_Kobj : ∀ b : B, R.obj (Kobj b) = G.obj b :=
    fun b => (liftData (Classical.arbitrary (StructuredArrow b L))).obj_eq
  have Kobj_L : ∀ a : A, Kobj (L.obj a) = H.obj a := by
    intro a
    let s₀ : StructuredArrow (L.obj a) L := StructuredArrow.mk (𝟙 (L.obj a))
    rw [Kobj_eq s₀]
    refine discreteFibration_unique_obj hR (liftData s₀).obj_eq (sq_obj a).symm
      (liftData s₀).hom (𝟙 (H.obj a)) (liftData s₀).map_eq ?_
    simp [s₀]
  let rawMap : ∀ {b₁ b₂ : B} (g : b₁ ⟶ b₂),
      DiscreteLift R (Kobj b₂) (G.obj b₁) (G.map g ≫ eqToHom (R_Kobj b₂).symm) :=
    fun {b₁ b₂} g => (hR (Kobj b₂) (G.obj b₁) (G.map g ≫ eqToHom (R_Kobj b₂).symm)).choose
  have rawMap_obj : ∀ {b₁ b₂ : B} (g : b₁ ⟶ b₂), (rawMap g).src = Kobj b₁ := by
    intro b₁ b₂ g
    let s₂ : StructuredArrow b₂ L := Classical.arbitrary (StructuredArrow b₂ L)
    let s₁ : StructuredArrow b₁ L := StructuredArrow.mk (g ≫ s₂.hom)
    rw [Kobj_eq s₁]
    refine discreteFibration_unique_obj hR (rawMap g).obj_eq (liftData s₁).obj_eq
      ((rawMap g).hom ≫ eqToHom (Kobj_eq s₂) ≫ (liftData s₂).hom) (liftData s₁).hom ?_
      (liftData s₁).map_eq
    rw [R.map_comp, R.map_comp, (rawMap g).map_eq, (liftData s₂).map_eq]
    simp [s₁, Category.assoc]
  let Kmap : ∀ {b₁ b₂ : B}, (b₁ ⟶ b₂) → (Kobj b₁ ⟶ Kobj b₂) :=
    fun g => eqToHom (rawMap_obj g).symm ≫ (rawMap g).hom
  have R_Kmap : ∀ {b₁ b₂ : B} (g : b₁ ⟶ b₂),
      R.map (Kmap g) = eqToHom (R_Kobj b₁) ≫ G.map g ≫ eqToHom (R_Kobj b₂).symm := by
    intro b₁ b₂ g
    simp only [Kmap, R.map_comp, (rawMap g).map_eq, eqToHom_map, eqToHom_trans_assoc]
  let K : B ⥤ E :=
    { obj := Kobj
      map := @Kmap
      map_id := fun b => discreteFibration_faithful hR (by simp [R_Kmap])
      map_comp := fun {b₁ b₂ b₃} g₁ g₂ => discreteFibration_faithful hR (by
        simp [R_Kmap, Category.assoc]) }
  have hKR : K ⋙ R = G := by
    refine CategoryTheory.Functor.ext R_Kobj (fun b₁ b₂ g => ?_)
    simp [K, R_Kmap]
  have hLK : L ⋙ K = H := by
    refine CategoryTheory.Functor.ext Kobj_L (fun a₁ a₂ f => ?_)
    refine discreteFibration_faithful hR ?_
    change R.map (Kmap (L.map f)) = R.map (eqToHom (Kobj_L a₁) ≫ H.map f ≫ eqToHom (Kobj_L a₂).symm)
    rw [R_Kmap, R.map_comp, R.map_comp, eqToHom_map, eqToHom_map]
    have h1 := sq_map f
    have h2 : eqToHom (R_Kobj (L.obj a₁)) ≫ G.map (L.map f) ≫ eqToHom (R_Kobj (L.obj a₂)).symm =
        eqToHom (R_Kobj (L.obj a₁)) ≫ (G.map (L.map f) ≫ eqToHom (sq_obj a₂)) ≫
          eqToHom ((sq_obj a₂).symm.trans (R_Kobj (L.obj a₂)).symm) := by
      simp [Category.assoc]
    rw [h2, h1]
    simp [Category.assoc]
  refine ⟨K, ⟨hLK, hKR⟩, fun K' ⟨hLK', hKR'⟩ => ?_⟩
  have hK'obj : ∀ b : B, K'.obj b = K.obj b := by
    intro b
    let s : StructuredArrow b L := Classical.arbitrary (StructuredArrow b L)
    change K'.obj b = (liftData s).src
    have hR'b : R.obj (K'.obj b) = G.obj b := congr_arg (fun F : B ⥤ D => F.obj b) hKR'
    have hL's : K'.obj (L.obj s.right) = H.obj s.right :=
      congr_arg (fun F : A ⥤ E => F.obj s.right) hLK'
    refine discreteFibration_unique_obj hR hR'b (liftData s).obj_eq
      (K'.map s.hom ≫ eqToHom hL's) (liftData s).hom ?_ (liftData s).map_eq
    have hK'map := CategoryTheory.Functor.congr_hom hKR' s.hom
    rw [R.map_comp, eqToHom_map]
    simp only [Functor.comp_map] at hK'map
    rw [hK'map]
    simp [Category.assoc]
  refine CategoryTheory.Functor.ext hK'obj (fun b₁ b₂ g => ?_)
  refine discreteFibration_faithful hR ?_
  have hK'map := CategoryTheory.Functor.congr_hom hKR' g
  have hKmap := CategoryTheory.Functor.congr_hom hKR g
  simp only [Functor.comp_map] at hK'map hKmap
  rw [R.map_comp, R.map_comp, eqToHom_map, eqToHom_map, hK'map, hKmap]
  simp [Category.assoc]

end OMA.P_mo_354741

theorem OMA.solution : type_of% @OMA.S_mo_354741.main :=
  ⟨fun _ _ _ _ F =>
    ⟨OMA.P_mo_354741.CompObj F, OMA.P_mo_354741.compCat F,
      OMA.P_mo_354741.compInit F, OMA.P_mo_354741.compProj F,
      OMA.P_mo_354741.compInit_final F, OMA.P_mo_354741.compProj_isDiscreteFibration F,
      OMA.P_mo_354741.compInit_comp_compProj F⟩,
   fun _ _ _ _ _ _ _ _ L R H G hL hR hsq =>
    @OMA.P_mo_354741.orthogonality _ _ _ _ _ _ _ _ L R H G hL hR hsq⟩
