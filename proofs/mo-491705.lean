import OMAStatements.S_mo_491705

/-!
# Proof for MathOverflow #491705: Factorizer of a Natural Transformation

We prove all parts of `OMA.S_mo_491705.main` using only standard axioms
`[propext, Classical.choice, Quot.sound]`:
1. Explicit equivalences `Fact φ ≌ CommaPullback φ` and `Fact φ ≌ ArrowPullback φ`.
2. Explicit bijection `(E ⥤ Fact φ) ≃ BiLaxCone E φ`.
3. Concrete finite counterexample on the walking parallel pair showing
   `¬ Nonempty (Fact φ ≌ BareCommaFiberProd F G)`.
4. Initial and terminal collapses: `Fact φ ≌ Comma (𝟭 D) G` when every `F.obj c` is initial, and
   `Fact φ ≌ Comma F (𝟭 D)` when every `G.obj c` is terminal.
5. General poset-indexed bi-lax limit equivalence `PosetBiLaxLim S ≌ PosetCommaPullback S`,
   initial/terminal collapses, and exact `TwoPoset` specialization
   `PosetBiLaxLim (twoPosetSystem φ) ≌ Fact φ`.
-/

namespace OMA.S_mo_491705_Proof

open CategoryTheory
open OMA.S_mo_491705

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! ### Extensionality Lemmas for Morphism Structures -/

private lemma StrictPullbackHom.ext {A : Type u₁} [Category.{v₁} A]
    {A' : Type u₂} [Category.{v₂} A'] {B : Type u₃} [Category.{v₃} B]
    {P : A ⥤ B} {Q : A' ⥤ B} {X Y : StrictPullback P Q}
    {f g : StrictPullbackHom X Y} (h₁ : f.fst = g.fst) (h₂ : f.snd = g.snd) : f = g := by
  cases f; cases g; cases h₁; cases h₂; rfl

private lemma FactHom.ext {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F G : C ⥤ D} {φ : F ⟶ G} {X Y : Fact φ}
    {f g : FactHom X Y} (h₁ : f.left = g.left) (h₂ : f.mid = g.mid) : f = g := by
  cases f; cases g; cases h₁; cases h₂; rfl

private lemma CompPairHom.ext {D : Type u₂} [Category.{v₂} D] {X Y : CompPair D}
    {f g : CompPairHom X Y} (h₁ : f.u = g.u) (h₂ : f.v = g.v) (h₃ : f.w = g.w) : f = g := by
  cases f; cases g; cases h₁; cases h₂; cases h₃; rfl

private lemma PiHom.ext {P : Type u} {C : P → Type u₁} [∀ p, Category.{v₁} (C p)]
    {X Y : PiObj C} {f g : PiHom X Y} (h : ∀ p, f.app p = g.app p) : f = g := by
  cases f; cases g; congr 1; funext p; exact h p

private lemma PosetBiLaxLimHom.ext {P : Type u} [PartialOrder P]
    {S : PosetNatSystem.{u, u₁, v₁} P} {X Y : PosetBiLaxLim S}
    {f g : PosetBiLaxLimHom X Y} (h : ∀ p, f.comp p = g.comp p) : f = g := by
  cases f; cases g; congr 1; funext p; exact h p

private lemma PosetLeftLaxLimHom.ext {P : Type u} [PartialOrder P]
    {S : PosetNatSystem.{u, u₁, v₁} P} {X Y : PosetLeftLaxLim S}
    {f g : PosetLeftLaxLimHom X Y} (h : ∀ p, f.comp p = g.comp p) : f = g := by
  cases f; cases g; congr 1; funext p; exact h p

private lemma PosetRightLaxLimHom.ext {P : Type u} [PartialOrder P]
    {S : PosetNatSystem.{u, u₁, v₁} P} {X Y : PosetRightLaxLim S}
    {f g : PosetRightLaxLimHom X Y} (h : ∀ p, f.comp p = g.comp p) : f = g := by
  cases f; cases g; congr 1; funext p; exact h p

private lemma PosetDiagConeHom.ext {P : Type u} [PartialOrder P]
    {S : PosetNatSystem.{u, u₁, v₁} P} {X Y : PosetDiagCone S}
    {f g : PosetDiagConeHom X Y} (h₁ : ∀ p, f.compL p = g.compL p)
    (h₂ : ∀ p, f.compR p = g.compR p) : f = g := by
  cases f; cases g; congr 1; funext p; exact h₁ p; funext p; exact h₂ p

/-! ### Helper `eqToHom` Lemmas -/

private lemma map_eqToHom' {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    (F : A ⥤ B) {x y : A} (h : x = y) :
    F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  subst h; simp

private lemma eqToHom_comp_eqToHom {A : Type u₁} [Category.{v₁} A] {x y z : A}
    (h₁ : x = y) (h₂ : y = z) :
    eqToHom h₁ ≫ eqToHom h₂ = eqToHom (h₁.trans h₂) := by
  subst h₁; subst h₂; simp

private lemma eqToHom_cancel_left {A : Type u₁} [Category.{v₁} A] {x y : A} (h : x = y) :
    eqToHom h ≫ eqToHom h.symm = 𝟙 x := by
  subst h; simp

private lemma eqToHom_prod_fst' {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {x y : C × D} (h : x = y) :
    (eqToHom h).1 = eqToHom (congrArg Prod.fst h) := by
  subst h; rfl

private lemma eqToHom_prod_snd' {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {x y : C × D} (h : x = y) :
    (eqToHom h).2 = eqToHom (congrArg Prod.snd h) := by
  subst h; rfl

private lemma eqToHom_comma_left {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] {T : Type u₃} [Category.{v₃} T]
    {L : A ⥤ T} {R : B ⥤ T} {X Y : Comma L R} (h : X = Y) :
    (eqToHom h).left = eqToHom (congrArg Comma.left h) := by
  subst h; rfl

private lemma eqToHom_comma_right {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] {T : Type u₃} [Category.{v₃} T]
    {L : A ⥤ T} {R : B ⥤ T} {X Y : Comma L R} (h : X = Y) :
    (eqToHom h).right = eqToHom (congrArg Comma.right h) := by
  subst h; rfl

private lemma comma_hom_eq_of_eq {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] {T : Type u₃} [Category.{v₃} T]
    {L : A ⥤ T} {R : B ⥤ T} {X Y : Comma L R} (h : X = Y) :
    eqToHom (congrArg (fun Z : Comma L R => L.obj Z.left) h.symm) ≫ X.hom ≫
      eqToHom (congrArg (fun Z : Comma L R => R.obj Z.right) h) = Y.hom := by
  subst h; simp

private lemma eqToHom_arrow_left {D : Type u₂} [Category.{v₂} D]
    {X Y : Arrow D} (h : X = Y) :
    (eqToHom h).left = eqToHom (congrArg Comma.left h) := by
  subst h; rfl

private lemma eqToHom_arrow_right {D : Type u₂} [Category.{v₂} D]
    {X Y : Arrow D} (h : X = Y) :
    (eqToHom h).right = eqToHom (congrArg Comma.right h) := by
  subst h; rfl

private lemma arrow_hom_eq_of_eq {D : Type u₂} [Category.{v₂} D]
    {X Y : Arrow D} (h : X = Y) :
    eqToHom (congrArg Comma.left h.symm) ≫ X.hom ≫
      eqToHom (congrArg Comma.right h) = Y.hom := by
  subst h; simp

private lemma eqToHom_piObj_app' {P : Type u} {C : P → Type u₁} [∀ p, Category.{v₁} (C p)]
    {X Y : PiObj C} (h : X = Y) (p : P) :
    (eqToHom h).app p = eqToHom (congrFun (congrArg PiObj.val h) p) := by
  subst h; rfl

private lemma eqToHom_posetDiag_compL {P : Type u} [PartialOrder P]
    {S : PosetNatSystem.{u, u₁, v₁} P} {X Y : PosetDiagCone S} (h : X = Y) (p : P) :
    (eqToHom h).compL p = eqToHom (congrFun (congrArg PosetDiagCone.objL h) p) := by
  subst h; rfl

private lemma eqToHom_posetDiag_compR {P : Type u} [PartialOrder P]
    {S : PosetNatSystem.{u, u₁, v₁} P} {X Y : PosetDiagCone S} (h : X = Y) (p : P) :
    (eqToHom h).compR p = eqToHom (congrFun (congrArg PosetDiagCone.objR h) p) := by
  subst h; rfl

private lemma posetDiagCone_hom_eq_of_eq {P : Type u} [PartialOrder P]
    {S : PosetNatSystem.{u, u₁, v₁} P} {X Y : PosetDiagCone S} (h : X = Y)
    {p q : P} (hpq : p < q) :
    eqToHom (congrArg (fun Z : PosetDiagCone S => (S.F hpq).obj (Z.objL p)) h.symm) ≫
      X.hom hpq ≫
      eqToHom (congrArg (fun Z : PosetDiagCone S => (S.G hpq).obj (Z.objR p)) h) =
      Y.hom hpq := by
  subst h; simp

private lemma eqToHom_sq_flip {A : Type u₁} [Category.{v₁} A]
    {x₁ y₁ x₂ y₂ : A} {f : x₁ ⟶ x₂} {g : y₁ ⟶ y₂} (h₁ : x₁ = y₁) (h₂ : x₂ = y₂)
    (hsq : f ≫ eqToHom h₂ = eqToHom h₁ ≫ g) :
    eqToHom h₁.symm ≫ f = g ≫ eqToHom h₂.symm := by
  subst h₁; subst h₂; simpa using hsq

/-! ### Part 1A: `Fact φ ≌ CommaPullback φ` -/

section Part1A

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
variable {F G : C ⥤ D} (φ : F ⟶ G)

private lemma cp_eqL (Y : CommaPullback φ) : Y.fst.fst.left = Y.snd :=
  congrArg Comma.left Y.eq_obj

private lemma cp_eqR (Y : CommaPullback φ) : Y.fst.snd.right = Y.snd :=
  congrArg Comma.right Y.eq_obj

private lemma cp_eqD (Y : CommaPullback φ) : Y.fst.fst.right = Y.fst.snd.left :=
  congrArg Prod.snd Y.fst.eq_obj

private lemma cp_eqC (Y : CommaPullback φ) : Y.fst.fst.left = Y.fst.snd.right :=
  congrArg Prod.fst Y.fst.eq_obj

private lemma cp_homL {X Y : CommaPullback φ} (u : X ⟶ Y) :
    u.fst.fst.left ≫ eqToHom (cp_eqL φ Y) = eqToHom (cp_eqL φ X) ≫ u.snd := by
  have h := congrArg CommaMorphism.left u.eq_hom
  change u.fst.fst.left ≫ (eqToHom Y.eq_obj).left = (eqToHom X.eq_obj).left ≫ u.snd at h
  rw [eqToHom_comma_left, eqToHom_comma_left] at h
  exact h

private lemma cp_homR {X Y : CommaPullback φ} (u : X ⟶ Y) :
    u.fst.snd.right ≫ eqToHom (cp_eqR φ Y) = eqToHom (cp_eqR φ X) ≫ u.snd := by
  have h := congrArg CommaMorphism.right u.eq_hom
  change u.fst.snd.right ≫ (eqToHom Y.eq_obj).right = (eqToHom X.eq_obj).right ≫ u.snd at h
  rw [eqToHom_comma_right, eqToHom_comma_right] at h
  exact h

private lemma cp_homD {X Y : CommaPullback φ} (u : X ⟶ Y) :
    u.fst.fst.right ≫ eqToHom (cp_eqD φ Y) = eqToHom (cp_eqD φ X) ≫ u.fst.snd.left := by
  have h := congrArg Prod.snd u.fst.eq_hom
  change u.fst.fst.right ≫ (eqToHom Y.fst.eq_obj).2 = (eqToHom X.fst.eq_obj).2 ≫ u.fst.snd.left at h
  rw [eqToHom_prod_snd', eqToHom_prod_snd'] at h
  exact h

private lemma factToCommaPullback_eq_obj (X : Fact φ) :
    (compToComma F G).obj
      { fst := { left := X.c, right := X.d, hom := X.f }
        snd := { left := X.d, right := X.c, hom := X.g }
        eq_obj := rfl } =
    (phiSection φ).obj X.c := by
  have h : X.f ≫ eqToHom (rfl : X.d = X.d) ≫ X.g = φ.app X.c := by
    simp only [eqToHom_refl, Category.id_comp, X.fac]
  exact congrArg (Comma.mk (L := F) (R := G) X.c X.c) h

private def factToCommaPullback : Fact φ ⥤ CommaPullback φ where
  obj X :=
    { fst :=
        { fst := { left := X.c, right := X.d, hom := X.f }
          snd := { left := X.d, right := X.c, hom := X.g }
          eq_obj := rfl }
      snd := X.c
      eq_obj := factToCommaPullback_eq_obj φ X }
  map {X Y} u :=
    { fst :=
        { fst := { left := u.left, right := u.mid, w := u.wL }
          snd := { left := u.mid, right := u.left, w := u.wR }
          eq_hom := by
            apply Prod.hom_ext
            · change u.left ≫ (eqToHom (rfl : (Y.c, Y.d) = (Y.c, Y.d))).1 =
                (eqToHom (rfl : (X.c, X.d) = (X.c, X.d))).1 ≫ u.left
              simp
            · change u.mid ≫ (eqToHom (rfl : (Y.c, Y.d) = (Y.c, Y.d))).2 =
                (eqToHom (rfl : (X.c, X.d) = (X.c, X.d))).2 ≫ u.mid
              simp }
      snd := u.left
      eq_hom := by
        apply CommaMorphism.ext
        · change u.left ≫ (eqToHom (factToCommaPullback_eq_obj φ Y)).left =
            (eqToHom (factToCommaPullback_eq_obj φ X)).left ≫ u.left
          rw [eqToHom_comma_left, eqToHom_comma_left]
          change u.left ≫ eqToHom (rfl : Y.c = Y.c) = eqToHom (rfl : X.c = X.c) ≫ u.left
          rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
        · change u.left ≫ (eqToHom (factToCommaPullback_eq_obj φ Y)).right =
            (eqToHom (factToCommaPullback_eq_obj φ X)).right ≫ u.left
          rw [eqToHom_comma_right, eqToHom_comma_right]
          change u.left ≫ eqToHom (rfl : Y.c = Y.c) = eqToHom (rfl : X.c = X.c) ≫ u.left
          rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] }
  map_id _ := by
    apply StrictPullbackHom.ext
    · apply StrictPullbackHom.ext <;> exact by ext <;> rfl
    · rfl
  map_comp _ _ := by
    apply StrictPullbackHom.ext
    · apply StrictPullbackHom.ext <;> exact by ext <;> rfl
    · rfl

private def commaPullbackToFact : CommaPullback φ ⥤ Fact φ where
  obj Y :=
    { c := Y.snd
      d := Y.fst.fst.right
      f := eqToHom (congrArg F.obj (cp_eqL φ Y).symm) ≫ Y.fst.fst.hom
      g := eqToHom (cp_eqD φ Y) ≫ Y.fst.snd.hom ≫ eqToHom (congrArg G.obj (cp_eqR φ Y))
      fac := by
        have h := comma_hom_eq_of_eq Y.eq_obj
        change eqToHom (congrArg F.obj (cp_eqL φ Y).symm) ≫
            (Y.fst.fst.hom ≫ eqToHom (cp_eqD φ Y) ≫ Y.fst.snd.hom) ≫
            eqToHom (congrArg G.obj (cp_eqR φ Y)) = φ.app Y.snd at h
        simpa only [Category.assoc] using h }
  map {X Y} u :=
    { left := u.snd
      mid := u.fst.fst.right
      wL := by
        have hL' := eqToHom_sq_flip (cp_eqL φ X) (cp_eqL φ Y) (cp_homL φ u)
        have hFL := congrArg F.map hL'
        simp only [F.map_comp, map_eqToHom'] at hFL
        have hw : F.map u.fst.fst.left ≫ Y.fst.fst.hom = X.fst.fst.hom ≫ u.fst.fst.right :=
          u.fst.fst.w
        calc
          F.map u.snd ≫ eqToHom (congrArg F.obj (cp_eqL φ Y).symm) ≫ Y.fst.fst.hom
              = (F.map u.snd ≫ eqToHom (congrArg F.obj (cp_eqL φ Y).symm)) ≫ Y.fst.fst.hom := by
                rw [Category.assoc]
          _ = (eqToHom (congrArg F.obj (cp_eqL φ X).symm) ≫ F.map u.fst.fst.left) ≫
                Y.fst.fst.hom := by
                rw [hFL]
          _ = eqToHom (congrArg F.obj (cp_eqL φ X).symm) ≫
                (F.map u.fst.fst.left ≫ Y.fst.fst.hom) := by
                rw [Category.assoc]
          _ = (eqToHom (congrArg F.obj (cp_eqL φ X).symm) ≫ X.fst.fst.hom) ≫ u.fst.fst.right := by
                rw [hw, Category.assoc]
      wR := by
        have hmid := cp_homD φ u
        have hGR := congrArg G.map (cp_homR φ u)
        simp only [G.map_comp, map_eqToHom'] at hGR
        have hw : u.fst.snd.left ≫ Y.fst.snd.hom = X.fst.snd.hom ≫ G.map u.fst.snd.right :=
          u.fst.snd.w
        calc
          u.fst.fst.right ≫ eqToHom (cp_eqD φ Y) ≫ Y.fst.snd.hom ≫
              eqToHom (congrArg G.obj (cp_eqR φ Y))
              = (u.fst.fst.right ≫ eqToHom (cp_eqD φ Y)) ≫ Y.fst.snd.hom ≫
                  eqToHom (congrArg G.obj (cp_eqR φ Y)) := by
                rw [Category.assoc]
          _ = (eqToHom (cp_eqD φ X) ≫ u.fst.snd.left) ≫ Y.fst.snd.hom ≫
                eqToHom (congrArg G.obj (cp_eqR φ Y)) := by
                rw [hmid]
          _ = eqToHom (cp_eqD φ X) ≫ (u.fst.snd.left ≫ Y.fst.snd.hom) ≫
                eqToHom (congrArg G.obj (cp_eqR φ Y)) := by
                rw [Category.assoc, Category.assoc]
          _ = eqToHom (cp_eqD φ X) ≫ X.fst.snd.hom ≫
                (G.map u.fst.snd.right ≫ eqToHom (congrArg G.obj (cp_eqR φ Y))) := by
                rw [hw, Category.assoc]
          _ = eqToHom (cp_eqD φ X) ≫ X.fst.snd.hom ≫
                (eqToHom (congrArg G.obj (cp_eqR φ X)) ≫ G.map u.snd) := by
                rw [hGR]
          _ = (eqToHom (cp_eqD φ X) ≫ X.fst.snd.hom ≫ eqToHom (congrArg G.obj (cp_eqR φ X))) ≫
                G.map u.snd := by
                rw [Category.assoc, Category.assoc] }
  map_id _ := by apply FactHom.ext <;> rfl
  map_comp _ _ := by apply FactHom.ext <;> rfl

private def factCommaUnitIso : 𝟭 (Fact φ) ≅ factToCommaPullback φ ⋙ commaPullbackToFact φ :=
  NatIso.ofComponents
    (fun X =>
      { hom :=
          { left := 𝟙 X.c
            mid := 𝟙 X.d
            wL := by
              change F.map (𝟙 X.c) ≫ eqToHom (rfl : F.obj X.c = F.obj X.c) ≫ X.f = X.f ≫ 𝟙 X.d
              simp
            wR := by
              change 𝟙 X.d ≫ eqToHom (rfl : X.d = X.d) ≫ X.g ≫
                eqToHom (rfl : G.obj X.c = G.obj X.c) = X.g ≫ G.map (𝟙 X.c)
              simp }
        inv :=
          { left := 𝟙 X.c
            mid := 𝟙 X.d
            wL := by
              change F.map (𝟙 X.c) ≫ X.f = (eqToHom (rfl : F.obj X.c = F.obj X.c) ≫ X.f) ≫ 𝟙 X.d
              simp
            wR := by
              change 𝟙 X.d ≫ X.g =
                (eqToHom (rfl : X.d = X.d) ≫ X.g ≫ eqToHom (rfl : G.obj X.c = G.obj X.c)) ≫
                G.map (𝟙 X.c)
              simp }
        hom_inv_id := by apply FactHom.ext <;> exact Category.id_comp _
        inv_hom_id := by apply FactHom.ext <;> exact Category.id_comp _ })
    (fun u => by
      apply FactHom.ext
      · change u.left ≫ 𝟙 _ = 𝟙 _ ≫ u.left; simp
      · change u.mid ≫ 𝟙 _ = 𝟙 _ ≫ u.mid; simp)

private def factCommaCounitIso : commaPullbackToFact φ ⋙ factToCommaPullback φ ≅ 𝟭 (CommaPullback φ) :=
  NatIso.ofComponents
    (fun Y =>
      { hom :=
          { fst :=
              { fst :=
                  { left := eqToHom (cp_eqL φ Y).symm
                    right := 𝟙 Y.fst.fst.right
                    w := by
                      change F.map (eqToHom (cp_eqL φ Y).symm) ≫ Y.fst.fst.hom =
                        (eqToHom (congrArg F.obj (cp_eqL φ Y).symm) ≫ Y.fst.fst.hom) ≫
                          𝟙 Y.fst.fst.right
                      rw [map_eqToHom']; exact (Category.comp_id _).symm }
                snd :=
                  { left := eqToHom (cp_eqD φ Y)
                    right := eqToHom (cp_eqR φ Y).symm
                    w := by
                      change eqToHom (cp_eqD φ Y) ≫ Y.fst.snd.hom =
                        (eqToHom (cp_eqD φ Y) ≫ Y.fst.snd.hom ≫
                          eqToHom (congrArg G.obj (cp_eqR φ Y))) ≫
                          G.map (eqToHom (cp_eqR φ Y).symm)
                      rw [map_eqToHom', Category.assoc, Category.assoc, eqToHom_comp_eqToHom,
                          eqToHom_refl, Category.comp_id] }
                eq_hom := by
                  apply Prod.hom_ext
                  · change eqToHom (cp_eqL φ Y).symm ≫ (eqToHom Y.fst.eq_obj).1 =
                      (eqToHom (rfl : (Y.snd, Y.fst.fst.right) = (Y.snd, Y.fst.fst.right))).1 ≫
                        eqToHom (cp_eqR φ Y).symm
                    rw [eqToHom_prod_fst', eqToHom_prod_fst']
                    change eqToHom (cp_eqL φ Y).symm ≫ eqToHom (cp_eqC φ Y) =
                      eqToHom (rfl : Y.snd = Y.snd) ≫ eqToHom (cp_eqR φ Y).symm
                    rw [eqToHom_comp_eqToHom, eqToHom_refl, Category.id_comp]
                  · change 𝟙 Y.fst.fst.right ≫ (eqToHom Y.fst.eq_obj).2 =
                      (eqToHom (rfl : (Y.snd, Y.fst.fst.right) = (Y.snd, Y.fst.fst.right))).2 ≫
                        eqToHom (cp_eqD φ Y)
                    rw [eqToHom_prod_snd', eqToHom_prod_snd']
                    change 𝟙 Y.fst.fst.right ≫ eqToHom (cp_eqD φ Y) =
                      eqToHom (rfl : Y.fst.fst.right = Y.fst.fst.right) ≫ eqToHom (cp_eqD φ Y)
                    rw [eqToHom_refl] }
            snd := 𝟙 Y.snd
            eq_hom := by
              apply CommaMorphism.ext
              · change eqToHom (cp_eqL φ Y).symm ≫ (eqToHom Y.eq_obj).left =
                  (eqToHom (factToCommaPullback_eq_obj φ ((commaPullbackToFact φ).obj Y))).left ≫
                    𝟙 Y.snd
                rw [eqToHom_comma_left, eqToHom_comma_left]
                change eqToHom (cp_eqL φ Y).symm ≫ eqToHom (cp_eqL φ Y) =
                  eqToHom (rfl : Y.snd = Y.snd) ≫ 𝟙 Y.snd
                rw [eqToHom_comp_eqToHom, eqToHom_refl, Category.id_comp]
              · change eqToHom (cp_eqR φ Y).symm ≫ (eqToHom Y.eq_obj).right =
                  (eqToHom (factToCommaPullback_eq_obj φ ((commaPullbackToFact φ).obj Y))).right ≫
                    𝟙 Y.snd
                rw [eqToHom_comma_right, eqToHom_comma_right]
                change eqToHom (cp_eqR φ Y).symm ≫ eqToHom (cp_eqR φ Y) =
                  eqToHom (rfl : Y.snd = Y.snd) ≫ 𝟙 Y.snd
                rw [eqToHom_comp_eqToHom, eqToHom_refl, Category.id_comp] }
        inv :=
          { fst :=
              { fst :=
                  { left := eqToHom (cp_eqL φ Y)
                    right := 𝟙 Y.fst.fst.right
                    w := by
                      change F.map (eqToHom (cp_eqL φ Y)) ≫
                        (eqToHom (congrArg F.obj (cp_eqL φ Y).symm) ≫ Y.fst.fst.hom) =
                        Y.fst.fst.hom ≫ 𝟙 Y.fst.fst.right
                      rw [map_eqToHom', ← Category.assoc, eqToHom_comp_eqToHom, eqToHom_refl,
                          Category.id_comp]; exact (Category.comp_id _).symm }
                snd :=
                  { left := eqToHom (cp_eqD φ Y).symm
                    right := eqToHom (cp_eqR φ Y)
                    w := by
                      change eqToHom (cp_eqD φ Y).symm ≫
                        (eqToHom (cp_eqD φ Y) ≫ Y.fst.snd.hom ≫
                          eqToHom (congrArg G.obj (cp_eqR φ Y))) =
                        Y.fst.snd.hom ≫ G.map (eqToHom (cp_eqR φ Y))
                      rw [map_eqToHom', ← Category.assoc, eqToHom_comp_eqToHom, eqToHom_refl,
                          Category.id_comp] }
                eq_hom := by
                  apply Prod.hom_ext
                  · change eqToHom (cp_eqL φ Y) ≫
                      (eqToHom (rfl : (Y.snd, Y.fst.fst.right) = (Y.snd, Y.fst.fst.right))).1 =
                      (eqToHom Y.fst.eq_obj).1 ≫ eqToHom (cp_eqR φ Y)
                    rw [eqToHom_prod_fst', eqToHom_prod_fst']
                    change eqToHom (cp_eqL φ Y) ≫ eqToHom (rfl : Y.snd = Y.snd) =
                      eqToHom (cp_eqC φ Y) ≫ eqToHom (cp_eqR φ Y)
                    rw [eqToHom_refl, Category.comp_id, eqToHom_comp_eqToHom]
                  · change 𝟙 Y.fst.fst.right ≫
                      (eqToHom (rfl : (Y.snd, Y.fst.fst.right) = (Y.snd, Y.fst.fst.right))).2 =
                      (eqToHom Y.fst.eq_obj).2 ≫ eqToHom (cp_eqD φ Y).symm
                    rw [eqToHom_prod_snd', eqToHom_prod_snd']
                    change 𝟙 Y.fst.fst.right ≫ eqToHom (rfl : Y.fst.fst.right = Y.fst.fst.right) =
                      eqToHom (cp_eqD φ Y) ≫ eqToHom (cp_eqD φ Y).symm
                    rw [eqToHom_comp_eqToHom, eqToHom_refl, Category.id_comp] }
            snd := 𝟙 Y.snd
            eq_hom := by
              apply CommaMorphism.ext
              · change eqToHom (cp_eqL φ Y) ≫
                  (eqToHom (factToCommaPullback_eq_obj φ ((commaPullbackToFact φ).obj Y))).left =
                  (eqToHom Y.eq_obj).left ≫ 𝟙 Y.snd
                rw [eqToHom_comma_left, eqToHom_comma_left]
                change eqToHom (cp_eqL φ Y) ≫ eqToHom (rfl : Y.snd = Y.snd) =
                  eqToHom (cp_eqL φ Y) ≫ 𝟙 Y.snd
                rw [eqToHom_refl]
              · change eqToHom (cp_eqR φ Y) ≫
                  (eqToHom (factToCommaPullback_eq_obj φ ((commaPullbackToFact φ).obj Y))).right =
                  (eqToHom Y.eq_obj).right ≫ 𝟙 Y.snd
                rw [eqToHom_comma_right, eqToHom_comma_right]
                change eqToHom (cp_eqR φ Y) ≫ eqToHom (rfl : Y.snd = Y.snd) =
                  eqToHom (cp_eqR φ Y) ≫ 𝟙 Y.snd
                rw [eqToHom_refl] }
        hom_inv_id := by
          apply StrictPullbackHom.ext
          · apply StrictPullbackHom.ext
            · apply CommaMorphism.ext
              · change eqToHom (cp_eqL φ Y).symm ≫ eqToHom (cp_eqL φ Y) = 𝟙 _
                rw [eqToHom_comp_eqToHom, eqToHom_refl]
              · exact Category.id_comp _
            · apply CommaMorphism.ext
              · change eqToHom (cp_eqD φ Y) ≫ eqToHom (cp_eqD φ Y).symm = 𝟙 _
                rw [eqToHom_comp_eqToHom, eqToHom_refl]
              · change eqToHom (cp_eqR φ Y).symm ≫ eqToHom (cp_eqR φ Y) = 𝟙 _
                rw [eqToHom_comp_eqToHom, eqToHom_refl]
          · exact Category.id_comp _
        inv_hom_id := by
          apply StrictPullbackHom.ext
          · apply StrictPullbackHom.ext
            · apply CommaMorphism.ext
              · change eqToHom (cp_eqL φ Y) ≫ eqToHom (cp_eqL φ Y).symm = 𝟙 _
                rw [eqToHom_comp_eqToHom, eqToHom_refl]
              · exact Category.id_comp _
            · apply CommaMorphism.ext
              · change eqToHom (cp_eqD φ Y).symm ≫ eqToHom (cp_eqD φ Y) = 𝟙 _
                rw [eqToHom_comp_eqToHom, eqToHom_refl]
              · change eqToHom (cp_eqR φ Y) ≫ eqToHom (cp_eqR φ Y).symm = 𝟙 _
                rw [eqToHom_comp_eqToHom, eqToHom_refl]
          · exact Category.id_comp _ })
    (fun {X Y} u => by
      apply StrictPullbackHom.ext
      · apply StrictPullbackHom.ext
        · apply CommaMorphism.ext
          · exact (eqToHom_sq_flip (cp_eqL φ X) (cp_eqL φ Y) (cp_homL φ u)).symm
          · change u.fst.fst.right ≫ 𝟙 _ = 𝟙 _ ≫ u.fst.fst.right; simp
        · apply CommaMorphism.ext
          · exact cp_homD φ u
          · exact (eqToHom_sq_flip (cp_eqR φ X) (cp_eqR φ Y) (cp_homR φ u)).symm
      · change u.snd ≫ 𝟙 _ = 𝟙 _ ≫ u.snd; simp)

def factEquivCommaPullback : Fact φ ≌ CommaPullback φ where
  functor := factToCommaPullback φ
  inverse := commaPullbackToFact φ
  unitIso := factCommaUnitIso φ
  counitIso := factCommaCounitIso φ
  functor_unitIso_comp X := by
    apply StrictPullbackHom.ext
    · apply StrictPullbackHom.ext
      · apply CommaMorphism.ext
        · change 𝟙 X.c ≫ eqToHom (rfl : X.c = X.c) = 𝟙 X.c; simp
        · exact Category.id_comp _
      · apply CommaMorphism.ext
        · change 𝟙 X.d ≫ eqToHom (rfl : X.d = X.d) = 𝟙 X.d; simp
        · change 𝟙 X.c ≫ eqToHom (rfl : X.c = X.c) = 𝟙 X.c; simp
    · exact Category.id_comp _

end Part1A

/-! ### Part 1B: `Fact φ ≌ ArrowPullback φ` -/

section Part1B

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
variable {F G : C ⥤ D} (φ : F ⟶ G)

private lemma ap_eqL (Y : ArrowPullback φ) : Y.fst.a = F.obj Y.snd :=
  congrArg Comma.left Y.eq_obj

private lemma ap_eqR (Y : ArrowPullback φ) : Y.fst.c = G.obj Y.snd :=
  congrArg Comma.right Y.eq_obj

private lemma ap_homL {X Y : ArrowPullback φ} (u : X ⟶ Y) :
    u.fst.u ≫ eqToHom (ap_eqL φ Y) = eqToHom (ap_eqL φ X) ≫ F.map u.snd := by
  have h := congrArg CommaMorphism.left u.eq_hom
  change u.fst.u ≫ (eqToHom Y.eq_obj).left = (eqToHom X.eq_obj).left ≫ F.map u.snd at h
  rw [eqToHom_arrow_left, eqToHom_arrow_left] at h
  exact h

private lemma ap_homR {X Y : ArrowPullback φ} (u : X ⟶ Y) :
    u.fst.w ≫ eqToHom (ap_eqR φ Y) = eqToHom (ap_eqR φ X) ≫ G.map u.snd := by
  have h := congrArg CommaMorphism.right u.eq_hom
  change u.fst.w ≫ (eqToHom Y.eq_obj).right = (eqToHom X.eq_obj).right ≫ G.map u.snd at h
  rw [eqToHom_arrow_right, eqToHom_arrow_right] at h
  exact h

private lemma factToArrowPullback_eq_obj (X : Fact φ) :
    (compArrow D).obj { a := F.obj X.c, b := X.d, c := G.obj X.c, f := X.f, g := X.g } =
    (phiArrow φ).obj X.c :=
  congrArg (Comma.mk (L := 𝟭 D) (R := 𝟭 D) (F.obj X.c) (G.obj X.c)) X.fac

private def factToArrowPullback : Fact φ ⥤ ArrowPullback φ where
  obj X :=
    { fst := { a := F.obj X.c, b := X.d, c := G.obj X.c, f := X.f, g := X.g }
      snd := X.c
      eq_obj := factToArrowPullback_eq_obj φ X }
  map {X Y} u :=
    { fst := { u := F.map u.left, v := u.mid, w := G.map u.left, sqL := u.wL, sqR := u.wR }
      snd := u.left
      eq_hom := by
        apply Arrow.hom_ext
        · change F.map u.left ≫ (eqToHom (factToArrowPullback_eq_obj φ Y)).left =
            (eqToHom (factToArrowPullback_eq_obj φ X)).left ≫ F.map u.left
          rw [eqToHom_arrow_left, eqToHom_arrow_left]
          change F.map u.left ≫ eqToHom (rfl : F.obj Y.c = F.obj Y.c) =
            eqToHom (rfl : F.obj X.c = F.obj X.c) ≫ F.map u.left
          rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
        · change G.map u.left ≫ (eqToHom (factToArrowPullback_eq_obj φ Y)).right =
            (eqToHom (factToArrowPullback_eq_obj φ X)).right ≫ G.map u.left
          rw [eqToHom_arrow_right, eqToHom_arrow_right]
          change G.map u.left ≫ eqToHom (rfl : G.obj Y.c = G.obj Y.c) =
            eqToHom (rfl : G.obj X.c = G.obj X.c) ≫ G.map u.left
          rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] }
  map_id X := by
    apply StrictPullbackHom.ext
    · apply CompPairHom.ext
      · exact F.map_id X.c
      · rfl
      · exact G.map_id X.c
    · rfl
  map_comp u v := by
    apply StrictPullbackHom.ext
    · apply CompPairHom.ext
      · exact F.map_comp u.left v.left
      · rfl
      · exact G.map_comp u.left v.left
    · rfl

private def arrowPullbackToFact : ArrowPullback φ ⥤ Fact φ where
  obj Y :=
    { c := Y.snd
      d := Y.fst.b
      f := eqToHom (ap_eqL φ Y).symm ≫ Y.fst.f
      g := Y.fst.g ≫ eqToHom (ap_eqR φ Y)
      fac := by
        have h := arrow_hom_eq_of_eq Y.eq_obj
        change eqToHom (ap_eqL φ Y).symm ≫ (Y.fst.f ≫ Y.fst.g) ≫ eqToHom (ap_eqR φ Y) =
          φ.app Y.snd at h
        simpa only [Category.assoc] using h }
  map {X Y} u :=
    { left := u.snd
      mid := u.fst.v
      wL := by
        have hL' := eqToHom_sq_flip (ap_eqL φ X) (ap_eqL φ Y) (ap_homL φ u)
        calc
          F.map u.snd ≫ eqToHom (ap_eqL φ Y).symm ≫ Y.fst.f
              = (F.map u.snd ≫ eqToHom (ap_eqL φ Y).symm) ≫ Y.fst.f := by rw [Category.assoc]
          _ = (eqToHom (ap_eqL φ X).symm ≫ u.fst.u) ≫ Y.fst.f := by rw [hL']
          _ = eqToHom (ap_eqL φ X).symm ≫ (u.fst.u ≫ Y.fst.f) := by rw [Category.assoc]
          _ = (eqToHom (ap_eqL φ X).symm ≫ X.fst.f) ≫ u.fst.v := by
                rw [u.fst.sqL, Category.assoc]
      wR := by
        have hR := ap_homR φ u
        calc
          u.fst.v ≫ Y.fst.g ≫ eqToHom (ap_eqR φ Y)
              = (u.fst.v ≫ Y.fst.g) ≫ eqToHom (ap_eqR φ Y) := by rw [Category.assoc]
          _ = (X.fst.g ≫ u.fst.w) ≫ eqToHom (ap_eqR φ Y) := by rw [u.fst.sqR]
          _ = X.fst.g ≫ (u.fst.w ≫ eqToHom (ap_eqR φ Y)) := by rw [Category.assoc]
          _ = X.fst.g ≫ (eqToHom (ap_eqR φ X) ≫ G.map u.snd) := by rw [hR]
          _ = (X.fst.g ≫ eqToHom (ap_eqR φ X)) ≫ G.map u.snd := by rw [Category.assoc] }
  map_id _ := by apply FactHom.ext <;> rfl
  map_comp _ _ := by apply FactHom.ext <;> rfl

private def factArrowUnitIso : 𝟭 (Fact φ) ≅ factToArrowPullback φ ⋙ arrowPullbackToFact φ :=
  NatIso.ofComponents
    (fun X =>
      { hom :=
          { left := 𝟙 X.c
            mid := 𝟙 X.d
            wL := by
              change F.map (𝟙 X.c) ≫ eqToHom (rfl : F.obj X.c = F.obj X.c) ≫ X.f = X.f ≫ 𝟙 X.d
              simp
            wR := by
              change 𝟙 X.d ≫ X.g ≫ eqToHom (rfl : G.obj X.c = G.obj X.c) = X.g ≫ G.map (𝟙 X.c)
              simp }
        inv :=
          { left := 𝟙 X.c
            mid := 𝟙 X.d
            wL := by
              change F.map (𝟙 X.c) ≫ X.f = (eqToHom (rfl : F.obj X.c = F.obj X.c) ≫ X.f) ≫ 𝟙 X.d
              simp
            wR := by
              change 𝟙 X.d ≫ X.g = (X.g ≫ eqToHom (rfl : G.obj X.c = G.obj X.c)) ≫ G.map (𝟙 X.c)
              simp }
        hom_inv_id := by apply FactHom.ext <;> exact Category.id_comp _
        inv_hom_id := by apply FactHom.ext <;> exact Category.id_comp _ })
    (fun u => by
      apply FactHom.ext
      · change u.left ≫ 𝟙 _ = 𝟙 _ ≫ u.left; simp
      · change u.mid ≫ 𝟙 _ = 𝟙 _ ≫ u.mid; simp)

private def factArrowCounitIso : arrowPullbackToFact φ ⋙ factToArrowPullback φ ≅ 𝟭 (ArrowPullback φ) :=
  NatIso.ofComponents
    (fun Y =>
      { hom :=
          { fst :=
              { u := eqToHom (ap_eqL φ Y).symm
                v := 𝟙 Y.fst.b
                w := eqToHom (ap_eqR φ Y).symm
                sqL := by
                  change eqToHom (ap_eqL φ Y).symm ≫ Y.fst.f =
                    (eqToHom (ap_eqL φ Y).symm ≫ Y.fst.f) ≫ 𝟙 Y.fst.b
                  exact (Category.comp_id _).symm
                sqR := by
                  change 𝟙 Y.fst.b ≫ Y.fst.g =
                    (Y.fst.g ≫ eqToHom (ap_eqR φ Y)) ≫ eqToHom (ap_eqR φ Y).symm
                  simp only [Category.id_comp, Category.assoc, eqToHom_cancel_left,
                             Category.comp_id] }
            snd := 𝟙 Y.snd
            eq_hom := by
              apply Arrow.hom_ext
              · change eqToHom (ap_eqL φ Y).symm ≫ (eqToHom Y.eq_obj).left =
                  (eqToHom (factToArrowPullback_eq_obj φ ((arrowPullbackToFact φ).obj Y))).left ≫
                    F.map (𝟙 Y.snd)
                rw [eqToHom_arrow_left, eqToHom_arrow_left]
                change eqToHom (ap_eqL φ Y).symm ≫ eqToHom (ap_eqL φ Y) =
                  eqToHom (rfl : F.obj Y.snd = F.obj Y.snd) ≫ F.map (𝟙 Y.snd)
                rw [eqToHom_comp_eqToHom, eqToHom_refl, F.map_id, Category.id_comp]
              · change eqToHom (ap_eqR φ Y).symm ≫ (eqToHom Y.eq_obj).right =
                  (eqToHom (factToArrowPullback_eq_obj φ ((arrowPullbackToFact φ).obj Y))).right ≫
                    G.map (𝟙 Y.snd)
                rw [eqToHom_arrow_right, eqToHom_arrow_right]
                change eqToHom (ap_eqR φ Y).symm ≫ eqToHom (ap_eqR φ Y) =
                  eqToHom (rfl : G.obj Y.snd = G.obj Y.snd) ≫ G.map (𝟙 Y.snd)
                rw [eqToHom_comp_eqToHom, eqToHom_refl, G.map_id, Category.id_comp] }
        inv :=
          { fst :=
              { u := eqToHom (ap_eqL φ Y)
                v := 𝟙 Y.fst.b
                w := eqToHom (ap_eqR φ Y)
                sqL := by
                  change eqToHom (ap_eqL φ Y) ≫ (eqToHom (ap_eqL φ Y).symm ≫ Y.fst.f) =
                    Y.fst.f ≫ 𝟙 Y.fst.b
                  simp only [← Category.assoc, eqToHom_cancel_left, Category.id_comp,
                             Category.comp_id]
                sqR := by
                  change 𝟙 Y.fst.b ≫ (Y.fst.g ≫ eqToHom (ap_eqR φ Y)) =
                    Y.fst.g ≫ eqToHom (ap_eqR φ Y)
                  exact Category.id_comp _ }
            snd := 𝟙 Y.snd
            eq_hom := by
              apply Arrow.hom_ext
              · change eqToHom (ap_eqL φ Y) ≫
                  (eqToHom (factToArrowPullback_eq_obj φ ((arrowPullbackToFact φ).obj Y))).left =
                  (eqToHom Y.eq_obj).left ≫ F.map (𝟙 Y.snd)
                rw [eqToHom_arrow_left, eqToHom_arrow_left]
                change eqToHom (ap_eqL φ Y) ≫ eqToHom (rfl : F.obj Y.snd = F.obj Y.snd) =
                  eqToHom (ap_eqL φ Y) ≫ F.map (𝟙 Y.snd)
                rw [eqToHom_refl, F.map_id]
              · change eqToHom (ap_eqR φ Y) ≫
                  (eqToHom (factToArrowPullback_eq_obj φ ((arrowPullbackToFact φ).obj Y))).right =
                  (eqToHom Y.eq_obj).right ≫ G.map (𝟙 Y.snd)
                rw [eqToHom_arrow_right, eqToHom_arrow_right]
                change eqToHom (ap_eqR φ Y) ≫ eqToHom (rfl : G.obj Y.snd = G.obj Y.snd) =
                  eqToHom (ap_eqR φ Y) ≫ G.map (𝟙 Y.snd)
                rw [eqToHom_refl, G.map_id] }
        hom_inv_id := by
          apply StrictPullbackHom.ext
          · apply CompPairHom.ext
            · change eqToHom (ap_eqL φ Y).symm ≫ eqToHom (ap_eqL φ Y) = 𝟙 _
              rw [eqToHom_comp_eqToHom, eqToHom_refl]
            · exact Category.id_comp _
            · change eqToHom (ap_eqR φ Y).symm ≫ eqToHom (ap_eqR φ Y) = 𝟙 _
              rw [eqToHom_comp_eqToHom, eqToHom_refl]
          · exact Category.id_comp _
        inv_hom_id := by
          apply StrictPullbackHom.ext
          · apply CompPairHom.ext
            · change eqToHom (ap_eqL φ Y) ≫ eqToHom (ap_eqL φ Y).symm = 𝟙 _
              rw [eqToHom_comp_eqToHom, eqToHom_refl]
            · exact Category.id_comp _
            · change eqToHom (ap_eqR φ Y) ≫ eqToHom (ap_eqR φ Y).symm = 𝟙 _
              rw [eqToHom_comp_eqToHom, eqToHom_refl]
          · exact Category.id_comp _ })
    (fun {X Y} u => by
      apply StrictPullbackHom.ext
      · apply CompPairHom.ext
        · exact (eqToHom_sq_flip (ap_eqL φ X) (ap_eqL φ Y) (ap_homL φ u)).symm
        · change u.fst.v ≫ 𝟙 _ = 𝟙 _ ≫ u.fst.v; simp
        · exact (eqToHom_sq_flip (ap_eqR φ X) (ap_eqR φ Y) (ap_homR φ u)).symm
      · change u.snd ≫ 𝟙 _ = 𝟙 _ ≫ u.snd; simp)

def factEquivArrowPullback : Fact φ ≌ ArrowPullback φ where
  functor := factToArrowPullback φ
  inverse := arrowPullbackToFact φ
  unitIso := factArrowUnitIso φ
  counitIso := factArrowCounitIso φ
  functor_unitIso_comp X := by
    apply StrictPullbackHom.ext
    · apply CompPairHom.ext
      · change F.map (𝟙 X.c) ≫ eqToHom (rfl : F.obj X.c = F.obj X.c) = 𝟙 (F.obj X.c); simp
      · exact Category.id_comp _
      · change G.map (𝟙 X.c) ≫ eqToHom (rfl : G.obj X.c = G.obj X.c) = 𝟙 (G.obj X.c); simp
    · exact Category.id_comp _

end Part1B

/-! ### Part 2: Universal Property `(E ⥤ Fact φ) ≃ BiLaxCone E φ` -/

def functorFactEquivBiLaxCone {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {E : Type u} [Category.{v} E] {F G : C ⥤ D} (φ : F ⟶ G) :
    (E ⥤ Fact φ) ≃ BiLaxCone E φ where
  toFun H :=
    { projC :=
        { obj := fun e => (H.obj e).c
          map := fun f => (H.map f).left
          map_id := fun e => congrArg FactHom.left (H.map_id e)
          map_comp := fun f g => congrArg FactHom.left (H.map_comp f g) }
      projD :=
        { obj := fun e => (H.obj e).d
          map := fun f => (H.map f).mid
          map_id := fun e => congrArg FactHom.mid (H.map_id e)
          map_comp := fun f g => congrArg FactHom.mid (H.map_comp f g) }
      leftNat :=
        { app := fun e => (H.obj e).f
          naturality := fun _ _ f => (H.map f).wL }
      rightNat :=
        { app := fun e => (H.obj e).g
          naturality := fun _ _ f => (H.map f).wR }
      fac := by
        ext e
        exact (H.obj e).fac }
  invFun K :=
    { obj := fun e =>
        { c := K.projC.obj e
          d := K.projD.obj e
          f := K.leftNat.app e
          g := K.rightNat.app e
          fac := congrFun (congrArg NatTrans.app K.fac) e }
      map := fun f =>
        { left := K.projC.map f
          mid := K.projD.map f
          wL := K.leftNat.naturality f
          wR := K.rightNat.naturality f }
      map_id := fun e => by
        apply FactHom.ext
        · exact K.projC.map_id e
        · exact K.projD.map_id e
      map_comp := fun f g => by
        apply FactHom.ext
        · exact K.projC.map_comp f g
        · exact K.projD.map_comp f g }
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Part 3: Sharp Counterexample Showing `BareCommaFiberProd` Does Not Suffice -/

section Part3Counterexample

private inductive OneObj : Type
  | pt

private instance : Category.{0} OneObj where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private inductive ParallelTwo : Type
  | src
  | dst

private def ParallelTwoHom : ParallelTwo → ParallelTwo → Type
  | .src, .src => PUnit
  | .dst, .dst => PUnit
  | .src, .dst => Bool
  | .dst, .src => PEmpty

private def parallelTwoId : ∀ x : ParallelTwo, ParallelTwoHom x x
  | .src => PUnit.unit
  | .dst => PUnit.unit

private def parallelTwoComp :
    ∀ {x y z : ParallelTwo}, ParallelTwoHom x y → ParallelTwoHom y z → ParallelTwoHom x z
  | .src, .src, .src, _, _ => PUnit.unit
  | .src, .src, .dst, _, b => b
  | .src, .dst, .dst, b, _ => b
  | .dst, .dst, .dst, _, _ => PUnit.unit
  | .src, .dst, .src, _, e => PEmpty.elim e
  | .dst, .src, _, e, _ => PEmpty.elim e
  | .dst, .dst, .src, _, e => PEmpty.elim e

private instance : Category.{0} ParallelTwo where
  Hom := ParallelTwoHom
  id := parallelTwoId
  comp := parallelTwoComp
  id_comp := by
    intro x y f
    cases x <;> cases y <;> cases f <;> rfl
  comp_id := by
    intro x y f
    cases x <;> cases y <;> cases f <;> rfl
  assoc := by
    intro w x y z f g h
    cases w <;> cases x <;> cases y <;> cases z <;> cases f <;> cases g <;> cases h <;> rfl

private def constSrc : OneObj ⥤ ParallelTwo where
  obj _ := .src
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

private def constDst : OneObj ⥤ ParallelTwo where
  obj _ := .dst
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

private def phiFalse : constSrc ⟶ constDst where
  app _ := false
  naturality _ _ _ := rfl

private def factA0 : Fact phiFalse :=
  { c := .pt, d := .src, f := PUnit.unit, g := false, fac := rfl }

private def factA1 : Fact phiFalse :=
  { c := .pt, d := .dst, f := false, g := PUnit.unit, fac := rfl }

private lemma fact_ex_cases (X : Fact phiFalse) : X = factA0 ∨ X = factA1 := by
  rcases X with ⟨c, d, f, g, hfac⟩
  cases c
  cases d
  · cases f
    have hg : g = false := hfac
    subst hg
    exact Or.inl rfl
  · cases g
    have hf : f = false := hfac
    subst hf
    exact Or.inr rfl

private def bareB0 : BareCommaFiberProd constSrc constDst :=
  { fst := { left := .pt, right := .src, hom := PUnit.unit }
    snd := { left := .src, right := .pt, hom := false }
    eq_obj := rfl }

private def bareB1 : BareCommaFiberProd constSrc constDst :=
  { fst := { left := .pt, right := .src, hom := PUnit.unit }
    snd := { left := .src, right := .pt, hom := true }
    eq_obj := rfl }

private def bareB2 : BareCommaFiberProd constSrc constDst :=
  { fst := { left := .pt, right := .dst, hom := false }
    snd := { left := .dst, right := .pt, hom := PUnit.unit }
    eq_obj := rfl }

private lemma not_iso_B0_B1 (e : bareB0 ≅ bareB1) : False := by
  have hw := e.hom.snd.w
  cases e.hom.snd.left
  exact Bool.noConfusion hw

private lemma not_iso_B0_B2 (e : bareB0 ≅ bareB2) : False :=
  PEmpty.elim e.inv.fst.right

private lemma not_iso_B1_B2 (e : bareB1 ≅ bareB2) : False :=
  PEmpty.elim e.inv.fst.right

private def iso_of_inverse_eq (e : Fact phiFalse ≌ BareCommaFiberProd constSrc constDst)
    {X Y : BareCommaFiberProd constSrc constDst} (h : e.inverse.obj X = e.inverse.obj Y) :
    X ≅ Y :=
  (e.counitIso.app X).symm ≪≫ eqToIso (congrArg e.functor.obj h) ≪≫ e.counitIso.app Y

theorem bareCommaFiberProd_counterexample :
    ∃ (C : Type) (_ : Category.{0} C) (D : Type) (_ : Category.{0} D)
      (F G : C ⥤ D) (φ : F ⟶ G),
      ¬ Nonempty (Fact φ ≌ BareCommaFiberProd F G) := by
  refine ⟨OneObj, inferInstance, ParallelTwo, inferInstance, constSrc, constDst, phiFalse, ?_⟩
  rintro ⟨e⟩
  rcases fact_ex_cases (e.inverse.obj bareB0) with h0 | h0 <;>
  rcases fact_ex_cases (e.inverse.obj bareB1) with h1 | h1 <;>
  rcases fact_ex_cases (e.inverse.obj bareB2) with h2 | h2
  · exact not_iso_B0_B1 (iso_of_inverse_eq e (h0.trans h1.symm))
  · exact not_iso_B0_B1 (iso_of_inverse_eq e (h0.trans h1.symm))
  · exact not_iso_B0_B2 (iso_of_inverse_eq e (h0.trans h2.symm))
  · exact not_iso_B1_B2 (iso_of_inverse_eq e (h1.trans h2.symm))
  · exact not_iso_B1_B2 (iso_of_inverse_eq e (h1.trans h2.symm))
  · exact not_iso_B0_B2 (iso_of_inverse_eq e (h0.trans h2.symm))
  · exact not_iso_B0_B1 (iso_of_inverse_eq e (h0.trans h1.symm))
  · exact not_iso_B0_B1 (iso_of_inverse_eq e (h0.trans h1.symm))

end Part3Counterexample

/-! ### Part 4: Initial and Terminal Collapse -/

section Part4Collapse

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
variable {F G : C ⥤ D} (φ : F ⟶ G)

private lemma isInitial_eq {x y : D} (hx : IsInitialObj x) (f g : x ⟶ y) : f = g :=
  ((hx y).choose_spec f).trans ((hx y).choose_spec g).symm

private lemma isTerminal_eq {x y : D} (hx : IsTerminalObj x) (f g : y ⟶ x) : f = g :=
  ((hx y).choose_spec f).trans ((hx y).choose_spec g).symm

noncomputable def factEquivCommaRight_of_initial (hInit : ∀ c : C, IsInitialObj (F.obj c)) :
    Fact φ ≌ Comma (𝟭 D) G where
  functor :=
    { obj := fun X => { left := X.d, right := X.c, hom := X.g }
      map := fun u => { left := u.mid, right := u.left, w := u.wR }
      map_id := fun _ => by ext <;> rfl
      map_comp := fun _ _ => by ext <;> rfl }
  inverse :=
    { obj := fun Y =>
        { c := Y.right
          d := Y.left
          f := (hInit Y.right Y.left).choose
          g := Y.hom
          fac := isInitial_eq (hInit Y.right) _ _ }
      map := fun u =>
        { left := u.right
          mid := u.left
          wL := isInitial_eq (hInit _) _ _
          wR := u.w }
      map_id := fun _ => by apply FactHom.ext <;> rfl
      map_comp := fun _ _ => by apply FactHom.ext <;> rfl }
  unitIso :=
    NatIso.ofComponents
      (fun X =>
        { hom :=
            { left := 𝟙 X.c
              mid := 𝟙 X.d
              wL := isInitial_eq (hInit X.c) _ _
              wR := by simp }
          inv :=
            { left := 𝟙 X.c
              mid := 𝟙 X.d
              wL := isInitial_eq (hInit X.c) _ _
              wR := by simp }
          hom_inv_id := by apply FactHom.ext <;> exact Category.id_comp _
          inv_hom_id := by apply FactHom.ext <;> exact Category.id_comp _ })
      (fun u => by
        apply FactHom.ext
        · change u.left ≫ 𝟙 _ = 𝟙 _ ≫ u.left; simp
        · change u.mid ≫ 𝟙 _ = 𝟙 _ ≫ u.mid; simp)
  counitIso := Iso.refl _
  functor_unitIso_comp _ := by apply CommaMorphism.ext <;> exact Category.id_comp _

noncomputable def factEquivCommaLeft_of_terminal (hTerm : ∀ c : C, IsTerminalObj (G.obj c)) :
    Fact φ ≌ Comma F (𝟭 D) where
  functor :=
    { obj := fun X => { left := X.c, right := X.d, hom := X.f }
      map := fun u => { left := u.left, right := u.mid, w := u.wL }
      map_id := fun _ => by ext <;> rfl
      map_comp := fun _ _ => by ext <;> rfl }
  inverse :=
    { obj := fun Y =>
        { c := Y.left
          d := Y.right
          f := Y.hom
          g := (hTerm Y.left Y.right).choose
          fac := isTerminal_eq (hTerm Y.left) _ _ }
      map := fun u =>
        { left := u.left
          mid := u.right
          wL := u.w
          wR := isTerminal_eq (hTerm _) _ _ }
      map_id := fun _ => by apply FactHom.ext <;> rfl
      map_comp := fun _ _ => by apply FactHom.ext <;> rfl }
  unitIso :=
    NatIso.ofComponents
      (fun X =>
        { hom :=
            { left := 𝟙 X.c
              mid := 𝟙 X.d
              wL := by simp
              wR := isTerminal_eq (hTerm X.c) _ _ }
          inv :=
            { left := 𝟙 X.c
              mid := 𝟙 X.d
              wL := by simp
              wR := isTerminal_eq (hTerm X.c) _ _ }
          hom_inv_id := by apply FactHom.ext <;> exact Category.id_comp _
          inv_hom_id := by apply FactHom.ext <;> exact Category.id_comp _ })
      (fun u => by
        apply FactHom.ext
        · change u.left ≫ 𝟙 _ = 𝟙 _ ≫ u.left; simp
        · change u.mid ≫ 𝟙 _ = 𝟙 _ ≫ u.mid; simp)
  counitIso := Iso.refl _
  functor_unitIso_comp _ := by apply CommaMorphism.ext <;> exact Category.id_comp _

end Part4Collapse

/-! ### Part 5: General Poset-Indexed Bi-Lax Limit -/

section Part5Poset

variable {P : Type u} [PartialOrder P] (S : PosetNatSystem.{u, u, v} P)

private lemma pc_eqL (Y : PosetCommaPullback S) (p : P) : Y.fst.fst.obj p = Y.snd.val p :=
  congrFun (congrArg PosetDiagCone.objL Y.eq_obj) p

private lemma pc_eqR (Y : PosetCommaPullback S) (p : P) : Y.fst.snd.obj p = Y.snd.val p :=
  congrFun (congrArg PosetDiagCone.objR Y.eq_obj) p

private lemma pc_eqM (Y : PosetCommaPullback S) (p : P) : Y.fst.fst.obj p = Y.fst.snd.obj p :=
  congrFun (congrArg PiObj.val Y.fst.eq_obj) p

private lemma pc_homL {X Y : PosetCommaPullback S} (u : X ⟶ Y) (p : P) :
    u.fst.fst.comp p ≫ eqToHom (pc_eqL S Y p) = eqToHom (pc_eqL S X p) ≫ u.snd.app p := by
  have h := congrFun (congrArg PosetDiagConeHom.compL u.eq_hom) p
  change u.fst.fst.comp p ≫ (eqToHom Y.eq_obj).compL p =
    (eqToHom X.eq_obj).compL p ≫ u.snd.app p at h
  rw [eqToHom_posetDiag_compL, eqToHom_posetDiag_compL] at h
  exact h

private lemma pc_homR {X Y : PosetCommaPullback S} (u : X ⟶ Y) (p : P) :
    u.fst.snd.comp p ≫ eqToHom (pc_eqR S Y p) = eqToHom (pc_eqR S X p) ≫ u.snd.app p := by
  have h := congrFun (congrArg PosetDiagConeHom.compR u.eq_hom) p
  change u.fst.snd.comp p ≫ (eqToHom Y.eq_obj).compR p =
    (eqToHom X.eq_obj).compR p ≫ u.snd.app p at h
  rw [eqToHom_posetDiag_compR, eqToHom_posetDiag_compR] at h
  exact h

private lemma pc_homM {X Y : PosetCommaPullback S} (u : X ⟶ Y) (p : P) :
    u.fst.fst.comp p ≫ eqToHom (pc_eqM S Y p) = eqToHom (pc_eqM S X p) ≫ u.fst.snd.comp p := by
  have h := congrFun (congrArg PiHom.app u.fst.eq_hom) p
  change u.fst.fst.comp p ≫ (eqToHom Y.fst.eq_obj).app p =
    (eqToHom X.fst.eq_obj).app p ≫ u.fst.snd.comp p at h
  rw [eqToHom_piObj_app', eqToHom_piObj_app'] at h
  exact h

private lemma posetToCommaPullback_eq_obj (X : PosetBiLaxLim S) :
    (posetCompToDiag S).obj
      { fst := { obj := X.obj, f := X.f }
        snd := { obj := X.obj, g := X.g }
        eq_obj := rfl } =
    (posetPhiSection S).obj ⟨X.obj⟩ := by
  have h : (fun {p q : P} (hpq : p < q) =>
      X.f hpq ≫ eqToHom (rfl : X.obj q = X.obj q) ≫ X.g hpq) =
      (fun {p q : P} (hpq : p < q) => (S.φ hpq).app (X.obj p)) := by
    funext p q hpq
    simp only [eqToHom_refl, Category.id_comp, X.fac hpq]
  exact congrArg (PosetDiagCone.mk X.obj X.obj) h

private def posetToCommaPullback : PosetBiLaxLim S ⥤ PosetCommaPullback S where
  obj X :=
    { fst :=
        { fst := { obj := X.obj, f := X.f }
          snd := { obj := X.obj, g := X.g }
          eq_obj := rfl }
      snd := ⟨X.obj⟩
      eq_obj := posetToCommaPullback_eq_obj S X }
  map {X Y} u :=
    { fst :=
        { fst := { comp := u.comp, wL := u.wL }
          snd := { comp := u.comp, wR := u.wR }
          eq_hom := by
            apply PiHom.ext
            intro p
            change u.comp p ≫ (eqToHom (rfl : (⟨Y.obj⟩ : PiObj S.C) = ⟨Y.obj⟩)).app p =
              (eqToHom (rfl : (⟨X.obj⟩ : PiObj S.C) = ⟨X.obj⟩)).app p ≫ u.comp p
            rw [eqToHom_piObj_app', eqToHom_piObj_app', eqToHom_refl, eqToHom_refl,
                Category.comp_id, Category.id_comp] }
      snd := ⟨u.comp⟩
      eq_hom := by
        apply PosetDiagConeHom.ext
        · intro p
          change u.comp p ≫ (eqToHom (posetToCommaPullback_eq_obj S Y)).compL p =
            (eqToHom (posetToCommaPullback_eq_obj S X)).compL p ≫ u.comp p
          rw [eqToHom_posetDiag_compL, eqToHom_posetDiag_compL]
          change u.comp p ≫ eqToHom (rfl : Y.obj p = Y.obj p) =
            eqToHom (rfl : X.obj p = X.obj p) ≫ u.comp p
          rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
        · intro p
          change u.comp p ≫ (eqToHom (posetToCommaPullback_eq_obj S Y)).compR p =
            (eqToHom (posetToCommaPullback_eq_obj S X)).compR p ≫ u.comp p
          rw [eqToHom_posetDiag_compR, eqToHom_posetDiag_compR]
          change u.comp p ≫ eqToHom (rfl : Y.obj p = Y.obj p) =
            eqToHom (rfl : X.obj p = X.obj p) ≫ u.comp p
          rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] }
  map_id _ := by
    apply StrictPullbackHom.ext
    · apply StrictPullbackHom.ext
      · apply PosetLeftLaxLimHom.ext; intro p; rfl
      · apply PosetRightLaxLimHom.ext; intro p; rfl
    · apply PiHom.ext; intro p; rfl
  map_comp _ _ := by
    apply StrictPullbackHom.ext
    · apply StrictPullbackHom.ext
      · apply PosetLeftLaxLimHom.ext; intro p; rfl
      · apply PosetRightLaxLimHom.ext; intro p; rfl
    · apply PiHom.ext; intro p; rfl

private def posetCommaPullbackToBiLax : PosetCommaPullback S ⥤ PosetBiLaxLim S where
  obj Y :=
    { obj := Y.snd.val
      f := fun {p q} h =>
        eqToHom (congrArg (S.F h).obj (pc_eqL S Y p).symm) ≫
          Y.fst.fst.f h ≫ eqToHom (pc_eqL S Y q)
      g := fun {p q} h =>
        eqToHom (pc_eqL S Y q).symm ≫ eqToHom (pc_eqM S Y q) ≫
          Y.fst.snd.g h ≫ eqToHom (congrArg (S.G h).obj (pc_eqR S Y p))
      fac := fun {p q} h => by
        have hEq := posetDiagCone_hom_eq_of_eq Y.eq_obj h
        change eqToHom (congrArg (S.F h).obj (pc_eqL S Y p).symm) ≫
            (Y.fst.fst.f h ≫ eqToHom (pc_eqM S Y q) ≫ Y.fst.snd.g h) ≫
            eqToHom (congrArg (S.G h).obj (pc_eqR S Y p)) = (S.φ h).app (Y.snd.val p) at hEq
        have hCancel : eqToHom (pc_eqL S Y q) ≫ eqToHom (pc_eqL S Y q).symm = 𝟙 _ :=
          eqToHom_cancel_left (pc_eqL S Y q)
        calc
          (eqToHom (congrArg (S.F h).obj (pc_eqL S Y p).symm) ≫
              Y.fst.fst.f h ≫ eqToHom (pc_eqL S Y q)) ≫
            (eqToHom (pc_eqL S Y q).symm ≫ eqToHom (pc_eqM S Y q) ≫
              Y.fst.snd.g h ≫ eqToHom (congrArg (S.G h).obj (pc_eqR S Y p)))
              = eqToHom (congrArg (S.F h).obj (pc_eqL S Y p).symm) ≫
                  Y.fst.fst.f h ≫ (eqToHom (pc_eqL S Y q) ≫ eqToHom (pc_eqL S Y q).symm) ≫
                  eqToHom (pc_eqM S Y q) ≫ Y.fst.snd.g h ≫
                  eqToHom (congrArg (S.G h).obj (pc_eqR S Y p)) := by
                simp only [Category.assoc]
          _ = eqToHom (congrArg (S.F h).obj (pc_eqL S Y p).symm) ≫
                (Y.fst.fst.f h ≫ eqToHom (pc_eqM S Y q) ≫ Y.fst.snd.g h) ≫
                eqToHom (congrArg (S.G h).obj (pc_eqR S Y p)) := by
                rw [hCancel, Category.id_comp]; simp only [Category.assoc]
          _ = (S.φ h).app (Y.snd.val p) := hEq }
  map {X Y} u :=
    { comp := u.snd.app
      wL := fun {p q} h => by
        have hLp' := eqToHom_sq_flip (pc_eqL S X p) (pc_eqL S Y p) (pc_homL S u p)
        have hLq := pc_homL S u q
        have hFL := congrArg (S.F h).map hLp'
        simp only [(S.F h).map_comp, map_eqToHom'] at hFL
        calc
          (S.F h).map (u.snd.app p) ≫
              (eqToHom (congrArg (S.F h).obj (pc_eqL S Y p).symm) ≫
                Y.fst.fst.f h ≫ eqToHom (pc_eqL S Y q))
              = ((S.F h).map (u.snd.app p) ≫ eqToHom (congrArg (S.F h).obj (pc_eqL S Y p).symm)) ≫
                  Y.fst.fst.f h ≫ eqToHom (pc_eqL S Y q) := by
                rw [Category.assoc]
          _ = (eqToHom (congrArg (S.F h).obj (pc_eqL S X p).symm) ≫
                (S.F h).map (u.fst.fst.comp p)) ≫
                Y.fst.fst.f h ≫ eqToHom (pc_eqL S Y q) := by
                rw [hFL]
          _ = eqToHom (congrArg (S.F h).obj (pc_eqL S X p).symm) ≫
                ((S.F h).map (u.fst.fst.comp p) ≫ Y.fst.fst.f h) ≫ eqToHom (pc_eqL S Y q) := by
                simp only [Category.assoc]
          _ = eqToHom (congrArg (S.F h).obj (pc_eqL S X p).symm) ≫
                X.fst.fst.f h ≫ (u.fst.fst.comp q ≫ eqToHom (pc_eqL S Y q)) := by
                rw [u.fst.fst.wL h]; simp only [Category.assoc]
          _ = eqToHom (congrArg (S.F h).obj (pc_eqL S X p).symm) ≫
                X.fst.fst.f h ≫ (eqToHom (pc_eqL S X q) ≫ u.snd.app q) := by
                rw [hLq]
          _ = (eqToHom (congrArg (S.F h).obj (pc_eqL S X p).symm) ≫
                X.fst.fst.f h ≫ eqToHom (pc_eqL S X q)) ≫ u.snd.app q := by
                simp only [Category.assoc]
      wR := fun {p q} h => by
        have hLq' := eqToHom_sq_flip (pc_eqL S X q) (pc_eqL S Y q) (pc_homL S u q)
        have hmid := pc_homM S u q
        have hGR := congrArg (S.G h).map (pc_homR S u p)
        simp only [(S.G h).map_comp, map_eqToHom'] at hGR
        calc
          u.snd.app q ≫
              (eqToHom (pc_eqL S Y q).symm ≫ eqToHom (pc_eqM S Y q) ≫
                Y.fst.snd.g h ≫ eqToHom (congrArg (S.G h).obj (pc_eqR S Y p)))
              = (u.snd.app q ≫ eqToHom (pc_eqL S Y q).symm) ≫ eqToHom (pc_eqM S Y q) ≫
                  Y.fst.snd.g h ≫ eqToHom (congrArg (S.G h).obj (pc_eqR S Y p)) := by
                rw [Category.assoc]
          _ = eqToHom (pc_eqL S X q).symm ≫ (u.fst.fst.comp q ≫ eqToHom (pc_eqM S Y q)) ≫
                Y.fst.snd.g h ≫ eqToHom (congrArg (S.G h).obj (pc_eqR S Y p)) := by
                rw [← hLq']; simp only [Category.assoc]
          _ = eqToHom (pc_eqL S X q).symm ≫ eqToHom (pc_eqM S X q) ≫
                (u.fst.snd.comp q ≫ Y.fst.snd.g h) ≫
                eqToHom (congrArg (S.G h).obj (pc_eqR S Y p)) := by
                rw [hmid]; simp only [Category.assoc]
          _ = eqToHom (pc_eqL S X q).symm ≫ eqToHom (pc_eqM S X q) ≫
                X.fst.snd.g h ≫ ((S.G h).map (u.fst.snd.comp p) ≫
                  eqToHom (congrArg (S.G h).obj (pc_eqR S Y p))) := by
                rw [u.fst.snd.wR h]; simp only [Category.assoc]
          _ = eqToHom (pc_eqL S X q).symm ≫ eqToHom (pc_eqM S X q) ≫
                X.fst.snd.g h ≫ (eqToHom (congrArg (S.G h).obj (pc_eqR S X p)) ≫
                  (S.G h).map (u.snd.app p)) := by
                rw [hGR]
          _ = (eqToHom (pc_eqL S X q).symm ≫ eqToHom (pc_eqM S X q) ≫
                X.fst.snd.g h ≫ eqToHom (congrArg (S.G h).obj (pc_eqR S X p))) ≫
                (S.G h).map (u.snd.app p) := by
                simp only [Category.assoc] }
  map_id _ := by apply PosetBiLaxLimHom.ext; intro p; rfl
  map_comp _ _ := by apply PosetBiLaxLimHom.ext; intro p; rfl

private def posetCommaUnitIso :
    𝟭 (PosetBiLaxLim S) ≅ posetToCommaPullback S ⋙ posetCommaPullbackToBiLax S :=
  NatIso.ofComponents
    (fun X =>
      { hom :=
          { comp := fun p => 𝟙 (X.obj p)
            wL := fun {p q} h => by
              change (S.F h).map (𝟙 (X.obj p)) ≫
                eqToHom (rfl : (S.F h).obj (X.obj p) = (S.F h).obj (X.obj p)) ≫
                X.f h ≫ eqToHom (rfl : X.obj q = X.obj q) = X.f h ≫ 𝟙 (X.obj q)
              simp
            wR := fun {p q} h => by
              change 𝟙 (X.obj q) ≫ eqToHom (rfl : X.obj q = X.obj q) ≫
                eqToHom (rfl : X.obj q = X.obj q) ≫ X.g h ≫
                eqToHom (rfl : (S.G h).obj (X.obj p) = (S.G h).obj (X.obj p)) =
                X.g h ≫ (S.G h).map (𝟙 (X.obj p))
              simp }
        inv :=
          { comp := fun p => 𝟙 (X.obj p)
            wL := fun {p q} h => by
              change (S.F h).map (𝟙 (X.obj p)) ≫ X.f h =
                (eqToHom (rfl : (S.F h).obj (X.obj p) = (S.F h).obj (X.obj p)) ≫
                  X.f h ≫ eqToHom (rfl : X.obj q = X.obj q)) ≫ 𝟙 (X.obj q)
              simp
            wR := fun {p q} h => by
              change 𝟙 (X.obj q) ≫ X.g h =
                (eqToHom (rfl : X.obj q = X.obj q) ≫ eqToHom (rfl : X.obj q = X.obj q) ≫
                  X.g h ≫ eqToHom (rfl : (S.G h).obj (X.obj p) = (S.G h).obj (X.obj p))) ≫
                (S.G h).map (𝟙 (X.obj p))
              simp }
        hom_inv_id := by apply PosetBiLaxLimHom.ext; intro p; exact Category.id_comp _
        inv_hom_id := by apply PosetBiLaxLimHom.ext; intro p; exact Category.id_comp _ })
    (fun u => by
      apply PosetBiLaxLimHom.ext
      intro p
      change u.comp p ≫ 𝟙 _ = 𝟙 _ ≫ u.comp p; simp)

private def posetCommaCounitIso :
    posetCommaPullbackToBiLax S ⋙ posetToCommaPullback S ≅ 𝟭 (PosetCommaPullback S) :=
  NatIso.ofComponents
    (fun Y =>
      { hom :=
          { fst :=
              { fst :=
                  { comp := fun p => eqToHom (pc_eqL S Y p).symm
                    wL := fun {p q} h => by
                      change (S.F h).map (eqToHom (pc_eqL S Y p).symm) ≫ Y.fst.fst.f h =
                        (eqToHom (congrArg (S.F h).obj (pc_eqL S Y p).symm) ≫
                          Y.fst.fst.f h ≫ eqToHom (pc_eqL S Y q)) ≫
                          eqToHom (pc_eqL S Y q).symm
                      rw [map_eqToHom', Category.assoc, Category.assoc, eqToHom_cancel_left,
                          Category.comp_id] }
                snd :=
                  { comp := fun p => eqToHom (pc_eqR S Y p).symm
                    wR := fun {p q} h => by
                      change eqToHom (pc_eqR S Y q).symm ≫ Y.fst.snd.g h =
                        (eqToHom (pc_eqL S Y q).symm ≫ eqToHom (pc_eqM S Y q) ≫
                          Y.fst.snd.g h ≫ eqToHom (congrArg (S.G h).obj (pc_eqR S Y p))) ≫
                          (S.G h).map (eqToHom (pc_eqR S Y p).symm)
                      rw [map_eqToHom', Category.assoc, Category.assoc, Category.assoc,
                          eqToHom_comp_eqToHom, eqToHom_refl, Category.comp_id,
                          ← Category.assoc, eqToHom_comp_eqToHom] }
                eq_hom := by
                  apply PiHom.ext
                  intro p
                  change eqToHom (pc_eqL S Y p).symm ≫ (eqToHom Y.fst.eq_obj).app p =
                    (eqToHom (rfl : Y.snd = Y.snd)).app p ≫ eqToHom (pc_eqR S Y p).symm
                  rw [eqToHom_piObj_app', eqToHom_piObj_app']
                  change eqToHom (pc_eqL S Y p).symm ≫ eqToHom (pc_eqM S Y p) =
                    eqToHom (rfl : Y.snd.val p = Y.snd.val p) ≫ eqToHom (pc_eqR S Y p).symm
                  rw [eqToHom_comp_eqToHom, eqToHom_refl, Category.id_comp] }
            snd := 𝟙 Y.snd
            eq_hom := by
              apply PosetDiagConeHom.ext
              · intro p
                change eqToHom (pc_eqL S Y p).symm ≫ (eqToHom Y.eq_obj).compL p =
                  (eqToHom (posetToCommaPullback_eq_obj S ((posetCommaPullbackToBiLax S).obj Y))).compL p ≫
                    𝟙 (Y.snd.val p)
                rw [eqToHom_posetDiag_compL, eqToHom_posetDiag_compL]
                change eqToHom (pc_eqL S Y p).symm ≫ eqToHom (pc_eqL S Y p) =
                  eqToHom (rfl : Y.snd.val p = Y.snd.val p) ≫ 𝟙 (Y.snd.val p)
                rw [eqToHom_comp_eqToHom, eqToHom_refl, Category.id_comp]
              · intro p
                change eqToHom (pc_eqR S Y p).symm ≫ (eqToHom Y.eq_obj).compR p =
                  (eqToHom (posetToCommaPullback_eq_obj S ((posetCommaPullbackToBiLax S).obj Y))).compR p ≫
                    𝟙 (Y.snd.val p)
                rw [eqToHom_posetDiag_compR, eqToHom_posetDiag_compR]
                change eqToHom (pc_eqR S Y p).symm ≫ eqToHom (pc_eqR S Y p) =
                  eqToHom (rfl : Y.snd.val p = Y.snd.val p) ≫ 𝟙 (Y.snd.val p)
                rw [eqToHom_comp_eqToHom, eqToHom_refl, Category.id_comp] }
        inv :=
          { fst :=
              { fst :=
                  { comp := fun p => eqToHom (pc_eqL S Y p)
                    wL := fun {p q} h => by
                      change (S.F h).map (eqToHom (pc_eqL S Y p)) ≫
                        (eqToHom (congrArg (S.F h).obj (pc_eqL S Y p).symm) ≫
                          Y.fst.fst.f h ≫ eqToHom (pc_eqL S Y q)) =
                        Y.fst.fst.f h ≫ eqToHom (pc_eqL S Y q)
                      rw [map_eqToHom', ← Category.assoc, eqToHom_comp_eqToHom, eqToHom_refl,
                          Category.id_comp] }
                snd :=
                  { comp := fun p => eqToHom (pc_eqR S Y p)
                    wR := fun {p q} h => by
                      change eqToHom (pc_eqR S Y q) ≫
                        (eqToHom (pc_eqL S Y q).symm ≫ eqToHom (pc_eqM S Y q) ≫
                          Y.fst.snd.g h ≫ eqToHom (congrArg (S.G h).obj (pc_eqR S Y p))) =
                        Y.fst.snd.g h ≫ (S.G h).map (eqToHom (pc_eqR S Y p))
                      rw [map_eqToHom', ← Category.assoc, eqToHom_comp_eqToHom, ← Category.assoc,
                          eqToHom_comp_eqToHom, eqToHom_refl, Category.id_comp] }
                eq_hom := by
                  apply PiHom.ext
                  intro p
                  change eqToHom (pc_eqL S Y p) ≫ (eqToHom (rfl : Y.snd = Y.snd)).app p =
                    (eqToHom Y.fst.eq_obj).app p ≫ eqToHom (pc_eqR S Y p)
                  rw [eqToHom_piObj_app', eqToHom_piObj_app']
                  change eqToHom (pc_eqL S Y p) ≫ eqToHom (rfl : Y.snd.val p = Y.snd.val p) =
                    eqToHom (pc_eqM S Y p) ≫ eqToHom (pc_eqR S Y p)
                  rw [eqToHom_refl, Category.comp_id, eqToHom_comp_eqToHom] }
            snd := 𝟙 Y.snd
            eq_hom := by
              apply PosetDiagConeHom.ext
              · intro p
                change eqToHom (pc_eqL S Y p) ≫
                  (eqToHom (posetToCommaPullback_eq_obj S ((posetCommaPullbackToBiLax S).obj Y))).compL p =
                  (eqToHom Y.eq_obj).compL p ≫ 𝟙 (Y.snd.val p)
                rw [eqToHom_posetDiag_compL, eqToHom_posetDiag_compL]
                change eqToHom (pc_eqL S Y p) ≫ eqToHom (rfl : Y.snd.val p = Y.snd.val p) =
                  eqToHom (pc_eqL S Y p) ≫ 𝟙 (Y.snd.val p)
                rw [eqToHom_refl]
              · intro p
                change eqToHom (pc_eqR S Y p) ≫
                  (eqToHom (posetToCommaPullback_eq_obj S ((posetCommaPullbackToBiLax S).obj Y))).compR p =
                  (eqToHom Y.eq_obj).compR p ≫ 𝟙 (Y.snd.val p)
                rw [eqToHom_posetDiag_compR, eqToHom_posetDiag_compR]
                change eqToHom (pc_eqR S Y p) ≫ eqToHom (rfl : Y.snd.val p = Y.snd.val p) =
                  eqToHom (pc_eqR S Y p) ≫ 𝟙 (Y.snd.val p)
                rw [eqToHom_refl] }
        hom_inv_id := by
          apply StrictPullbackHom.ext
          · apply StrictPullbackHom.ext
            · apply PosetLeftLaxLimHom.ext; intro p
              change eqToHom (pc_eqL S Y p).symm ≫ eqToHom (pc_eqL S Y p) = 𝟙 _
              rw [eqToHom_comp_eqToHom, eqToHom_refl]
            · apply PosetRightLaxLimHom.ext; intro p
              change eqToHom (pc_eqR S Y p).symm ≫ eqToHom (pc_eqR S Y p) = 𝟙 _
              rw [eqToHom_comp_eqToHom, eqToHom_refl]
          · apply PiHom.ext; intro p; exact Category.id_comp _
        inv_hom_id := by
          apply StrictPullbackHom.ext
          · apply StrictPullbackHom.ext
            · apply PosetLeftLaxLimHom.ext; intro p
              change eqToHom (pc_eqL S Y p) ≫ eqToHom (pc_eqL S Y p).symm = 𝟙 _
              rw [eqToHom_comp_eqToHom, eqToHom_refl]
            · apply PosetRightLaxLimHom.ext; intro p
              change eqToHom (pc_eqR S Y p) ≫ eqToHom (pc_eqR S Y p).symm = 𝟙 _
              rw [eqToHom_comp_eqToHom, eqToHom_refl]
          · apply PiHom.ext; intro p; exact Category.id_comp _ })
    (fun {X Y} u => by
      apply StrictPullbackHom.ext
      · apply StrictPullbackHom.ext
        · apply PosetLeftLaxLimHom.ext; intro p
          exact (eqToHom_sq_flip (pc_eqL S X p) (pc_eqL S Y p) (pc_homL S u p)).symm
        · apply PosetRightLaxLimHom.ext; intro p
          exact (eqToHom_sq_flip (pc_eqR S X p) (pc_eqR S Y p) (pc_homR S u p)).symm
      · apply PiHom.ext; intro p
        change u.snd.app p ≫ 𝟙 _ = 𝟙 _ ≫ u.snd.app p; simp)

def posetBiLaxLimEquivCommaPullback : PosetBiLaxLim S ≌ PosetCommaPullback S where
  functor := posetToCommaPullback S
  inverse := posetCommaPullbackToBiLax S
  unitIso := posetCommaUnitIso S
  counitIso := posetCommaCounitIso S
  functor_unitIso_comp X := by
    apply StrictPullbackHom.ext
    · apply StrictPullbackHom.ext
      · apply PosetLeftLaxLimHom.ext; intro p
        change 𝟙 (X.obj p) ≫ eqToHom (rfl : X.obj p = X.obj p) = 𝟙 (X.obj p); simp
      · apply PosetRightLaxLimHom.ext; intro p
        change 𝟙 (X.obj p) ≫ eqToHom (rfl : X.obj p = X.obj p) = 𝟙 (X.obj p); simp
    · apply PiHom.ext; intro p; exact Category.id_comp _

noncomputable def posetBiLaxLimEquivRight_of_initial
    (hInit : ∀ {p q : P} (h : p < q) (c : S.C p), IsInitialObj ((S.F h).obj c)) :
    PosetBiLaxLim S ≌ PosetRightLaxLim S where
  functor :=
    { obj := fun X => { obj := X.obj, g := X.g }
      map := fun u => { comp := u.comp, wR := u.wR }
      map_id := fun _ => by apply PosetRightLaxLimHom.ext; intro p; rfl
      map_comp := fun _ _ => by apply PosetRightLaxLimHom.ext; intro p; rfl }
  inverse :=
    { obj := fun Y =>
        { obj := Y.obj
          f := fun h => (hInit h (Y.obj _) (Y.obj _)).choose
          g := Y.g
          fac := fun h => isInitial_eq (hInit h (Y.obj _)) _ _ }
      map := fun u =>
        { comp := u.comp
          wL := fun h => isInitial_eq (hInit h _) _ _
          wR := u.wR }
      map_id := fun _ => by apply PosetBiLaxLimHom.ext; intro p; rfl
      map_comp := fun _ _ => by apply PosetBiLaxLimHom.ext; intro p; rfl }
  unitIso :=
    NatIso.ofComponents
      (fun X =>
        { hom :=
            { comp := fun p => 𝟙 (X.obj p)
              wL := fun h => isInitial_eq (hInit h (X.obj _)) _ _
              wR := fun _ => by simp }
          inv :=
            { comp := fun p => 𝟙 (X.obj p)
              wL := fun h => isInitial_eq (hInit h (X.obj _)) _ _
              wR := fun _ => by simp }
          hom_inv_id := by apply PosetBiLaxLimHom.ext; intro p; exact Category.id_comp _
          inv_hom_id := by apply PosetBiLaxLimHom.ext; intro p; exact Category.id_comp _ })
      (fun u => by
        apply PosetBiLaxLimHom.ext; intro p
        change u.comp p ≫ 𝟙 _ = 𝟙 _ ≫ u.comp p; simp)
  counitIso := Iso.refl _
  functor_unitIso_comp _ := by apply PosetRightLaxLimHom.ext; intro p; exact Category.id_comp _

noncomputable def posetBiLaxLimEquivLeft_of_terminal
    (hTerm : ∀ {p q : P} (h : p < q) (c : S.C p), IsTerminalObj ((S.G h).obj c)) :
    PosetBiLaxLim S ≌ PosetLeftLaxLim S where
  functor :=
    { obj := fun X => { obj := X.obj, f := X.f }
      map := fun u => { comp := u.comp, wL := u.wL }
      map_id := fun _ => by apply PosetLeftLaxLimHom.ext; intro p; rfl
      map_comp := fun _ _ => by apply PosetLeftLaxLimHom.ext; intro p; rfl }
  inverse :=
    { obj := fun Y =>
        { obj := Y.obj
          f := Y.f
          g := fun h => (hTerm h (Y.obj _) (Y.obj _)).choose
          fac := fun h => isTerminal_eq (hTerm h (Y.obj _)) _ _ }
      map := fun u =>
        { comp := u.comp
          wL := u.wL
          wR := fun h => isTerminal_eq (hTerm h _) _ _ }
      map_id := fun _ => by apply PosetBiLaxLimHom.ext; intro p; rfl
      map_comp := fun _ _ => by apply PosetBiLaxLimHom.ext; intro p; rfl }
  unitIso :=
    NatIso.ofComponents
      (fun X =>
        { hom :=
            { comp := fun p => 𝟙 (X.obj p)
              wL := fun _ => by simp
              wR := fun h => isTerminal_eq (hTerm h (X.obj _)) _ _ }
          inv :=
            { comp := fun p => 𝟙 (X.obj p)
              wL := fun _ => by simp
              wR := fun h => isTerminal_eq (hTerm h (X.obj _)) _ _ }
          hom_inv_id := by apply PosetBiLaxLimHom.ext; intro p; exact Category.id_comp _
          inv_hom_id := by apply PosetBiLaxLimHom.ext; intro p; exact Category.id_comp _ })
      (fun u => by
        apply PosetBiLaxLimHom.ext; intro p
        change u.comp p ≫ 𝟙 _ = 𝟙 _ ≫ u.comp p; simp)
  counitIso := Iso.refl _
  functor_unitIso_comp _ := by apply PosetLeftLaxLimHom.ext; intro p; exact Category.id_comp _

end Part5Poset

/-! ### Part 5B: Exact `TwoPoset` Specialization -/

section Part5TwoPoset

private lemma twoPoset_zero_lt_one : TwoPoset.zero < TwoPoset.one :=
  ⟨Or.inl rfl, by rintro (h | h) <;> cases h⟩

def twoPosetBiLaxLimEquivFact {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F G : C ⥤ D} (φ : F ⟶ G) :
    PosetBiLaxLim (twoPosetSystem φ) ≌ Fact φ where
  functor :=
    { obj := fun X =>
        { c := X.obj .zero
          d := X.obj .one
          f := X.f twoPoset_zero_lt_one
          g := X.g twoPoset_zero_lt_one
          fac := X.fac twoPoset_zero_lt_one }
      map := fun u =>
        { left := u.comp .zero
          mid := u.comp .one
          wL := u.wL twoPoset_zero_lt_one
          wR := u.wR twoPoset_zero_lt_one }
      map_id := fun _ => by apply FactHom.ext <;> rfl
      map_comp := fun _ _ => by apply FactHom.ext <;> rfl }
  inverse :=
    { obj := fun X =>
        { obj := fun
            | .zero => X.c
            | .one => X.d
          f := fun {p q} h => match p, q, h with
            | .zero, .one, _ => X.f
            | .zero, .zero, h => absurd h.2 (by intro h'; exact h' (Or.inl rfl))
            | .one, .zero, h => absurd h.1 (by rintro (h' | h') <;> cases h')
            | .one, .one, h => absurd h.2 (by intro h'; exact h' (Or.inr rfl))
          g := fun {p q} h => match p, q, h with
            | .zero, .one, _ => X.g
            | .zero, .zero, h => absurd h.2 (by intro h'; exact h' (Or.inl rfl))
            | .one, .zero, h => absurd h.1 (by rintro (h' | h') <;> cases h')
            | .one, .one, h => absurd h.2 (by intro h'; exact h' (Or.inr rfl))
          fac := fun {p q} h => match p, q, h with
            | .zero, .one, _ => X.fac
            | .zero, .zero, h => absurd h.2 (by intro h'; exact h' (Or.inl rfl))
            | .one, .zero, h => absurd h.1 (by rintro (h' | h') <;> cases h')
            | .one, .one, h => absurd h.2 (by intro h'; exact h' (Or.inr rfl)) }
      map := fun u =>
        { comp := fun
            | .zero => u.left
            | .one => u.mid
          wL := fun {p q} h => match p, q, h with
            | .zero, .one, _ => u.wL
            | .zero, .zero, h => absurd h.2 (by intro h'; exact h' (Or.inl rfl))
            | .one, .zero, h => absurd h.1 (by rintro (h' | h') <;> cases h')
            | .one, .one, h => absurd h.2 (by intro h'; exact h' (Or.inr rfl))
          wR := fun {p q} h => match p, q, h with
            | .zero, .one, _ => u.wR
            | .zero, .zero, h => absurd h.2 (by intro h'; exact h' (Or.inl rfl))
            | .one, .zero, h => absurd h.1 (by rintro (h' | h') <;> cases h')
            | .one, .one, h => absurd h.2 (by intro h'; exact h' (Or.inr rfl)) }
      map_id := fun _ => by apply PosetBiLaxLimHom.ext; intro p; cases p <;> rfl
      map_comp := fun _ _ => by apply PosetBiLaxLimHom.ext; intro p; cases p <;> rfl }
  unitIso :=
    NatIso.ofComponents
      (fun X =>
        { hom :=
            { comp := fun
                | .zero => 𝟙 (X.obj .zero)
                | .one => 𝟙 (X.obj .one)
              wL := fun {p q} h => match p, q, h with
                | .zero, .one, _ => by
                    let c0 : C := X.obj .zero
                    let d1 : D := X.obj .one
                    let f01 : F.obj c0 ⟶ d1 := X.f twoPoset_zero_lt_one
                    change F.map (𝟙 c0) ≫ f01 = f01 ≫ 𝟙 d1
                    rw [F.map_id, Category.id_comp, Category.comp_id]
                | .zero, .zero, h => absurd h.2 (by intro h'; exact h' (Or.inl rfl))
                | .one, .zero, h => absurd h.1 (by rintro (h' | h') <;> cases h')
                | .one, .one, h => absurd h.2 (by intro h'; exact h' (Or.inr rfl))
              wR := fun {p q} h => match p, q, h with
                | .zero, .one, _ => by
                    let c0 : C := X.obj .zero
                    let d1 : D := X.obj .one
                    let g01 : d1 ⟶ G.obj c0 := X.g twoPoset_zero_lt_one
                    change 𝟙 d1 ≫ g01 = g01 ≫ G.map (𝟙 c0)
                    rw [G.map_id, Category.id_comp, Category.comp_id]
                | .zero, .zero, h => absurd h.2 (by intro h'; exact h' (Or.inl rfl))
                | .one, .zero, h => absurd h.1 (by rintro (h' | h') <;> cases h')
                | .one, .one, h => absurd h.2 (by intro h'; exact h' (Or.inr rfl)) }
          inv :=
            { comp := fun
                | .zero => 𝟙 (X.obj .zero)
                | .one => 𝟙 (X.obj .one)
              wL := fun {p q} h => match p, q, h with
                | .zero, .one, _ => by
                    let c0 : C := X.obj .zero
                    let d1 : D := X.obj .one
                    let f01 : F.obj c0 ⟶ d1 := X.f twoPoset_zero_lt_one
                    change F.map (𝟙 c0) ≫ f01 = f01 ≫ 𝟙 d1
                    rw [F.map_id, Category.id_comp, Category.comp_id]
                | .zero, .zero, h => absurd h.2 (by intro h'; exact h' (Or.inl rfl))
                | .one, .zero, h => absurd h.1 (by rintro (h' | h') <;> cases h')
                | .one, .one, h => absurd h.2 (by intro h'; exact h' (Or.inr rfl))
              wR := fun {p q} h => match p, q, h with
                | .zero, .one, _ => by
                    let c0 : C := X.obj .zero
                    let d1 : D := X.obj .one
                    let g01 : d1 ⟶ G.obj c0 := X.g twoPoset_zero_lt_one
                    change 𝟙 d1 ≫ g01 = g01 ≫ G.map (𝟙 c0)
                    rw [G.map_id, Category.id_comp, Category.comp_id]
                | .zero, .zero, h => absurd h.2 (by intro h'; exact h' (Or.inl rfl))
                | .one, .zero, h => absurd h.1 (by rintro (h' | h') <;> cases h')
                | .one, .one, h => absurd h.2 (by intro h'; exact h' (Or.inr rfl)) }
          hom_inv_id := by apply PosetBiLaxLimHom.ext; intro p; cases p <;> exact Category.id_comp _
          inv_hom_id := by apply PosetBiLaxLimHom.ext; intro p; cases p <;> exact Category.id_comp _ })
      (fun u => by
        apply PosetBiLaxLimHom.ext; intro p
        cases p
        · change u.comp .zero ≫ 𝟙 _ = 𝟙 _ ≫ u.comp .zero; simp
        · change u.comp .one ≫ 𝟙 _ = 𝟙 _ ≫ u.comp .one; simp)
  counitIso := Iso.refl _
  functor_unitIso_comp _ := by apply FactHom.ext <;> exact Category.id_comp _

end Part5TwoPoset

end OMA.S_mo_491705_Proof

theorem OMA.solution : type_of% @OMA.S_mo_491705.main :=
  ⟨fun φ => ⟨⟨OMA.S_mo_491705_Proof.factEquivCommaPullback φ⟩,
             ⟨OMA.S_mo_491705_Proof.factEquivArrowPullback φ⟩⟩,
   fun φ => ⟨OMA.S_mo_491705_Proof.functorFactEquivBiLaxCone φ⟩,
   OMA.S_mo_491705_Proof.bareCommaFiberProd_counterexample,
   fun φ => ⟨fun h => ⟨OMA.S_mo_491705_Proof.factEquivCommaRight_of_initial φ h⟩,
             fun h => ⟨OMA.S_mo_491705_Proof.factEquivCommaLeft_of_terminal φ h⟩⟩,
   fun S => ⟨⟨OMA.S_mo_491705_Proof.posetBiLaxLimEquivCommaPullback S⟩,
             fun h => ⟨OMA.S_mo_491705_Proof.posetBiLaxLimEquivRight_of_initial S h⟩,
             fun h => ⟨OMA.S_mo_491705_Proof.posetBiLaxLimEquivLeft_of_terminal S h⟩⟩,
   fun φ => ⟨OMA.S_mo_491705_Proof.twoPosetBiLaxLimEquivFact φ⟩⟩
