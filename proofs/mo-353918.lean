import OMAStatements.S_mo_353918

open CategoryTheory
open OMA.S_mo_353918

namespace OMA.P_mo_353918

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-- Helper: constructing an isomorphism in `TwoFiberProd F G` from isomorphisms on both
components satisfying the compatibility square. -/
private def twoFiberProdIsoMk {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
    {F : A ⥤ C} {G : B ⥤ C} {P Q : TwoFiberProd F G}
    (e1 : P.fst ≅ Q.fst) (e2 : P.snd ≅ Q.snd)
    (hcomm : F.map e1.hom ≫ Q.iso.hom = P.iso.hom ≫ G.map e2.hom) :
    P ≅ Q where
  hom := { fst := e1.hom, snd := e2.hom, comm := hcomm }
  inv :=
    { fst := e1.inv
      snd := e2.inv
      comm := by
        have h1 : F.map e1.inv ≫ P.iso.hom ≫ G.map e2.hom =
            F.map e1.inv ≫ F.map e1.hom ≫ Q.iso.hom := by
          rw [hcomm]
        rw [← Category.assoc (F.map e1.inv) (F.map e1.hom), ← F.map_comp, e1.inv_hom_id, F.map_id, Category.id_comp] at h1
        have h2 := congr_arg (· ≫ G.map e2.inv) h1
        rw [Category.assoc, Category.assoc, ← G.map_comp, e2.hom_inv_id, G.map_id,
          Category.comp_id] at h2
        exact h2 }
  hom_inv_id := (TwoFiberProd.Hom.mk.injEq _ _ _ _ _ _).mpr ⟨e1.hom_inv_id, e2.hom_inv_id⟩
  inv_hom_id := (TwoFiberProd.Hom.mk.injEq _ _ _ _ _ _).mpr ⟨e1.inv_hom_id, e2.inv_hom_id⟩

/-! ### Part 1: Pointwise universality of coproducts for groupoids -/

private def pointwiseComparisonInv {I : Type} {X : I → Type} [∀ i, Groupoid.{0} (X i)]
    {Y Z : Type} [Groupoid.{0} Y] [Groupoid.{0} Z]
    (f : ∀ i, X i ⥤ Z) (g : Y ⥤ Z) :
    TwoFiberProd (Sigma.desc f) g ⥤ (Σ i, TwoFiberProd (f i) g) where
  obj P := ⟨P.fst.1, { fst := P.fst.2, snd := P.snd, iso := P.iso }⟩
  map {P Q} α :=
    match P, Q, α with
    | ⟨⟨_, _⟩, _, _⟩, ⟨⟨_, _⟩, _, _⟩, ⟨Sigma.SigmaHom.mk a, b, h⟩ =>
      Sigma.SigmaHom.mk { fst := a, snd := b, comm := h }
  map_id P := by
    cases P with
    | mk fst snd iso =>
      cases fst
      rfl
  map_comp {P Q R} α β := by
    cases P with
    | mk p1 p2 pi =>
      cases Q with
      | mk q1 q2 qi =>
        cases R with
        | mk r1 r2 ri =>
          cases p1; cases q1; cases r1
          cases α with
          | mk af as ac =>
            cases β with
            | mk bf bs bc =>
              cases af; cases bf
              rfl

private def pointwiseEquivalence {I : Type} {X : I → Type} [∀ i, Groupoid.{0} (X i)]
    {Y Z : Type} [Groupoid.{0} Y] [Groupoid.{0} Z]
    (f : ∀ i, X i ⥤ Z) (g : Y ⥤ Z) :
    (Σ i, TwoFiberProd (f i) g) ≌ TwoFiberProd (Sigma.desc f) g where
  functor := pointwiseComparison f g
  inverse := pointwiseComparisonInv f g
  unitIso := NatIso.ofComponents (fun P => Iso.refl P) (fun {P Q} α => by
    cases P; cases Q; cases α
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun P => Iso.refl P) (fun {P Q} α => by
    cases P with
    | mk p1 p2 pi =>
      cases Q with
      | mk q1 q2 qi =>
        cases p1; cases q1
        cases α with
        | mk af as ac =>
          cases af
          exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp P := by
    cases P
    exact Category.comp_id _

private theorem pointwiseComparison_isEquivalence {I : Type} {X : I → Type}
    [∀ i, Groupoid.{0} (X i)] {Y Z : Type} [Groupoid.{0} Y] [Groupoid.{0} Z]
    (f : ∀ i, X i ⥤ Z) (g : Y ⥤ Z) :
    Functor.IsEquivalence (pointwiseComparison f g) :=
  (pointwiseEquivalence f g).isEquivalence_functor

/-! ### Part 2: Laumon–Moret-Bailly (3.3) stack universality -/

private theorem stackComparison_faithful {C : Type u} [Category.{v} C] {I : Type}
    {X : I → GroupoidStack C} {Y Z : GroupoidStack C}
    (f : ∀ i, StackMorphism (X i) Z) (g : StackMorphism Y Z) (T : C) :
    Functor.Faithful (stackComparison f g T) where
  map_injective {P Q} α β h := by
    cases α with
    | @mk D p q a =>
      cases β with
      | mk b =>
        let a1 : (fun i => (p i).fst) ⟶ (fun i => (q i).fst) := fun i => (a i).fst
        let b1 : (fun i => (p i).fst) ⟶ (fun i => (q i).fst) := fun i => (b i).fst
        have hfst :
            (@Sigma.SigmaHom.mk _ (fun D' : DisjointDecomp C I T =>
                ∀ i : I, (X i).fiber (D'.part i)) _ D
              (fun i => (p i).fst) (fun i => (q i).fst) a1) =
            (@Sigma.SigmaHom.mk _ (fun D' : DisjointDecomp C I T =>
                ∀ i : I, (X i).fiber (D'.part i)) _ D
              (fun i => (p i).fst) (fun i => (q i).fst) b1) :=
          congr_arg TwoFiberProd.Hom.fst h
        have hsnd : (Y.restrictFunctor D).inv.map (fun i => (a i).snd) =
            (Y.restrictFunctor D).inv.map (fun i => (b i).snd) :=
          congr_arg TwoFiberProd.Hom.snd h
        have ha1 : a1 = b1 := (Sigma.incl D).map_injective hfst
        have ha2 : (fun i => (a i).snd) = (fun i => (b i).snd) :=
          (Y.restrictFunctor D).inv.map_injective hsnd
        congr 1
        funext i
        exact (TwoFiberProd.Hom.mk.injEq _ _ _ _ _ _).mpr
          ⟨congr_fun ha1 i, congr_fun ha2 i⟩

private theorem stackComparison_full {C : Type u} [Category.{v} C] {I : Type}
    {X : I → GroupoidStack C} {Y Z : GroupoidStack C}
    (f : ∀ i, StackMorphism (X i) Z) (g : StackMorphism Y Z) (T : C) :
    Functor.Full (stackComparison f g T) where
  map_surjective {P Q} γ := by
    cases P with
    | mk D p =>
      cases Q with
      | mk D' q =>
        cases γ with
        | mk γf γs γc =>
          cases γf with
          | mk u =>
            let yp := (Y.restrictFunctor D).inv.obj (fun j => (p j).snd)
            let yq := (Y.restrictFunctor D).inv.obj (fun j => (q j).snd)
            let γs' : yp ⟶ yq := γs
            obtain ⟨v, hv⟩ := (Y.restrictFunctor D).inv.map_surjective γs'
            let mf : (fun i => ((f i).app (D.part i)).obj (p i).fst) ⟶
                (fun i => ((f i).app (D.part i)).obj (q i).fst) :=
              fun i => ((f i).app (D.part i)).map (u i)
            let mp : (fun i => ((f i).app (D.part i)).obj (p i).fst) ⟶
                (Z.restrictFunctor D).obj ((g.app T).obj yp) :=
              fun i => (p i).iso.hom ≫
                (g.app (D.part i)).map (stackCounitInv Y D (fun j => (p j).snd) i) ≫
                (g.comm (D.incl i)).hom.app yp
            let mq : (fun i => ((f i).app (D.part i)).obj (q i).fst) ⟶
                (Z.restrictFunctor D).obj ((g.app T).obj yq) :=
              fun i => (q i).iso.hom ≫
                (g.app (D.part i)).map (stackCounitInv Y D (fun j => (q j).snd) i) ≫
                (g.comm (D.incl i)).hom.app yq
            have hγc : (Z.restrictFunctor D).inv.map mf ≫
                ((Z.restrictFunctor D).inv.map mq ≫
                  (stackUnitInvIso Z D ((g.app T).obj yq)).hom) =
                ((Z.restrictFunctor D).inv.map mp ≫
                  (stackUnitInvIso Z D ((g.app T).obj yp)).hom) ≫
                (g.app T).map γs' := γc
            have hunit : (Z.restrictFunctor D).inv.map
                ((Z.restrictFunctor D).map ((g.app T).map γs')) ≫
                (stackUnitInvIso Z D ((g.app T).obj yq)).hom =
                (stackUnitInvIso Z D ((g.app T).obj yp)).hom ≫ (g.app T).map γs' :=
              (Z.restrictFunctor D).asEquivalence.unitIso.inv.naturality ((g.app T).map γs')
            have hinvEq : (Z.restrictFunctor D).inv.map (mf ≫ mq) =
                (Z.restrictFunctor D).inv.map
                  (mp ≫ (Z.restrictFunctor D).map ((g.app T).map γs')) := by
              rw [← cancel_mono (stackUnitInvIso Z D ((g.app T).obj yq)).hom]
              rw [(Z.restrictFunctor D).inv.map_comp, (Z.restrictFunctor D).inv.map_comp,
                Category.assoc, Category.assoc, hunit]
              simpa only [Category.assoc] using hγc
            have hmid : mf ≫ mq = mp ≫ (Z.restrictFunctor D).map ((g.app T).map γs') :=
              (Z.restrictFunctor D).inv.map_injective hinvEq
            have hcomm : ∀ i : I, ((f i).app (D.part i)).map (u i) ≫ (q i).iso.hom =
                (p i).iso.hom ≫ (g.app (D.part i)).map (v i) := by
              intro i
              have hi : ((f i).app (D.part i)).map (u i) ≫
                  ((q i).iso.hom ≫
                    (g.app (D.part i)).map (stackCounitInv Y D (fun j => (q j).snd) i) ≫
                    (g.comm (D.incl i)).hom.app yq) =
                  ((p i).iso.hom ≫
                    (g.app (D.part i)).map (stackCounitInv Y D (fun j => (p j).snd) i) ≫
                    (g.comm (D.incl i)).hom.app yp) ≫
                  (Z.pull (D.incl i)).map ((g.app T).map γs') := congr_fun hmid i
              have hg : (g.app (D.part i)).map ((Y.pull (D.incl i)).map γs') ≫
                  (g.comm (D.incl i)).hom.app yq =
                  (g.comm (D.incl i)).hom.app yp ≫
                  (Z.pull (D.incl i)).map ((g.app T).map γs') :=
                (g.comm (D.incl i)).hom.naturality γs'
              have hcY : v i ≫ stackCounitInv Y D (fun j => (q j).snd) i =
                  stackCounitInv Y D (fun j => (p j).snd) i ≫ (Y.pull (D.incl i)).map γs' := by
                have h : v i ≫ stackCounitInv Y D (fun j => (q j).snd) i =
                    stackCounitInv Y D (fun j => (p j).snd) i ≫
                      (Y.pull (D.incl i)).map ((Y.restrictFunctor D).inv.map v) :=
                  congr_fun ((Y.restrictFunctor D).asEquivalence.counitIso.inv.naturality v) i
                rw [hv] at h
                exact h
              have hi0 : (((f i).app (D.part i)).map (u i) ≫ (q i).iso.hom ≫
                  (g.app (D.part i)).map (stackCounitInv Y D (fun j => (q j).snd) i)) ≫
                  (g.comm (D.incl i)).hom.app yq =
                ((p i).iso.hom ≫
                  (g.app (D.part i)).map (stackCounitInv Y D (fun j => (p j).snd) i) ≫
                  (g.app (D.part i)).map ((Y.pull (D.incl i)).map γs')) ≫
                  (g.comm (D.incl i)).hom.app yq := by
                rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hg]
                simpa only [Category.assoc] using hi
              have hi1 := (cancel_mono ((g.comm (D.incl i)).hom.app yq)).mp hi0
              have hi2 : (((f i).app (D.part i)).map (u i) ≫ (q i).iso.hom) ≫
                  (g.app (D.part i)).map (stackCounitInv Y D (fun j => (q j).snd) i) =
                ((p i).iso.hom ≫ (g.app (D.part i)).map (v i)) ≫
                  (g.app (D.part i)).map (stackCounitInv Y D (fun j => (q j).snd) i) := by
                rw [Category.assoc, Category.assoc, ← (g.app (D.part i)).map_comp, hcY,
                  (g.app (D.part i)).map_comp]
                exact hi1
              have hi3 := congr_arg
                (· ≫ (g.app (D.part i)).map (stackCounitHom Y D (fun j => (q j).snd) i)) hi2
              dsimp only at hi3
              have hc : stackCounitInv Y D (fun j => (q j).snd) i ≫
                  stackCounitHom Y D (fun j => (q j).snd) i = 𝟙 (q i).snd :=
                congr_fun ((Y.restrictFunctor D).asEquivalence.counitIso.inv_hom_id_app _) i
              rw [Category.assoc, ← (g.app (D.part i)).map_comp, hc,
                (g.app (D.part i)).map_id, Category.comp_id,
                Category.assoc, ← (g.app (D.part i)).map_comp, hc,
                (g.app (D.part i)).map_id, Category.comp_id] at hi3
              exact hi3
            refine ⟨Sigma.SigmaHom.mk (fun i => { fst := u i, snd := v i, comm := hcomm i }), ?_⟩
            exact (TwoFiberProd.Hom.mk.injEq _ _ _ _ _ _).mpr ⟨rfl, hv⟩

private theorem stackComparison_essSurj {C : Type u} [Category.{v} C] {I : Type}
    {X : I → GroupoidStack C} {Y Z : GroupoidStack C}
    (f : ∀ i, StackMorphism (X i) Z) (g : StackMorphism Y Z) (T : C) :
    Functor.EssSurj (stackComparison f g T) where
  mem_essImage R := by
    cases R with
    | mk fst y φ =>
      cases fst with
      | mk D x =>
        let yFam : ∀ i : I, Y.fiber (D.part i) := fun i => (Y.pull (D.incl i)).obj y
        let fFam : ∀ i : I, Z.fiber (D.part i) := fun i => ((f i).app (D.part i)).obj (x i)
        let φIso : (Z.restrictFunctor D).inv.obj fFam ≅ (g.app T).obj y := φ
        let ψ : ∀ i : I, ((f i).app (D.part i)).obj (x i) ≅ (g.app (D.part i)).obj (yFam i) :=
          fun i =>
            let gInv : (Z.pull (D.incl i)).obj ((g.app T).obj y) ⟶
                (g.app (D.part i)).obj (yFam i) := (g.comm (D.incl i)).inv.app y
            let gHom : (g.app (D.part i)).obj (yFam i) ⟶
                (Z.pull (D.incl i)).obj ((g.app T).obj y) := (g.comm (D.incl i)).hom.app y
            { hom := stackCounitInv Z D fFam i ≫ (Z.pull (D.incl i)).map φIso.hom ≫ gInv
              inv := gHom ≫ (Z.pull (D.incl i)).map φIso.inv ≫ stackCounitHom Z D fFam i
              hom_inv_id := by
                have hcomm : gInv ≫ gHom = 𝟙 ((Z.pull (D.incl i)).obj ((g.app T).obj y)) :=
                  congr_fun (congr_arg NatTrans.app (g.comm (D.incl i)).inv_hom_id) y
                have hφ : (Z.pull (D.incl i)).map φIso.hom ≫ (Z.pull (D.incl i)).map φIso.inv =
                    𝟙 ((Z.pull (D.incl i)).obj ((Z.restrictFunctor D).inv.obj fFam)) := by
                  rw [← (Z.pull (D.incl i)).map_comp, φIso.hom_inv_id, (Z.pull (D.incl i)).map_id]
                have hcZ : stackCounitInv Z D fFam i ≫ stackCounitHom Z D fFam i = 𝟙 (fFam i) :=
                  congr_fun ((Z.restrictFunctor D).asEquivalence.counitIso.inv_hom_id_app fFam) i
                calc (stackCounitInv Z D fFam i ≫ (Z.pull (D.incl i)).map φIso.hom ≫ gInv) ≫
                      (gHom ≫ (Z.pull (D.incl i)).map φIso.inv ≫ stackCounitHom Z D fFam i)
                    = stackCounitInv Z D fFam i ≫ (Z.pull (D.incl i)).map φIso.hom ≫
                      (gInv ≫ gHom) ≫
                      (Z.pull (D.incl i)).map φIso.inv ≫ stackCounitHom Z D fFam i := by
                      simp only [Category.assoc]
                  _ = stackCounitInv Z D fFam i ≫
                      ((Z.pull (D.incl i)).map φIso.hom ≫ (Z.pull (D.incl i)).map φIso.inv) ≫
                      stackCounitHom Z D fFam i := by
                      rw [hcomm, Category.id_comp, Category.assoc]
                  _ = 𝟙 (fFam i) := by
                      rw [hφ, Category.id_comp, hcZ]
              inv_hom_id := by
                have hcomm : gHom ≫ gInv = 𝟙 ((g.app (D.part i)).obj (yFam i)) :=
                  congr_fun (congr_arg NatTrans.app (g.comm (D.incl i)).hom_inv_id) y
                have hφ : (Z.pull (D.incl i)).map φIso.inv ≫ (Z.pull (D.incl i)).map φIso.hom =
                    𝟙 ((Z.pull (D.incl i)).obj ((g.app T).obj y)) := by
                  rw [← (Z.pull (D.incl i)).map_comp, φIso.inv_hom_id, (Z.pull (D.incl i)).map_id]
                have hcZ : stackCounitHom Z D fFam i ≫ stackCounitInv Z D fFam i =
                    𝟙 ((Z.pull (D.incl i)).obj ((Z.restrictFunctor D).inv.obj fFam)) :=
                  congr_fun ((Z.restrictFunctor D).asEquivalence.counitIso.hom_inv_id_app fFam) i
                calc (gHom ≫ (Z.pull (D.incl i)).map φIso.inv ≫ stackCounitHom Z D fFam i) ≫
                      (stackCounitInv Z D fFam i ≫ (Z.pull (D.incl i)).map φIso.hom ≫ gInv)
                    = gHom ≫ (Z.pull (D.incl i)).map φIso.inv ≫
                      (stackCounitHom Z D fFam i ≫ stackCounitInv Z D fFam i) ≫
                      (Z.pull (D.incl i)).map φIso.hom ≫ gInv := by
                      simp only [Category.assoc]
                  _ = gHom ≫
                      ((Z.pull (D.incl i)).map φIso.inv ≫ (Z.pull (D.incl i)).map φIso.hom) ≫
                      gInv := by
                      rw [hcZ, Category.id_comp, Category.assoc]
                  _ = 𝟙 ((g.app (D.part i)).obj (yFam i)) := by
                      rw [hφ, Category.id_comp, hcomm] }
        let p : ∀ i : I, TwoFiberProd ((f i).app (D.part i)) (g.app (D.part i)) :=
          fun i => { fst := x i, snd := yFam i, iso := ψ i }
        refine ⟨⟨D, p⟩,
          ⟨twoFiberProdIsoMk (Iso.refl (⟨D, x⟩ : LMBDisjointUnionFiber X T))
            (stackUnitInvIso Y D y) ?_⟩⟩
        let y' := (Y.restrictFunctor D).inv.obj yFam
        let uY : y' ⟶ y := (stackUnitInvIso Y D y).hom
        let mp : fFam ⟶ (Z.restrictFunctor D).obj ((g.app T).obj y') :=
          fun i => (ψ i).hom ≫
            (g.app (D.part i)).map (stackCounitInv Y D yFam i) ≫
            (g.comm (D.incl i)).hom.app y'
        have htriY : ∀ i : I,
            stackCounitInv Y D yFam i ≫ (Y.pull (D.incl i)).map uY = 𝟙 (yFam i) := by
          intro i
          let uYinv : y ⟶ y' := (stackUnitInvIso Y D y).inv
          have h1 : (Y.pull (D.incl i)).map uYinv ≫ stackCounitHom Y D yFam i = 𝟙 (yFam i) :=
            congr_fun ((Y.restrictFunctor D).asEquivalence.functor_unitIso_comp y) i
          have hu : uY ≫ uYinv = 𝟙 y' := (stackUnitInvIso Y D y).hom_inv_id
          have h3 : stackCounitHom Y D yFam i = (Y.pull (D.incl i)).map uY := by
            calc stackCounitHom Y D yFam i
                = 𝟙 _ ≫ stackCounitHom Y D yFam i := (Category.id_comp _).symm
              _ = ((Y.pull (D.incl i)).map uY ≫ (Y.pull (D.incl i)).map uYinv) ≫
                  stackCounitHom Y D yFam i := by
                  rw [← (Y.pull (D.incl i)).map_comp, hu, (Y.pull (D.incl i)).map_id]
              _ = (Y.pull (D.incl i)).map uY ≫ 𝟙 (yFam i) := by rw [Category.assoc, h1]
              _ = (Y.pull (D.incl i)).map uY := Category.comp_id _
          rw [← h3]
          exact congr_fun
            ((Y.restrictFunctor D).asEquivalence.counitIso.inv_hom_id_app yFam) i
        let φh : (Z.restrictFunctor D).inv.obj fFam ⟶ (g.app T).obj y := φ.hom
        let cZinv : fFam ⟶ (Z.restrictFunctor D).obj ((Z.restrictFunctor D).inv.obj fFam) :=
          fun i => stackCounitInv Z D fFam i
        have hmp : mp ≫ (Z.restrictFunctor D).map ((g.app T).map uY) =
            cZinv ≫ (Z.restrictFunctor D).map φh := by
          funext i
          let gInv : (Z.pull (D.incl i)).obj ((g.app T).obj y) ⟶
              (g.app (D.part i)).obj (yFam i) := (g.comm (D.incl i)).inv.app y
          let gHom : (g.app (D.part i)).obj (yFam i) ⟶
              (Z.pull (D.incl i)).obj ((g.app T).obj y) := (g.comm (D.incl i)).hom.app y
          change ((stackCounitInv Z D fFam i ≫ (Z.pull (D.incl i)).map φh ≫ gInv) ≫
            (g.app (D.part i)).map (stackCounitInv Y D yFam i) ≫
            (g.comm (D.incl i)).hom.app y') ≫
            (Z.pull (D.incl i)).map ((g.app T).map uY) =
            stackCounitInv Z D fFam i ≫ (Z.pull (D.incl i)).map φh
          have hg : (g.app (D.part i)).map ((Y.pull (D.incl i)).map uY) ≫ gHom =
              (g.comm (D.incl i)).hom.app y' ≫
              (Z.pull (D.incl i)).map ((g.app T).map uY) :=
            (g.comm (D.incl i)).hom.naturality uY
          have hcomm : gInv ≫ gHom = 𝟙 ((Z.pull (D.incl i)).obj ((g.app T).obj y)) :=
            congr_fun (congr_arg NatTrans.app (g.comm (D.incl i)).inv_hom_id) y
          have hstep : (g.app (D.part i)).map (stackCounitInv Y D yFam i) ≫
              (g.app (D.part i)).map ((Y.pull (D.incl i)).map uY) =
              𝟙 ((g.app (D.part i)).obj (yFam i)) := by
            rw [← (g.app (D.part i)).map_comp, htriY i, (g.app (D.part i)).map_id]
          rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, ← hg]
          calc stackCounitInv Z D fFam i ≫
                (Z.pull (D.incl i)).map φh ≫
                gInv ≫
                (g.app (D.part i)).map (stackCounitInv Y D yFam i) ≫
                (g.app (D.part i)).map ((Y.pull (D.incl i)).map uY) ≫
                gHom
              = stackCounitInv Z D fFam i ≫
                (Z.pull (D.incl i)).map φh ≫
                gInv ≫
                ((g.app (D.part i)).map (stackCounitInv Y D yFam i) ≫
                  (g.app (D.part i)).map ((Y.pull (D.incl i)).map uY)) ≫
                gHom := by
                simp only [Category.assoc]
            _ = stackCounitInv Z D fFam i ≫
                (Z.pull (D.incl i)).map φh ≫
                (gInv ≫ gHom) := by
                rw [hstep, Category.id_comp]
            _ = stackCounitInv Z D fFam i ≫ (Z.pull (D.incl i)).map φh := by
                rw [hcomm, Category.comp_id]
        have hunitZ : (Z.restrictFunctor D).inv.map ((Z.restrictFunctor D).map ((g.app T).map uY)) ≫
            (stackUnitInvIso Z D ((g.app T).obj y)).hom =
            (stackUnitInvIso Z D ((g.app T).obj y')).hom ≫ (g.app T).map uY :=
          (Z.restrictFunctor D).asEquivalence.unitIso.inv.naturality ((g.app T).map uY)
        have hunitZφ : (Z.restrictFunctor D).inv.map ((Z.restrictFunctor D).map φh) ≫
            (stackUnitInvIso Z D ((g.app T).obj y)).hom =
            (stackUnitInvIso Z D ((Z.restrictFunctor D).inv.obj fFam)).hom ≫ φh :=
          (Z.restrictFunctor D).asEquivalence.unitIso.inv.naturality φh
        have htriZ : (Z.restrictFunctor D).inv.map cZinv ≫
            (stackUnitInvIso Z D ((Z.restrictFunctor D).inv.obj fFam)).hom =
            𝟙 ((Z.restrictFunctor D).inv.obj fFam) := by
          let uZ := stackUnitInvIso Z D ((Z.restrictFunctor D).inv.obj fFam)
          let cZhom : (Z.restrictFunctor D).obj ((Z.restrictFunctor D).inv.obj fFam) ⟶ fFam :=
            fun i => stackCounitHom Z D fFam i
          have h1 : uZ.inv ≫ (Z.restrictFunctor D).inv.map cZhom =
              𝟙 ((Z.restrictFunctor D).inv.obj fFam) :=
            (Z.restrictFunctor D).asEquivalence.unit_inverse_comp fFam
          have h3 : (Z.restrictFunctor D).inv.map cZhom = uZ.hom := by
            calc (Z.restrictFunctor D).inv.map cZhom
                = 𝟙 _ ≫ (Z.restrictFunctor D).inv.map cZhom := (Category.id_comp _).symm
              _ = (uZ.hom ≫ uZ.inv) ≫ (Z.restrictFunctor D).inv.map cZhom := by
                  rw [uZ.hom_inv_id]
              _ = uZ.hom ≫ 𝟙 _ := by rw [Category.assoc, h1]
              _ = uZ.hom := Category.comp_id _
          have hcZ : cZinv ≫ cZhom = 𝟙 fFam :=
            (Z.restrictFunctor D).asEquivalence.counitIso.inv_hom_id_app fFam
          rw [← h3, ← (Z.restrictFunctor D).inv.map_comp, hcZ, (Z.restrictFunctor D).inv.map_id]
        change (lmbDesc f T).map (𝟙 ⟨D, x⟩) ≫ φh =
          ((Z.restrictFunctor D).inv.map mp ≫ (stackUnitInvIso Z D ((g.app T).obj y')).hom) ≫
            (g.app T).map uY
        rw [(lmbDesc f T).map_id, Category.id_comp, Category.assoc, ← hunitZ,
          ← Category.assoc, ← (Z.restrictFunctor D).inv.map_comp, hmp,
          (Z.restrictFunctor D).inv.map_comp, Category.assoc, hunitZφ,
          ← Category.assoc, htriZ, Category.id_comp]

private theorem stackComparison_isEquivalence {C : Type u} [Category.{v} C] {I : Type}
    {X : I → GroupoidStack C} {Y Z : GroupoidStack C}
    (f : ∀ i, StackMorphism (X i) Z) (g : StackMorphism Y Z) (T : C) :
    Functor.IsEquivalence (stackComparison f g T) :=
  ⟨stackComparison_faithful f g T, stackComparison_full f g T, stackComparison_essSurj f g T⟩

/-! ### Part 3: Concrete non-trivial classifying stacks `B(ZMod 2)`, `B(ZMod 3)`, `B(ZMod 6)` -/

private def classifyingPull (G : Type) [AddGroup G] {T' T : Type} (u : T' ⟶ T) :
    ClassifyingFiber G T ⥤ ClassifyingFiber G T' where
  obj _ := ⟨PUnit.unit⟩
  map h := fun t' => h (u t')
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem classifyingDescent (G : Type) [AddGroup G] {I : Type} {T : Type}
    (D : DisjointDecomp Type I T) :
    Functor.IsEquivalence
      (restrictFunctorOf (ClassifyingFiber G) (classifyingFiberGroupoid G)
        (classifyingPull G) D) := by
  let F := restrictFunctorOf (ClassifyingFiber G) (classifyingFiberGroupoid G)
    (classifyingPull G) D
  refine ⟨?_, ?_, ?_⟩
  · exact
      { map_injective := fun {x y} h1 h2 heq => by
          have hhom : TypeCat.ofHom (h1 : T → G) = TypeCat.ofHom (h2 : T → G) :=
            Limits.Cofan.IsColimit.hom_ext D.isColimit _ _ (fun i => by
              ext t
              exact congr_fun (congr_fun heq i) t)
          funext t
          exact congr_fun (congr_arg (fun f : T ⟶ G => (f : T → G)) hhom) t }
  · exact
      { map_surjective := fun {x y} hFam =>
          ⟨(Limits.Cofan.IsColimit.desc D.isColimit (fun i => TypeCat.ofHom (hFam i)) : T → G), by
            funext i t
            have hfac := Limits.Cofan.IsColimit.fac D.isColimit
              (fun j => TypeCat.ofHom (hFam j)) i
            exact congr_fun (congr_arg (fun f : D.part i ⟶ G => (f : D.part i → G)) hfac) t⟩ }
  · exact
      { mem_essImage := fun x =>
          ⟨⟨PUnit.unit⟩, ⟨eqToIso (by funext i; cases x i; rfl)⟩⟩ }

private def classifyingStack (G : Type) [AddGroup G] : GroupoidStack Type where
  fiber := ClassifyingFiber G
  instGroupoid := classifyingFiberGroupoid G
  pull := classifyingPull G
  pullId T := NatIso.ofComponents (fun x => eqToIso (by cases x; rfl)) (fun {x y} h => by
    cases x; cases y
    change (fun t => h t + 0) = (fun t => 0 + h t)
    funext t
    simp)
  pullComp u v := NatIso.ofComponents (fun x => eqToIso (by cases x; rfl)) (fun {x y} h => by
    cases x; cases y
    change (fun t => h (v (u t)) + 0) = (fun t => 0 + h (v (u t)))
    funext t
    simp)
  descent D := classifyingDescent G D

private def classifyingMorphism {G H : Type} [AddGroup G] [AddGroup H] (φ : G →+ H) :
    StackMorphism (classifyingStack G) (classifyingStack H) where
  app T :=
    { obj := fun _ => ⟨PUnit.unit⟩
      map := fun h t => φ (h t)
      map_id := fun _ => by funext t; exact φ.map_zero
      map_comp := fun h1 h2 => by funext t; exact φ.map_add (h1 t) (h2 t) }
  comm u := NatIso.ofComponents (fun x => eqToIso (by cases x; rfl)) (fun {x y} h => by
    cases x; cases y
    change (fun t => φ (h (u t)) + 0) = (fun t => 0 + φ (h (u t)))
    funext t
    simp)

private def zmod2ToZMod6 : ZMod 2 →+ ZMod 6 where
  toFun x := (3 * x.val : ℕ)
  map_zero' := by decide
  map_add' x y := by fin_cases x <;> fin_cases y <;> decide

private def zmod3ToZMod6 : ZMod 3 →+ ZMod 6 where
  toFun x := (2 * x.val : ℕ)
  map_zero' := by decide
  map_add' x y := by fin_cases x <;> fin_cases y <;> decide

end OMA.P_mo_353918

theorem OMA.solution : type_of% @OMA.S_mo_353918.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro I X _ Y Z _ _ f g
    exact OMA.P_mo_353918.pointwiseComparison_isEquivalence f g
  · intro C _ I X Y Z f g T
    exact OMA.P_mo_353918.stackComparison_isEquivalence f g T
  · refine ⟨OMA.P_mo_353918.classifyingStack (ZMod 2),
      OMA.P_mo_353918.classifyingStack (ZMod 3),
      OMA.P_mo_353918.classifyingStack (ZMod 6),
      OMA.P_mo_353918.classifyingMorphism OMA.P_mo_353918.zmod2ToZMod6,
      OMA.P_mo_353918.classifyingMorphism OMA.P_mo_353918.zmod3ToZMod6,
      OMA.P_mo_353918.classifyingMorphism OMA.P_mo_353918.zmod2ToZMod6,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
    intro T
    exact OMA.P_mo_353918.stackComparison_isEquivalence _ _ T
