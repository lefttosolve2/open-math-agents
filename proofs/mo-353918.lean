import OMAStatements.S_mo_353918

open OMA.S_mo_353918
open CategoryTheory

namespace OMA.P_mo_353918

theorem point {I : Type} {X : I → Type} [∀ i, Groupoid.{0} (X i)]
    {Y Z : Type} [Groupoid.{0} Y] [Groupoid.{0} Z]
    (f : ∀ i, X i ⥤ Z) (g : Y ⥤ Z) :
    (pointwiseComparison f g).IsEquivalence := by
  constructor
  · constructor
    intro p q a b h
    cases a with
    | mk a =>
      cases b with
      | mk b =>
        have hf := congrArg TwoFiberProd.Hom.fst h
        have hs := congrArg TwoFiberProd.Hom.snd h
        change Sigma.SigmaHom.mk a.fst = Sigma.SigmaHom.mk b.fst at hf
        change a.snd = b.snd at hs
        injection hf with he
        congr
        cases a
        cases b
        simp_all
  · constructor
    intro p q a
    rcases p with ⟨i,p⟩
    rcases q with ⟨j,q⟩
    rcases a with ⟨a,b,h⟩
    cases a with
    | mk a => exact ⟨Sigma.SigmaHom.mk ⟨a,b,h⟩, rfl⟩
  · apply Functor.essSurj_of_surj
    rintro ⟨⟨i,x⟩,y,e⟩
    exact ⟨⟨i,⟨x,y,e⟩⟩,rfl⟩

universe u v
section
variable {C : Type u} [Category.{v} C] {I : Type}
    {X : I → GroupoidStack C} {Y Z : GroupoidStack C}
    (f : ∀ i, StackMorphism (X i) Z) (g : StackMorphism Y Z) {T : C}
    (D : DisjointDecomp C I T)

noncomputable def bridge (ys : ∀ i, Y.fiber (D.part i)) :
    (fun i => (g.app (D.part i)).obj (ys i)) ≅
      (Z.restrictFunctor D).obj ((g.app T).obj ((Y.restrictFunctor D).inv.obj ys)) :=
  Pi.isoMk fun i =>
    (g.app (D.part i)).mapIso (Pi.isoApp ((Y.restrictFunctor D).asEquivalence.counitIso.symm.app ys) i) ≪≫
      (g.comm (D.incl i)).app _

theorem bridge_natural {ys yt : ∀ i, Y.fiber (D.part i)} (b : ys ⟶ yt) :
    (fun i => (g.app (D.part i)).map (b i)) ≫ (bridge g D yt).hom =
    (bridge g D ys).hom ≫ (Z.restrictFunctor D).map ((g.app T).map ((Y.restrictFunctor D).inv.map b)) := by
  funext i
  let y := Y.restrictFunctor D
  let yp := y.inv.obj ys
  let yq := y.inv.obj yt
  let m : yp ⟶ yq := y.inv.map b
  change (g.app (D.part i)).map (b i) ≫
      ((g.app (D.part i)).map (stackCounitInv Y D yt i) ≫ (g.comm (D.incl i)).hom.app yq) =
    ((g.app (D.part i)).map (stackCounitInv Y D ys i) ≫ (g.comm (D.incl i)).hom.app yp) ≫
      (Z.pull (D.incl i)).map ((g.app T).map m)
  have hc : b i ≫ stackCounitInv Y D yt i =
      stackCounitInv Y D ys i ≫ (Y.pull (D.incl i)).map m :=
    congr_fun (y.asEquivalence.counitIso.inv.naturality b) i
  have hg : (g.app (D.part i)).map ((Y.pull (D.incl i)).map m) ≫ (g.comm (D.incl i)).hom.app yq =
      (g.comm (D.incl i)).hom.app yp ≫ (Z.pull (D.incl i)).map ((g.app T).map m) :=
    (g.comm (D.incl i)).hom.naturality m
  rw [← Category.assoc, ← (g.app (D.part i)).map_comp, hc,
    (g.app (D.part i)).map_comp, Category.assoc, hg, Category.assoc]

def familyIso (p : ∀ i, TwoFiberProd ((f i).app (D.part i)) (g.app (D.part i))) :
    (fun i => ((f i).app (D.part i)).obj (p i).fst) ≅
    (fun i => (g.app (D.part i)).obj (p i).snd) :=
  Pi.isoMk fun i => (p i).iso

theorem comp_hom (p : ∀ i, TwoFiberProd ((f i).app (D.part i)) (g.app (D.part i))) :
    (stackComparisonIso f g D p).hom =
    (Z.restrictFunctor D).inv.map ((familyIso f g D p).hom ≫ (bridge g D (fun i => (p i).snd)).hom) ≫
      (stackUnitInvIso Z D ((g.app T).obj ((Y.restrictFunctor D).inv.obj (fun i => (p i).snd)))).hom := by
  rfl

theorem lift_comm
    (p q : ∀ i, TwoFiberProd ((f i).app (D.part i)) (g.app (D.part i)))
    (a : (fun i => (p i).fst) ⟶ (fun i => (q i).fst))
    (b : (fun i => (p i).snd) ⟶ (fun i => (q i).snd))
    (h : (Z.restrictFunctor D).inv.map (fun i => ((f i).app (D.part i)).map (a i)) ≫
      (stackComparisonIso f g D q).hom =
        (stackComparisonIso f g D p).hom ≫ (g.app T).map ((Y.restrictFunctor D).inv.map b)) :
    ∀ i, ((f i).app (D.part i)).map (a i) ≫ (q i).iso.hom =
      (p i).iso.hom ≫ (g.app (D.part i)).map (b i) := by
  let z := Z.restrictFunctor D
  let y := Y.restrictFunctor D
  let w := (g.app T).map (y.inv.map b)
  let m : (fun i => ((f i).app (D.part i)).obj (p i).fst) ⟶
      (fun i => ((f i).app (D.part i)).obj (q i).fst) :=
    fun i => ((f i).app (D.part i)).map (a i)
  let n : (fun i => (g.app (D.part i)).obj (p i).snd) ⟶
      (fun i => (g.app (D.part i)).obj (q i).snd) :=
    fun i => (g.app (D.part i)).map (b i)
  let ip := familyIso f g D p
  let iq := familyIso f g D q
  let bp := bridge g D (fun i => (p i).snd)
  let bq := bridge g D (fun i => (q i).snd)
  have hu : z.inv.map (z.map w) ≫
      (stackUnitInvIso Z D ((g.app T).obj (y.inv.obj (fun i => (q i).snd)))).hom =
      (stackUnitInvIso Z D ((g.app T).obj (y.inv.obj (fun i => (p i).snd)))).hom ≫ w :=
    z.asEquivalence.unitIso.inv.naturality w
  change z.inv.map m ≫ (stackComparisonIso f g D q).hom =
    (stackComparisonIso f g D p).hom ≫ w at h
  rw [comp_hom, comp_hom] at h
  change z.inv.map m ≫ (z.inv.map (iq.hom ≫ bq.hom) ≫ _) =
    (z.inv.map (ip.hom ≫ bp.hom) ≫ _) ≫ w at h
  have h' : z.inv.map (m ≫ iq.hom ≫ bq.hom) ≫
      (stackUnitInvIso Z D ((g.app T).obj (y.inv.obj (fun i => (q i).snd)))).hom =
    z.inv.map (ip.hom ≫ bp.hom ≫ z.map w) ≫
      (stackUnitInvIso Z D ((g.app T).obj (y.inv.obj (fun i => (q i).snd)))).hom := by
    simp only [Functor.map_comp, Category.assoc]
    change _ = z.inv.map ip.hom ≫ z.inv.map bp.hom ≫ (z.inv.map (z.map w) ≫ _)
    rw [hu]
    simpa only [Functor.map_comp, Category.assoc] using h
  have hh := z.inv.map_injective ((cancel_mono _).mp h')
  change m ≫ iq.hom ≫ bq.hom = ip.hom ≫ bp.hom ≫ z.map w at hh
  rw [← bridge_natural g D b] at hh
  have he : m ≫ iq.hom = ip.hom ≫ n :=
    (cancel_mono bq.hom).mp (by simpa only [Category.assoc] using hh)
  intro i
  exact congr_fun he i

end

theorem stack {C : Type u} [Category.{v} C] {I : Type}
    {X : I → GroupoidStack C} {Y Z : GroupoidStack C}
    (f : ∀ i, StackMorphism (X i) Z) (g : StackMorphism Y Z) (T : C) :
    (stackComparison f g T).IsEquivalence := by
  constructor
  · constructor
    intro p q a b h
    cases a with
    | @mk D p q a =>
      cases b with
      | mk b =>
        have hf := congrArg TwoFiberProd.Hom.fst h
        have hs := congrArg TwoFiberProd.Hom.snd h
        change Sigma.SigmaHom.mk (C := fun D : DisjointDecomp C I T => ∀ i, (X i).fiber (D.part i)) (fun i => (a i).fst) = Sigma.SigmaHom.mk (fun i => (b i).fst) at hf
        change (Y.restrictFunctor _).inv.map (fun i => (a i).snd) =
          (Y.restrictFunctor _).inv.map (fun i => (b i).snd) at hs
        have he : (fun i => (a i).fst) = (fun i => (b i).fst) :=
          (Sigma.incl (C := fun D : DisjointDecomp C I T => ∀ i, (X i).fiber (D.part i)) D).map_injective hf
        have hb := Functor.map_injective _ hs
        congr
        funext i
        have h1 := congr_fun he i
        have h2 := congr_fun hb i
        revert h1 h2
        cases a i
        cases b i
        intro h1 h2
        exact (TwoFiberProd.Hom.mk.injEq _ _ _ _ _ _).mpr ⟨h1,h2⟩
  · constructor
    intro p q h
    rcases p with ⟨D,p⟩
    rcases q with ⟨E,q⟩
    rcases h with ⟨a,b,h⟩
    cases a with
    | mk a =>
      let y := Y.restrictFunctor D
      let b' : (fun i => (p i).snd) ⟶ (fun i => (q i).snd) := y.inv.preimage b
      have hb : y.inv.map b' = b := y.inv.map_preimage b
      change (Z.restrictFunctor D).inv.map (fun i => ((f i).app (D.part i)).map (a i)) ≫
        (stackComparisonIso f g D q).hom =
          (stackComparisonIso f g D p).hom ≫ (g.app T).map b at h
      rw [← hb] at h
      let c : ∀ i, p i ⟶ q i := fun i => ⟨a i, b' i, lift_comm f g D p q a b' h i⟩
      refine ⟨Sigma.SigmaHom.mk c, ?_⟩
      exact (TwoFiberProd.Hom.mk.injEq _ _ _ _ _ _).mpr ⟨rfl,hb⟩
  · constructor
    rintro ⟨⟨D,x⟩,y,e⟩
    let R := Y.restrictFunctor D
    let S := Z.restrictFunctor D
    let ys := R.obj y
    let b : R.inv.obj ys ≅ y := R.asEquivalence.unitIso.symm.app y
    let u : S.inv.obj (S.obj ((g.app T).obj (R.inv.obj ys))) ≅ (g.app T).obj (R.inv.obj ys) :=
      stackUnitInvIso Z D ((g.app T).obj (R.inv.obj ys))
    let e' : S.inv.obj (fun i => ((f i).app (D.part i)).obj (x i)) ≅ (g.app T).obj y := e
    let k : (fun i => ((f i).app (D.part i)).obj (x i)) ≅
        (fun i => (g.app (D.part i)).obj (ys i)) :=
      S.inv.preimageIso (e' ≪≫ (g.app T).mapIso b.symm ≪≫ u.symm) ≪≫ (bridge g D ys).symm
    let p : ∀ i, TwoFiberProd ((f i).app (D.part i)) (g.app (D.part i)) :=
      fun i => ⟨x i, ys i, Pi.isoApp k i⟩
    have hk : (familyIso f g D p).hom ≫ (bridge g D ys).hom =
        (S.inv.preimageIso (e' ≪≫ (g.app T).mapIso b.symm ≪≫ u.symm)).hom := by
      change k.hom ≫ (bridge g D ys).hom = _
      simp [k]
    have hcmp : (stackComparisonIso f g D p).hom = e.hom ≫ (g.app T).map b.inv := by
      rw [comp_hom]
      change S.inv.map ((familyIso f g D p).hom ≫ (bridge g D ys).hom) ≫ u.hom = _
      rw [hk]
      change S.inv.map (S.inv.preimage (e' ≪≫ (g.app T).mapIso b.symm ≪≫ u.symm).hom) ≫ u.hom = _
      erw [S.inv.map_preimage]
      change (e.hom ≫ (g.app T).map b.inv ≫ u.inv) ≫ u.hom = _
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine ⟨⟨D,p⟩, ⟨{ hom := ⟨𝟙 _, b.hom, ?_⟩
                      inv := ⟨𝟙 _, b.inv, ?_⟩
                      hom_inv_id := ?_
                      inv_hom_id := ?_ }⟩⟩
    · change (lmbDesc f T).map (𝟙 (⟨D,x⟩ : LMBDisjointUnionFiber X T)) ≫ e.hom = (stackComparisonIso f g D p).hom ≫ (g.app T).map b.hom
      rw [hcmp]
      rw [(lmbDesc f T).map_id, Category.id_comp, Category.assoc, ← (g.app T).map_comp, b.inv_hom_id, (g.app T).map_id, Category.comp_id]
    · change (lmbDesc f T).map (𝟙 (⟨D,x⟩ : LMBDisjointUnionFiber X T)) ≫ (stackComparisonIso f g D p).hom = e.hom ≫ (g.app T).map b.inv
      rw [hcmp, (lmbDesc f T).map_id, Category.id_comp]
    · apply (TwoFiberProd.Hom.mk.injEq _ _ _ _ _ _).mpr
      exact ⟨by exact Category.id_comp _, b.hom_inv_id⟩
    · apply (TwoFiberProd.Hom.mk.injEq _ _ _ _ _ _).mpr
      exact ⟨by exact Category.id_comp _, b.inv_hom_id⟩

def cfIso {A : Type} [Category A] {G T : Type} [AddGroup G]
    (F H : A ⥤ ClassifyingFiber G T)
    (h : ∀ {a b : A} (f : a ⟶ b) (t : T), F.map f t = H.map f t) : F ≅ H :=
  NatIso.ofComponents
    (fun _ => { hom := fun _ => 0
                inv := fun _ => 0
                hom_inv_id := by funext t; exact zero_add 0
                inv_hom_id := by funext t; exact zero_add 0 })
    (by
      intro a b f
      funext t
      change F.map f t + 0 = 0 + H.map f t
      rw [add_zero, zero_add, h])

def cfPull (G : Type) [AddGroup G] {S T : Type} (u : S ⟶ T) :
    ClassifyingFiber G T ⥤ ClassifyingFiber G S where
  obj _ := ⟨PUnit.unit⟩
  map m t := m (u t)
  map_id _ := rfl
  map_comp _ _ := rfl

def cfStack (G : Type) [AddGroup G] : GroupoidStack Type where
  fiber := ClassifyingFiber G
  instGroupoid := classifyingFiberGroupoid G
  pull := cfPull G
  pullId T := cfIso _ _ (by intros; rfl)
  pullComp u v := cfIso _ _ (by intros; rfl)
  descent := by
    intro I T D
    constructor
    · constructor
      intro a b m n h
      have hm : TypeCat.ofHom (X := T) (Y := G) m = TypeCat.ofHom n := by
        apply Limits.Cofan.IsColimit.hom_ext D.isColimit
        intro i
        ext t
        exact congr_fun (congr_fun h i) t
      funext t
      exact congrArg (fun f : T ⟶ G => f t) hm
    · constructor
      intro a b m
      let k := fun i => TypeCat.ofHom (X := D.part i) (Y := G) (m i)
      let d := Limits.Cofan.IsColimit.desc D.isColimit k
      refine ⟨fun t => d t, ?_⟩
      funext i t
      exact congrArg (fun f : D.part i ⟶ G => f t) (Limits.Cofan.IsColimit.fac D.isColimit k i)
    · apply Functor.essSurj_of_surj
      intro xs
      refine ⟨⟨PUnit.unit⟩, ?_⟩
      funext i
      rcases xs i with ⟨⟨⟩⟩
      rfl

def cfZero (G H : Type) [AddGroup G] [AddGroup H] (T : Type) :
    ClassifyingFiber G T ⥤ ClassifyingFiber H T where
  obj _ := ⟨PUnit.unit⟩
  map _ _ := 0
  map_id _ := rfl
  map_comp _ _ := by funext t; exact (zero_add 0).symm

def cfMorph (G H : Type) [AddGroup G] [AddGroup H] :
    StackMorphism (cfStack G) (cfStack H) where
  app := cfZero G H
  comm u := cfIso _ _ (by intros; rfl)

end OMA.P_mo_353918

open OMA.P_mo_353918

theorem OMA.solution : type_of% @OMA.S_mo_353918.main := by
  refine ⟨?_, ?_, ?_⟩
  · intros
    apply OMA.P_mo_353918.point
  · intros
    apply OMA.P_mo_353918.stack
  · refine ⟨cfStack (ZMod 2), cfStack (ZMod 3), cfStack (ZMod 6),
      cfMorph _ _, cfMorph _ _, cfMorph _ _, ?_, ?_, ?_, ?_⟩
    · intro T; rfl
    · intro T; rfl
    · intro T; rfl
    · intro T
      apply stack
