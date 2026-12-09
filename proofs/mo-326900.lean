import OMAStatements.S_mo_326900

namespace OMA.P_mo_326900

universe u1 v1 u2 v2 u3 v3

open OMA.S_mo_326900

private theorem natTrans_ext {C : Cat.{u1, v1}} {D : Cat.{u2, v2}} {F G : CatFunctor C D}
    {α β : NatTrans F G} (h : ∀ X, α.app X = β.app X) : α = β := by
  cases α
  cases β
  congr
  funext X
  exact h X

/-- Clause 1: Left adjoints preserve all colimits of any small shape `J`. -/
private theorem leftAdjoint_preserves (J : Cat.{0, 0}) (B : Cat.{1, 0}) (C : Cat.{1, 0})
    (L : CatFunctor B C) (hAdj : Nonempty (IsLeftAdjoint L)) : PreservesColimitsOfShape J L := by
  rcases hAdj with ⟨adj⟩
  intro D c hc
  let mkS' : Cocone (functorComp D L) → Cocone D := fun s =>
    { pt := adj.R.obj s.pt
      ι := fun j => adj.homEquiv (D.obj j) s.pt (s.ι j)
      w := fun {j k} f => by
        have hw := s.w f
        dsimp [functorComp] at hw
        have hn := adj.homEquiv_nat_left s.pt (D.map f) (s.ι k)
        rw [hw] at hn
        exact hn.symm }
  refine ⟨{
    desc := fun s => (adj.homEquiv c.pt s.pt).symm (hc.desc (mkS' s))
    fac := fun s j => by
      dsimp [mapCocone, functorComp]
      apply (adj.homEquiv (D.obj j) s.pt).injective
      have hn := adj.homEquiv_nat_left s.pt (c.ι j) ((adj.homEquiv c.pt s.pt).symm (hc.desc (mkS' s)))
      rw [hn, (adj.homEquiv c.pt s.pt).apply_symm_apply]
      exact hc.fac (mkS' s) j
    uniq := fun s m hm => by
      dsimp [mapCocone, functorComp] at hm ⊢
      apply (adj.homEquiv c.pt s.pt).injective
      rw [(adj.homEquiv c.pt s.pt).apply_symm_apply]
      exact hc.uniq (mkS' s) ((adj.homEquiv c.pt s.pt) m) (fun j => by
        have hn := adj.homEquiv_nat_left s.pt (c.ι j) m
        rw [← hn, hm j]) }⟩

/-- Clause 2: The covariant Yoneda embedding `A → (Type^A)^op` preserves all colimits in `A`. -/
private theorem covYoneda_preserves (J : Cat.{0, 0}) (A : Cat.{0, 0}) :
    PreservesColimitsOfShape J (covYoneda A) := by
  intro D c hc
  refine ⟨{
    desc := fun s =>
      { app := fun a x =>
          let t : Cocone D :=
            { pt := a
              ι := fun j => (s.ι j).app a x
              w := fun {j k} f => by
                have hw := congrArg (fun u => u.app a x) (s.w f)
                exact hw }
          hc.desc t
        naturality := fun {a b} g => by
          funext x
          dsimp [TypeCat, covYoneda]
          let t_a : Cocone D :=
            { pt := a
              ι := fun j => (s.ι j).app a x
              w := fun {j k} f => congrArg (fun u => u.app a x) (s.w f) }
          let t_b : Cocone D :=
            { pt := b
              ι := fun j => (s.ι j).app b (s.pt.map g x)
              w := fun {j k} f => congrArg (fun u => u.app b (s.pt.map g x)) (s.w f) }
          have huniq : A.comp (hc.desc t_a) g = hc.desc t_b := by
            apply hc.uniq t_b
            intro j
            rw [← A.comp_assoc, hc.fac t_a j]
            have hnat := congrArg (fun u => u x) ((s.ι j).naturality g)
            exact hnat.symm
          exact huniq.symm }
    fac := fun s j => by
      dsimp [mapCocone, CoPShOpCat]
      apply natTrans_ext
      intro a
      funext x
      dsimp [natComp, TypeCat, covYoneda]
      exact hc.fac _ j
    uniq := fun s m hm => by
      dsimp [mapCocone, CoPShOpCat] at hm
      apply natTrans_ext
      intro a
      funext x
      let t : Cocone D :=
        { pt := a
          ι := fun j => (s.ι j).app a x
          w := fun {j k} f => congrArg (fun u => u.app a x) (s.w f) }
      exact hc.uniq t (m.app a x) (fun j => congrArg (fun u => u.app a x) (hm j)) }⟩

/-- Constant functor `(Type^1)^op → Type` with value `X`. -/
private def constCoPSh (X : Type) : CatFunctor (CoPShOpCat unitCat) TypeCat where
  obj := fun _ => X
  map := fun _ x => x
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Unique morphism in `(Type^1)^op` from `covYoneda unitCat ★` to any `P : CoPShOpCat unitCat`. -/
private def initMorUnit (P : (CoPShOpCat unitCat).Obj) :
    (CoPShOpCat unitCat).Hom ((covYoneda unitCat).obj PUnit.unit) P where
  app := fun _ _ => PUnit.unit
  naturality := fun _ => rfl

/-- `constCoPSh (F ★)` is a left Kan extension of `F : 1 → Type` along `covYoneda unitCat`. -/
private def constUnitEta (F : CatFunctor unitCat TypeCat) :
    NatTrans F (functorComp (covYoneda unitCat) (constCoPSh (F.obj PUnit.unit))) where
  app := fun _ x => x
  naturality := fun _ => by
    funext x
    dsimp [TypeCat, functorComp, constCoPSh]
    exact congrArg (fun f => f x) (F.map_id PUnit.unit)

private theorem constCoPSh_isLan (F : CatFunctor unitCat TypeCat) :
    IsLeftKanExtension (covYoneda unitCat) F (constCoPSh (F.obj PUnit.unit)) (constUnitEta F) := by
  intro G α
  let β0 : NatTrans (constCoPSh (F.obj PUnit.unit)) G :=
    { app := fun P x => G.map (initMorUnit P) (α.app PUnit.unit x)
      naturality := fun {P Q} f => by
        funext x
        dsimp [TypeCat, constCoPSh]
        have hcomp : (CoPShOpCat unitCat).comp (initMorUnit P) f = initMorUnit Q := by
          apply natTrans_ext
          intro _
          rfl
        have hG := congrArg (fun u => u (α.app PUnit.unit x)) (G.map_comp (initMorUnit P) f)
        rw [hcomp] at hG
        exact hG }
  refine ⟨β0, ?_, ?_⟩
  · apply natTrans_ext
    intro u
    cases u
    funext x
    dsimp [natComp, TypeCat, constUnitEta, whiskerLeft, β0]
    have hid : initMorUnit ((covYoneda unitCat).obj PUnit.unit) =
        (CoPShOpCat unitCat).id ((covYoneda unitCat).obj PUnit.unit) := by
      apply natTrans_ext
      intro _
      rfl
    rw [hid, G.map_id]
    rfl
  · intro β hβ
    apply natTrans_ext
    intro P
    funext x
    have hnat := congrArg (fun u => u x) (β.naturality (initMorUnit P))
    dsimp [TypeCat, constCoPSh] at hnat
    have hα := congrArg (fun u => u.app PUnit.unit x) hβ
    dsimp [natComp, TypeCat, constUnitEta, whiskerLeft] at hα
    rw [hnat, hα]

/-- Exponential functor `P ↦ (P ★ → F ★)` on `(Type^1)^op`. -/
private def expCoPSh (F : CatFunctor unitCat TypeCat) : CatFunctor (CoPShOpCat unitCat) TypeCat where
  obj := fun P => P.obj PUnit.unit → F.obj PUnit.unit
  map := fun f h q => h (f.app PUnit.unit q)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Counit `ε : expCoPSh F ∘ covYoneda unitCat ⟹ F`. -/
private def expUnitEps (F : CatFunctor unitCat TypeCat) :
    NatTrans (functorComp (covYoneda unitCat) (expCoPSh F)) F where
  app := fun _ h => h PUnit.unit
  naturality := fun _ => by
    funext h
    dsimp [TypeCat, functorComp, expCoPSh, covYoneda]
    have hF := congrArg (fun u => u (h PUnit.unit)) (F.map_id PUnit.unit)
    exact hF.symm

/-- Element `p : P ★` induces a morphism `P → covYoneda unitCat ★` in `(Type^1)^op`. -/
private def ptMorUnit (P : (CoPShOpCat unitCat).Obj) (p : P.obj PUnit.unit) :
    (CoPShOpCat unitCat).Hom P ((covYoneda unitCat).obj PUnit.unit) where
  app := fun _ _ => p
  naturality := fun _ => by
    funext _
    dsimp [TypeCat, covYoneda]
    exact (congrArg (fun u => u p) (P.map_id PUnit.unit)).symm

private theorem expCoPSh_isRan (F : CatFunctor unitCat TypeCat) :
    IsRightKanExtension (covYoneda unitCat) F (expCoPSh F) (expUnitEps F) := by
  intro G α
  let β0 : NatTrans G (expCoPSh F) :=
    { app := fun P g p => α.app PUnit.unit (G.map (ptMorUnit P p) g)
      naturality := fun {P Q} f => by
        funext g q
        dsimp [TypeCat, expCoPSh]
        have hcomp : (CoPShOpCat unitCat).comp f (ptMorUnit Q q) =
            ptMorUnit P (f.app PUnit.unit q) := by
          apply natTrans_ext
          intro _
          rfl
        have hG := congrArg (fun u => u g) (G.map_comp f (ptMorUnit Q q))
        rw [hcomp] at hG
        exact congrArg (α.app PUnit.unit) hG.symm }
  refine ⟨β0, ?_, ?_⟩
  · apply natTrans_ext
    intro u
    cases u
    funext g
    dsimp [natComp, TypeCat, whiskerLeft, expUnitEps, β0]
    have hid : ptMorUnit ((covYoneda unitCat).obj PUnit.unit) PUnit.unit =
        (CoPShOpCat unitCat).id ((covYoneda unitCat).obj PUnit.unit) := by
      apply natTrans_ext
      intro _
      rfl
    rw [hid, G.map_id]
    rfl
  · intro β hβ
    apply natTrans_ext
    intro P
    funext g p
    have hnat := congrArg (fun u => u g PUnit.unit) (β.naturality (ptMorUnit P p))
    dsimp [TypeCat, expCoPSh] at hnat
    have hα := congrArg (fun u => u.app PUnit.unit (G.map (ptMorUnit P p) g)) hβ
    dsimp [natComp, TypeCat, whiskerLeft, expUnitEps] at hα
    exact hnat.symm.trans hα

/-- Binary coproduct in `(Type^1)^op` of `P` with itself (whose legs are identical when
`P ★` is a subsingleton). -/
private def pairDiag (P : (CoPShOpCat unitCat).Obj) : CatFunctor pairCat (CoPShOpCat unitCat) where
  obj := fun _ => P
  map := fun _ => (CoPShOpCat unitCat).id P
  map_id := fun _ => rfl
  map_comp := fun _ _ => by
    dsimp [CoPShOpCat]
    apply natTrans_ext
    intro _
    rfl

private def prodCoPSh (P : (CoPShOpCat unitCat).Obj) : (CoPShOpCat unitCat).Obj where
  obj := fun _ => P.obj PUnit.unit × P.obj PUnit.unit
  map := fun _ x => x
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def pairCocone (P : (CoPShOpCat unitCat).Obj) : Cocone (pairDiag P) where
  pt := prodCoPSh P
  ι := fun b =>
    match b with
    | false =>
      { app := fun _ x => x.1
        naturality := fun _ => by
          funext x
          dsimp [TypeCat, prodCoPSh]
          exact (congrArg (fun u => u x.1) (P.map_id PUnit.unit)).symm }
    | true =>
      { app := fun _ x => x.2
        naturality := fun _ => by
          funext x
          dsimp [TypeCat, prodCoPSh]
          exact (congrArg (fun u => u x.2) (P.map_id PUnit.unit)).symm }
  w := fun {j k} f => by
    cases f.down
    dsimp [pairDiag, CoPShOpCat]
    apply natTrans_ext
    intro _
    rfl

private def pairCocone_isColimit (P : (CoPShOpCat unitCat).Obj) : IsColimit (pairCocone P) where
  desc := fun s =>
    { app := fun _ x => ((s.ι false).app PUnit.unit x, (s.ι true).app PUnit.unit x)
      naturality := fun {X Y} f => by
        cases X; cases Y; cases f
        funext x
        dsimp [TypeCat, prodCoPSh]
        have h1 := congrArg (fun u => u x) ((s.ι false).naturality (X := PUnit.unit) (Y := PUnit.unit) PUnit.unit)
        have h2 := congrArg (fun u => u x) ((s.ι true).naturality (X := PUnit.unit) (Y := PUnit.unit) PUnit.unit)
        dsimp [TypeCat, pairDiag] at h1 h2
        have hP1 := congrArg (fun u => u ((s.ι false).app PUnit.unit x)) (P.map_id PUnit.unit)
        have hP2 := congrArg (fun u => u ((s.ι true).app PUnit.unit x)) (P.map_id PUnit.unit)
        exact Prod.ext (h1.trans hP1) (h2.trans hP2) }
  fac := fun s j => by
    cases j <;> (apply natTrans_ext; intro u; cases u; rfl)
  uniq := fun s m hm => by
    apply natTrans_ext
    intro u
    cases u
    funext x
    have h1 := congrArg (fun w => w.app PUnit.unit x) (hm false)
    have h2 := congrArg (fun w => w.app PUnit.unit x) (hm true)
    exact Prod.ext h1 h2

/-- If `P ★` is a subsingleton (`∀ x y, x = y`), then the two legs of `pairCocone P` are equal,
so any functor `G : (Type^1)^op → Type` preserving `pairCat`-colimits must map `P` to an
empty type. -/
private theorem subsingleton_pair_obstruction (G : CatFunctor (CoPShOpCat unitCat) TypeCat)
    (P : (CoPShOpCat unitCat).Obj) (hSub : ∀ x y : P.obj PUnit.unit, x = y)
    (hPres : PreservesColimitsOfShape pairCat G) (x : G.obj P) : False := by
  rcases hPres (pairDiag P) (pairCocone P) (pairCocone_isColimit P) with ⟨hc⟩
  have hlegs : (pairCocone P).ι false = (pairCocone P).ι true := by
    apply natTrans_ext
    intro u
    cases u
    funext p
    exact hSub p.1 p.2
  let sBool : Cocone (functorComp (pairDiag P) G) :=
    { pt := Bool
      ι := fun b _ => b
      w := fun {j k} f => by
        cases f.down
        rfl }
  have hF := congrArg (fun u => u x) (hc.fac sBool false)
  have hT := congrArg (fun u => u x) (hc.fac sBool true)
  dsimp [mapCocone, TypeCat, sBool] at hF hT
  rw [hlegs] at hF
  have hFT : false = true := hF.symm.trans hT
  exact Bool.noConfusion hFT

/-- Any two left Kan extensions of `F` along `Y` are mutually comparable via natural
transformations, so if one maps `P` to a nonempty type, so does the other. -/
private theorem lan_transfer {F : CatFunctor unitCat TypeCat}
    {L1 L2 : CatFunctor (CoPShOpCat unitCat) TypeCat}
    {η1 : NatTrans F (functorComp (covYoneda unitCat) L1)}
    {η2 : NatTrans F (functorComp (covYoneda unitCat) L2)}
    (h1 : IsLeftKanExtension (covYoneda unitCat) F L1 η1) :
    Nonempty (NatTrans L1 L2) := by
  rcases h1 L2 η2 with ⟨β, _, _⟩
  exact ⟨β⟩

private theorem ran_transfer {F : CatFunctor unitCat TypeCat}
    {R1 R2 : CatFunctor (CoPShOpCat unitCat) TypeCat}
    {ε1 : NatTrans (functorComp (covYoneda unitCat) R1) F}
    {ε2 : NatTrans (functorComp (covYoneda unitCat) R2) F}
    (h2 : IsRightKanExtension (covYoneda unitCat) F R2 ε2) :
    Nonempty (NatTrans R1 R2) := by
  rcases h2 R1 ε1 with ⟨β, _, _⟩
  exact ⟨β⟩

/-- An empty-valued functor `B → Type` preserves all colimits of any small shape `J`. -/
private theorem empty_functor_preserves {B : Cat.{1, 0}} (L : CatFunctor B TypeCat)
    (hEmpty : ∀ P : B.Obj, L.obj P → False) (J : Cat.{0, 0}) :
    PreservesColimitsOfShape J L := by
  intro D c _
  refine ⟨{
    desc := fun s x => False.elim (hEmpty c.pt x)
    fac := fun s j => by
      funext x
      exact False.elim (hEmpty (D.obj j) x)
    uniq := fun s m _ => by
      funext x
      exact False.elim (hEmpty c.pt x) }⟩

/-- The empty copresheaf `★ ↦ PEmpty` in `(Type^1)^op`. -/
private def emptyCoPSh : (CoPShOpCat unitCat).Obj where
  obj := fun _ => PEmpty
  map := fun _ x => x
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Clause 3: Sharp classification of `Lan` and `Ran` along `covYoneda unitCat`. -/
private theorem unit_classification (F : CatFunctor unitCat TypeCat) :
    (∃ (L : CatFunctor (CoPShOpCat unitCat) TypeCat)
       (η : NatTrans F (functorComp (covYoneda unitCat) L)),
      IsLeftKanExtension (covYoneda unitCat) F L η) ∧
    (∀ (L : CatFunctor (CoPShOpCat unitCat) TypeCat)
       (η : NatTrans F (functorComp (covYoneda unitCat) L)),
      IsLeftKanExtension (covYoneda unitCat) F L η →
      (PreservesColimitsOfShape pairCat L ↔ (F.obj PUnit.unit → False)) ∧
      ((F.obj PUnit.unit → False) →
        ∀ J : Cat.{0, 0}, PreservesColimitsOfShape J L)) ∧
    (∃ (R : CatFunctor (CoPShOpCat unitCat) TypeCat)
       (ε : NatTrans (functorComp (covYoneda unitCat) R) F),
      IsRightKanExtension (covYoneda unitCat) F R ε) ∧
    (∀ (R : CatFunctor (CoPShOpCat unitCat) TypeCat)
       (ε : NatTrans (functorComp (covYoneda unitCat) R) F),
      IsRightKanExtension (covYoneda unitCat) F R ε →
      ¬ PreservesColimitsOfShape pairCat R) := by
  refine ⟨⟨constCoPSh (F.obj PUnit.unit), constUnitEta F, constCoPSh_isLan F⟩, ?_,
          ⟨expCoPSh F, expUnitEps F, expCoPSh_isRan F⟩, ?_⟩
  · intro L η hLan
    have hEmptyAll : (F.obj PUnit.unit → False) → ∀ P, L.obj P → False := by
      intro hF P x
      rcases lan_transfer (L2 := constCoPSh (F.obj PUnit.unit)) (η2 := constUnitEta F) hLan with ⟨β⟩
      exact hF (β.app P x)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro hPres fx
      have lx : L.obj ((covYoneda unitCat).obj PUnit.unit) := η.app PUnit.unit fx
      exact subsingleton_pair_obstruction L ((covYoneda unitCat).obj PUnit.unit)
        (fun a b => by cases a; cases b; rfl) hPres lx
    · intro hF
      exact empty_functor_preserves L (hEmptyAll hF) pairCat
    · intro hF J
      exact empty_functor_preserves L (hEmptyAll hF) J
  · intro R ε hRan hPres
    rcases ran_transfer (R1 := expCoPSh F) (ε1 := expUnitEps F) hRan with ⟨β⟩
    let rx : R.obj emptyCoPSh := β.app emptyCoPSh (fun e => PEmpty.elim e)
    exact subsingleton_pair_obstruction R emptyCoPSh (fun a _ => PEmpty.elim a) hPres rx

/-- Unique morphism in `(Type^1)^op` from any `P` to the terminal object `emptyCoPSh`. -/
private def termMorUnit (P : (CoPShOpCat unitCat).Obj) :
    (CoPShOpCat unitCat).Hom P emptyCoPSh where
  app := fun _ e => PEmpty.elim e
  naturality := fun _ => by funext e; exact PEmpty.elim e

/-- `constCoPSh PEmpty` is a left adjoint (with right adjoint constant `emptyCoPSh`). -/
private def emptyLeftAdjoint : IsLeftAdjoint (constCoPSh PEmpty) where
  R :=
    { obj := fun _ => emptyCoPSh
      map := fun _ => (CoPShOpCat unitCat).id emptyCoPSh
      map_id := fun _ => rfl
      map_comp := fun _ _ => by
        dsimp [CoPShOpCat]
        apply natTrans_ext
        intro _
        funext e
        exact PEmpty.elim e }
  homEquiv := fun X _ =>
    { toFun := fun _ => termMorUnit X
      invFun := fun _ e => PEmpty.elim e
      left_inv := fun f => by funext e; exact PEmpty.elim e
      right_inv := fun g => by
        apply natTrans_ext
        intro _
        funext e
        exact PEmpty.elim e }
  homEquiv_nat_left := fun _ _ _ => by
    apply natTrans_ext
    intro _
    funext e
    exact PEmpty.elim e

/-- Clause 4: Concrete positive and negative witnesses. -/
private theorem concrete_witnesses :
    (∃ (L : CatFunctor (CoPShOpCat unitCat) TypeCat)
       (η : NatTrans emptyUnitCatFunctor (functorComp (covYoneda unitCat) L)),
      IsLeftKanExtension (covYoneda unitCat) emptyUnitCatFunctor L η ∧
      Nonempty (IsLeftAdjoint L) ∧
      ∀ J : Cat.{0, 0}, PreservesColimitsOfShape J L) ∧
    (∃ (L : CatFunctor (CoPShOpCat unitCat) TypeCat)
       (η : NatTrans punitUnitCatFunctor (functorComp (covYoneda unitCat) L))
       (R : CatFunctor (CoPShOpCat unitCat) TypeCat)
       (ε : NatTrans (functorComp (covYoneda unitCat) R) punitUnitCatFunctor),
      IsLeftKanExtension (covYoneda unitCat) punitUnitCatFunctor L η ∧
      IsRightKanExtension (covYoneda unitCat) punitUnitCatFunctor R ε ∧
      ¬ PreservesColimitsOfShape pairCat L ∧
      ¬ PreservesColimitsOfShape pairCat R) := by
  constructor
  · refine ⟨constCoPSh PEmpty, constUnitEta emptyUnitCatFunctor,
      constCoPSh_isLan emptyUnitCatFunctor, ⟨emptyLeftAdjoint⟩, ?_⟩
    intro J
    exact leftAdjoint_preserves J (CoPShOpCat unitCat) TypeCat (constCoPSh PEmpty) ⟨emptyLeftAdjoint⟩
  · have hU := unit_classification punitUnitCatFunctor
    refine ⟨constCoPSh PUnit, constUnitEta punitUnitCatFunctor,
      expCoPSh punitUnitCatFunctor, expUnitEps punitUnitCatFunctor,
      constCoPSh_isLan punitUnitCatFunctor, expCoPSh_isRan punitUnitCatFunctor, ?_, ?_⟩
    · intro hPres
      exact (hU.2.1 _ _ (constCoPSh_isLan punitUnitCatFunctor)).1.mp hPres PUnit.unit
    · exact hU.2.2.2 _ _ (expCoPSh_isRan punitUnitCatFunctor)

end OMA.P_mo_326900

theorem OMA.solution : type_of% @OMA.S_mo_326900.main :=
  ⟨OMA.P_mo_326900.leftAdjoint_preserves,
   OMA.P_mo_326900.covYoneda_preserves,
   OMA.P_mo_326900.unit_classification,
   OMA.P_mo_326900.concrete_witnesses⟩
