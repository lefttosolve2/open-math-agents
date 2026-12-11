import OMAStatements.S_mo_507738

namespace OMA.P_mo_507738

open OMA.S_mo_507738

/-! ## Section 1: Slice Base Change from Vertical Pullbacks (Question 1) -/

private lemma sliceHom_ext {B : DoubleCat} {M : B.Obj1} {x y : SliceObj B M}
    {f g : SliceHom x y} (h : f.hom = g.hom) : f = g := by
  cases f with
  | mk fh fc =>
    cases g with
    | mk gh gc =>
      dsimp only at h
      subst h
      rfl

private lemma baseChangeMap_pr2 {B : DoubleCat} (hb : HasVertPullbacks B)
    {N M : B.Obj1} (θ : B.Mor1 N M) {y₁ y₂ : SliceObj B M} (f : SliceHom y₁ y₂) :
    B.mor1Comp (hb.pbPr2 θ y₂.proj) (baseChangeMap hb θ f).hom =
      B.mor1Comp f.hom (hb.pbPr2 θ y₁.proj) := by
  have hcomm : B.mor1Comp θ (hb.pbPr1 θ y₁.proj) =
      B.mor1Comp y₂.proj (B.mor1Comp f.hom (hb.pbPr2 θ y₁.proj)) := by
    rw [← B.mor1_assoc, f.comm, (hb.pbSpec θ y₁.proj).1]
  exact (Classical.choose_spec
    ((hb.pbSpec θ y₂.proj).2 (hb.pbPr1 θ y₁.proj)
      (B.mor1Comp f.hom (hb.pbPr2 θ y₁.proj)) hcomm)).2.1

private lemma baseChangeMap_id {B : DoubleCat} (hb : HasVertPullbacks B)
    {N M : B.Obj1} (θ : B.Mor1 N M) (y : SliceObj B M) :
    baseChangeMap hb θ (sliceId y) = sliceId (baseChangeObj hb θ y) := by
  apply sliceHom_ext
  have hcomm : B.mor1Comp θ (hb.pbPr1 θ y.proj) =
      B.mor1Comp y.proj (hb.pbPr2 θ y.proj) := (hb.pbSpec θ y.proj).1
  rcases (hb.pbSpec θ y.proj).2 (hb.pbPr1 θ y.proj) (hb.pbPr2 θ y.proj) hcomm with
    ⟨u, _, _, huniq⟩
  have h1 : (baseChangeMap hb θ (sliceId y)).hom = u := by
    apply huniq
    · exact (baseChangeMap hb θ (sliceId y)).comm
    · have hpr := baseChangeMap_pr2 hb θ (sliceId y)
      dsimp only [sliceId] at hpr
      rw [B.mor1_id_comp] at hpr
      exact hpr
  have h2 : (sliceId (baseChangeObj hb θ y)).hom = u := by
    apply huniq
    · exact B.mor1_comp_id (hb.pbPr1 θ y.proj)
    · exact B.mor1_comp_id (hb.pbPr2 θ y.proj)
  exact h1.trans h2.symm

private lemma baseChangeMap_comp {B : DoubleCat} (hb : HasVertPullbacks B)
    {N M : B.Obj1} (θ : B.Mor1 N M) {y₁ y₂ y₃ : SliceObj B M}
    (g : SliceHom y₂ y₃) (f : SliceHom y₁ y₂) :
    baseChangeMap hb θ (sliceComp g f) =
      sliceComp (baseChangeMap hb θ g) (baseChangeMap hb θ f) := by
  apply sliceHom_ext
  have hcomm : B.mor1Comp θ (hb.pbPr1 θ y₁.proj) =
      B.mor1Comp y₃.proj (B.mor1Comp (B.mor1Comp g.hom f.hom) (hb.pbPr2 θ y₁.proj)) := by
    rw [← B.mor1_assoc, ← B.mor1_assoc, g.comm, f.comm, (hb.pbSpec θ y₁.proj).1]
  rcases (hb.pbSpec θ y₃.proj).2 (hb.pbPr1 θ y₁.proj)
      (B.mor1Comp (B.mor1Comp g.hom f.hom) (hb.pbPr2 θ y₁.proj)) hcomm with
    ⟨u, _, _, huniq⟩
  have h1 : (baseChangeMap hb θ (sliceComp g f)).hom = u := by
    apply huniq
    · exact (baseChangeMap hb θ (sliceComp g f)).comm
    · exact baseChangeMap_pr2 hb θ (sliceComp g f)
  have h2 : (sliceComp (baseChangeMap hb θ g) (baseChangeMap hb θ f)).hom = u := by
    apply huniq
    · exact (sliceComp (baseChangeMap hb θ g) (baseChangeMap hb θ f)).comm
    · dsimp only [sliceComp]
      have hg := baseChangeMap_pr2 hb θ g
      have hf := baseChangeMap_pr2 hb θ f
      exact
        ((B.mor1_assoc (hb.pbPr2 θ y₃.proj) (baseChangeMap hb θ g).hom (baseChangeMap hb θ f).hom).symm.trans
        ((congrArg (fun m => B.mor1Comp m (baseChangeMap hb θ f).hom) hg).trans
        ((B.mor1_assoc g.hom (hb.pbPr2 θ y₂.proj) (baseChangeMap hb θ f).hom).trans
        ((congrArg (B.mor1Comp g.hom) hf).trans
         (B.mor1_assoc g.hom f.hom (hb.pbPr2 θ y₁.proj)).symm))))
  exact h1.trans h2.symm

private lemma postComp_adj_baseChange {B : DoubleCat} (hb : HasVertPullbacks B)
    {N M : B.Obj1} (θ : B.Mor1 N M) (x : SliceObj B N) (y : SliceObj B M) :
    ∃ (toAdj : SliceHom (postCompObj θ x) y → SliceHom x (baseChangeObj hb θ y))
      (invAdj : SliceHom x (baseChangeObj hb θ y) → SliceHom (postCompObj θ x) y),
      (∀ f, invAdj (toAdj f) = f) ∧ (∀ g, toAdj (invAdj g) = g) := by
  let toAdj : SliceHom (postCompObj θ x) y → SliceHom x (baseChangeObj hb θ y) := fun f =>
    let hex := (hb.pbSpec θ y.proj).2 x.proj f.hom f.comm.symm
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  let invAdj : SliceHom x (baseChangeObj hb θ y) → SliceHom (postCompObj θ x) y := fun g =>
    ⟨B.mor1Comp (hb.pbPr2 θ y.proj) g.hom, by
      dsimp only [postCompObj]
      have hgcomm : B.mor1Comp (hb.pbPr1 θ y.proj) g.hom = x.proj := g.comm
      calc
        B.mor1Comp y.proj (B.mor1Comp (hb.pbPr2 θ y.proj) g.hom)
          = B.mor1Comp (B.mor1Comp y.proj (hb.pbPr2 θ y.proj)) g.hom := (B.mor1_assoc _ _ _).symm
        _ = B.mor1Comp (B.mor1Comp θ (hb.pbPr1 θ y.proj)) g.hom := by rw [(hb.pbSpec θ y.proj).1]
        _ = B.mor1Comp θ (B.mor1Comp (hb.pbPr1 θ y.proj) g.hom) := B.mor1_assoc _ _ _
        _ = B.mor1Comp θ x.proj := by rw [hgcomm]⟩
  refine ⟨toAdj, invAdj, ?_, ?_⟩
  · intro f
    apply sliceHom_ext
    dsimp only [toAdj, invAdj]
    exact (Classical.choose_spec ((hb.pbSpec θ y.proj).2 x.proj f.hom f.comm.symm)).2.1
  · intro g
    apply sliceHom_ext
    have hcomm : B.mor1Comp θ x.proj = B.mor1Comp y.proj (invAdj g).hom := (invAdj g).comm.symm
    rcases (hb.pbSpec θ y.proj).2 x.proj (invAdj g).hom hcomm with ⟨u, _, _, huniq⟩
    have h1 : (toAdj (invAdj g)).hom = u := by
      apply huniq
      · exact (toAdj (invAdj g)).comm
      · exact (Classical.choose_spec
          ((hb.pbSpec θ y.proj).2 x.proj (invAdj g).hom (invAdj g).comm.symm)).2.1
    have h2 : g.hom = u := by
      apply huniq
      · exact g.comm
      · rfl
    exact h1.trans h2.symm

/-! ## Section 2: Concrete Witness `HasVertPullbacks sqDoubleCat` -/

private def sqHasVertPullbacks : HasVertPullbacks sqDoubleCat where
  pbObj := fun {N M X} θ p =>
    let P0 := { z : N.1 × X.1 // θ.1.1 z.1 = p.1.1 z.2 }
    let P1 := { w : N.2.1 × X.2.1 // θ.1.2 w.1 = p.1.2 w.2 }
    let Pf : P0 → P1 := fun z =>
      ⟨⟨N.2.2 z.1.1, X.2.2 z.1.2⟩, by
        calc
          θ.1.2 (N.2.2 z.1.1) = M.2.2 (θ.1.1 z.1.1) := (θ.2 z.1.1).symm
          _ = M.2.2 (p.1.1 z.1.2) := congrArg M.2.2 z.2
          _ = p.1.2 (X.2.2 z.1.2) := p.2 z.1.2⟩
    ⟨P0, P1, Pf⟩
  pbPr1 := fun _ _ => ⟨⟨fun z => z.1.1, fun w => w.1.1⟩, fun _ => rfl⟩
  pbPr2 := fun _ _ => ⟨⟨fun z => z.1.2, fun w => w.1.2⟩, fun _ => rfl⟩
  pbSpec := fun {N M X} θ p => by
    refine ⟨?_, ?_⟩
    · apply Subtype.ext
      exact Prod.ext (funext fun z => z.2) (funext fun w => w.2)
    · intro W q₁ q₂ hq
      have h1 : ∀ x : W.1, θ.1.1 (q₁.1.1 x) = p.1.1 (q₂.1.1 x) :=
        fun x => congrFun (congrArg (fun m => m.1.1) hq) x
      have h2 : ∀ y : W.2.1, θ.1.2 (q₁.1.2 y) = p.1.2 (q₂.1.2 y) :=
        fun y => congrFun (congrArg (fun m => m.1.2) hq) y
      let u : sqDoubleCat.Mor1 W
          ⟨{ z : N.1 × X.1 // θ.1.1 z.1 = p.1.1 z.2 },
           { w : N.2.1 × X.2.1 // θ.1.2 w.1 = p.1.2 w.2 },
           fun z => ⟨⟨N.2.2 z.1.1, X.2.2 z.1.2⟩, by
             calc
               θ.1.2 (N.2.2 z.1.1) = M.2.2 (θ.1.1 z.1.1) := (θ.2 z.1.1).symm
               _ = M.2.2 (p.1.1 z.1.2) := congrArg M.2.2 z.2
               _ = p.1.2 (X.2.2 z.1.2) := p.2 z.1.2⟩⟩ :=
        ⟨⟨fun x => ⟨⟨q₁.1.1 x, q₂.1.1 x⟩, h1 x⟩,
          fun y => ⟨⟨q₁.1.2 y, q₂.1.2 y⟩, h2 y⟩⟩,
         fun x => Subtype.ext (Prod.ext (q₁.2 x) (q₂.2 x))⟩
      refine ⟨u, rfl, rfl, ?_⟩
      intro u' hu1 hu2
      apply Subtype.ext
      apply Prod.ext
      · funext x
        apply Subtype.ext
        exact Prod.ext
          (congrFun (congrArg (fun m => m.1.1) hu1) x)
          (congrFun (congrArg (fun m => m.1.1) hu2) x)
      · funext y
        apply Subtype.ext
        exact Prod.ext
          (congrFun (congrArg (fun m => m.1.2) hu1) y)
          (congrFun (congrArg (fun m => m.1.2) hu2) y)

/-! ## Section 3: Strict Double Fibration Reindexing (Question 2a) -/

private lemma fiberHom_ext {E B : DoubleCat} {F : StrictDoubleFunctor E B} {M : B.Obj1}
    {x y : FiberObj F M} {f g : FiberHom F x y} (h : f.hom = g.hom) : f = g := by
  cases f with
  | mk fh fo =>
    cases g with
    | mk gh go =>
      dsimp only at h
      subst h
      rfl

private lemma mor1Cast_eqRec {B : DoubleCat} {A₁ A₂ C₁ C₂ : B.Obj1}
    (hA : A₁ = A₂) (hC : C₁ = C₂) (θ : B.Mor1 A₁ C₁) :
    hA ▸ (hC ▸ θ) = mor1Cast hA hC θ := by
  subst hA; subst hC; rfl

private lemma mor1Cast_comp_id {B : DoubleCat} {A₁ A₂ C : B.Obj1} {N M : B.Obj1}
    (hA₁ : A₁ = N) (hA₂ : A₂ = N) (hC : C = M) (θ : B.Mor1 N M) :
    B.mor1Comp (mor1Cast hA₂.symm hC.symm θ) (mor1Cast hA₁.symm hA₂.symm (B.mor1Id N)) =
      mor1Cast hA₁.symm hC.symm θ := by
  subst hA₁; subst hA₂; subst hC
  dsimp only [mor1Cast]
  exact B.mor1_comp_id θ

private lemma mor1Cast_id_comp {B : DoubleCat} {A C₁ C₂ : B.Obj1} {N M : B.Obj1}
    (hA : A = N) (hC₁ : C₁ = M) (hC₂ : C₂ = M) (θ : B.Mor1 N M) :
    B.mor1Comp (mor1Cast hC₁.symm hC₂.symm (B.mor1Id M)) (mor1Cast hA.symm hC₁.symm θ) =
      mor1Cast hA.symm hC₂.symm θ := by
  subst hA; subst hC₁; subst hC₂
  dsimp only [mor1Cast]
  exact B.mor1_id_comp θ

private lemma mor1Cast_comp_mor1Cast {B : DoubleCat} {A C D : B.Obj1} {L N M : B.Obj1}
    (hA : A = L) (hC : C = N) (hD : D = M) (θ₂ : B.Mor1 N M) (θ₁ : B.Mor1 L N) :
    B.mor1Comp (mor1Cast hC.symm hD.symm θ₂) (mor1Cast hA.symm hC.symm θ₁) =
      mor1Cast hA.symm hD.symm (B.mor1Comp θ₂ θ₁) := by
  subst hA; subst hC; subst hD
  rfl

private lemma mor1Cast_id_refl {B : DoubleCat} {A N : B.Obj1} (h : A = N) :
    mor1Cast h.symm h.symm (B.mor1Id N) = B.mor1Id A := by
  subst h; rfl

private lemma reindexMap_comm {E B : DoubleCat} (F : StrictDoubleFibration E B)
    {N M : B.Obj1} (θ : B.Mor1 N M) {x y : FiberObj F.toStrictDoubleFunctor M}
    (f : FiberHom F.toStrictDoubleFunctor x y) :
    E.mor1Comp (F.lift1Mor (y.over.symm ▸ θ)) (reindexMap F θ f).hom =
      E.mor1Comp f.hom (F.lift1Mor (x.over.symm ▸ θ)) := by
  let θx : B.Mor1 N (F.F1 x.obj) := x.over.symm ▸ θ
  let θy : B.Mor1 N (F.F1 y.obj) := y.over.symm ▸ θ
  let α : B.Mor1 (F.F1 (F.lift1Obj θx)) (F.F1 (F.lift1Obj θy)) :=
    mor1Cast (F.lift1Over θx).symm (F.lift1Over θy).symm (B.mor1Id N)
  have hcomm : B.mor1Comp (F.F1Map (F.lift1Mor θy)) α =
      F.F1Map (E.mor1Comp f.hom (F.lift1Mor θx)) := by
    rw [F.F1_comp, F.lift1Map θy, F.lift1Map θx, f.over,
      mor1Cast_eqRec, mor1Cast_eqRec,
      mor1Cast_comp_id (F.lift1Over θx) (F.lift1Over θy) y.over θ,
      mor1Cast_id_comp (F.lift1Over θx) x.over y.over θ]
  exact (Classical.choose_spec (F.lift1Cart θy (E.mor1Comp f.hom (F.lift1Mor θx)) α hcomm)).2.1

private lemma reindexMap_id {E B : DoubleCat} (F : StrictDoubleFibration E B)
    {N M : B.Obj1} (θ : B.Mor1 N M) (x : FiberObj F.toStrictDoubleFunctor M) :
    reindexMap F θ (fiberId F.toStrictDoubleFunctor x) =
      fiberId F.toStrictDoubleFunctor (reindexObj F θ x) := by
  apply fiberHom_ext
  let θx : B.Mor1 N (F.F1 x.obj) := x.over.symm ▸ θ
  let α : B.Mor1 (F.F1 (F.lift1Obj θx)) (F.F1 (F.lift1Obj θx)) :=
    mor1Cast (F.lift1Over θx).symm (F.lift1Over θx).symm (B.mor1Id N)
  have hcomm : B.mor1Comp (F.F1Map (F.lift1Mor θx)) α =
      F.F1Map (E.mor1Comp (E.mor1Id x.obj) (F.lift1Mor θx)) := by
    rw [E.mor1_id_comp, F.lift1Map θx, mor1Cast_eqRec,
      mor1Cast_comp_id (F.lift1Over θx) (F.lift1Over θx) x.over θ]
  rcases F.lift1Cart θx (E.mor1Comp (E.mor1Id x.obj) (F.lift1Mor θx)) α hcomm with
    ⟨u, _, _, huniq⟩
  have h1 : (reindexMap F θ (fiberId F.toStrictDoubleFunctor x)).hom = u := by
    apply huniq
    · exact (reindexMap F θ (fiberId F.toStrictDoubleFunctor x)).over
    · exact reindexMap_comm F θ (fiberId F.toStrictDoubleFunctor x)
  have h2 : (fiberId F.toStrictDoubleFunctor (reindexObj F θ x)).hom = u := by
    apply huniq
    · exact (fiberId F.toStrictDoubleFunctor (reindexObj F θ x)).over
    · dsimp only [fiberId, reindexObj]
      rw [E.mor1_comp_id, E.mor1_id_comp]
  exact h1.trans h2.symm

private lemma reindexMap_comp {E B : DoubleCat} (F : StrictDoubleFibration E B)
    {N M : B.Obj1} (θ : B.Mor1 N M) {x y z : FiberObj F.toStrictDoubleFunctor M}
    (g : FiberHom F.toStrictDoubleFunctor y z) (f : FiberHom F.toStrictDoubleFunctor x y) :
    reindexMap F θ (fiberComp F.toStrictDoubleFunctor g f) =
      fiberComp F.toStrictDoubleFunctor (reindexMap F θ g) (reindexMap F θ f) := by
  apply fiberHom_ext
  let θx : B.Mor1 N (F.F1 x.obj) := x.over.symm ▸ θ
  let θz : B.Mor1 N (F.F1 z.obj) := z.over.symm ▸ θ
  let α : B.Mor1 (F.F1 (F.lift1Obj θx)) (F.F1 (F.lift1Obj θz)) :=
    mor1Cast (F.lift1Over θx).symm (F.lift1Over θz).symm (B.mor1Id N)
  have hcomm : B.mor1Comp (F.F1Map (F.lift1Mor θz)) α =
      F.F1Map (E.mor1Comp (E.mor1Comp g.hom f.hom) (F.lift1Mor θx)) := by
    have hgf : F.F1Map (E.mor1Comp g.hom f.hom) =
        mor1Cast x.over.symm z.over.symm (B.mor1Id M) :=
      (fiberComp F.toStrictDoubleFunctor g f).over
    rw [F.F1_comp, hgf, F.lift1Map θz, F.lift1Map θx, mor1Cast_eqRec, mor1Cast_eqRec,
      mor1Cast_comp_id (F.lift1Over θx) (F.lift1Over θz) z.over θ,
      mor1Cast_id_comp (F.lift1Over θx) x.over z.over θ]
  rcases F.lift1Cart θz (E.mor1Comp (E.mor1Comp g.hom f.hom) (F.lift1Mor θx)) α hcomm with
    ⟨u, _, _, huniq⟩
  have h1 : (reindexMap F θ (fiberComp F.toStrictDoubleFunctor g f)).hom = u := by
    apply huniq
    · exact (reindexMap F θ (fiberComp F.toStrictDoubleFunctor g f)).over
    · exact reindexMap_comm F θ (fiberComp F.toStrictDoubleFunctor g f)
  have h2 : (fiberComp F.toStrictDoubleFunctor (reindexMap F θ g) (reindexMap F θ f)).hom = u := by
    apply huniq
    · exact (fiberComp F.toStrictDoubleFunctor (reindexMap F θ g) (reindexMap F θ f)).over
    · dsimp only [fiberComp]
      have hg := reindexMap_comm F θ g
      have hf := reindexMap_comm F θ f
      exact
        ((E.mor1_assoc (F.lift1Mor θz) (reindexMap F θ g).hom (reindexMap F θ f).hom).symm.trans
        ((congrArg (fun m => E.mor1Comp m (reindexMap F θ f).hom) hg).trans
        ((E.mor1_assoc g.hom (F.lift1Mor (y.over.symm ▸ θ)) (reindexMap F θ f).hom).trans
        ((congrArg (E.mor1Comp g.hom) hf).trans
         (E.mor1_assoc g.hom f.hom (F.lift1Mor θx)).symm))))
  exact h1.trans h2.symm

private lemma isCartesian1_id {E B : DoubleCat} (F : StrictDoubleFunctor E B) (e : E.Obj1) :
    IsCartesian1 F (E.mor1Id e) := by
  intro d ψ α hcomm
  rw [F.F1_id, B.mor1_id_comp] at hcomm
  refine ⟨ψ, hcomm.symm, E.mor1_id_comp ψ, ?_⟩
  intro h' _ hcomp
  rw [E.mor1_id_comp] at hcomp
  exact hcomp

private lemma isCartesian1_comp {E B : DoubleCat} (F : StrictDoubleFunctor E B)
    {e₁ e₂ e₃ : E.Obj1} {φ₂ : E.Mor1 e₂ e₃} {φ₁ : E.Mor1 e₁ e₂}
    (h₂ : IsCartesian1 F φ₂) (h₁ : IsCartesian1 F φ₁) :
    IsCartesian1 F (E.mor1Comp φ₂ φ₁) := by
  intro d ψ α hcomm
  rw [F.F1_comp, B.mor1_assoc] at hcomm
  rcases h₂ ψ (B.mor1Comp (F.F1Map φ₁) α) hcomm with ⟨k, hkF, hkcomp, hkuniq⟩
  rcases h₁ k α hkF.symm with ⟨h, hhF, hhcomp, hhuniq⟩
  refine ⟨h, hhF, ?_, ?_⟩
  · rw [E.mor1_assoc, hhcomp, hkcomp]
  · intro h' hh'F hh'comp
    have hk' : E.mor1Comp φ₁ h' = k := by
      apply hkuniq
      · rw [F.F1_comp, hh'F]
      · rw [← E.mor1_assoc, hh'comp]
    exact hhuniq h' hh'F hk'

private lemma cartesian_iso {E B : DoubleCat} (F : StrictDoubleFunctor E B)
    {N M : B.Obj1} (θ : B.Mor1 N M) (x : FiberObj F M)
    {y₁ y₂ : FiberObj F N} (φ₁ : E.Mor1 y₁.obj x.obj) (φ₂ : E.Mor1 y₂.obj x.obj)
    (hF₁ : F.F1Map φ₁ = mor1Cast y₁.over.symm x.over.symm θ)
    (hF₂ : F.F1Map φ₂ = mor1Cast y₂.over.symm x.over.symm θ)
    (hc₁ : IsCartesian1 F φ₁) (hc₂ : IsCartesian1 F φ₂) :
    Nonempty (FiberIso F y₁ y₂) := by
  have h12 : B.mor1Comp (F.F1Map φ₂) (mor1Cast y₁.over.symm y₂.over.symm (B.mor1Id N)) =
      F.F1Map φ₁ := by
    rw [hF₂, hF₁, mor1Cast_comp_id y₁.over y₂.over x.over θ]
  have h21 : B.mor1Comp (F.F1Map φ₁) (mor1Cast y₂.over.symm y₁.over.symm (B.mor1Id N)) =
      F.F1Map φ₂ := by
    rw [hF₁, hF₂, mor1Cast_comp_id y₂.over y₁.over x.over θ]
  rcases hc₂ φ₁ (mor1Cast y₁.over.symm y₂.over.symm (B.mor1Id N)) h12 with
    ⟨f, hfF, hfcomp, _⟩
  rcases hc₁ φ₂ (mor1Cast y₂.over.symm y₁.over.symm (B.mor1Id N)) h21 with
    ⟨g, hgF, hgcomp, _⟩
  let toH : FiberHom F y₁ y₂ := ⟨f, hfF⟩
  let invH : FiberHom F y₂ y₁ := ⟨g, hgF⟩
  refine ⟨⟨toH, invH, ?_, ?_⟩⟩
  · apply fiberHom_ext
    have hself : B.mor1Comp (F.F1Map φ₁) (mor1Cast y₁.over.symm y₁.over.symm (B.mor1Id N)) =
        F.F1Map φ₁ := by
      rw [hF₁, mor1Cast_comp_id y₁.over y₁.over x.over θ]
    rcases hc₁ φ₁ (mor1Cast y₁.over.symm y₁.over.symm (B.mor1Id N)) hself with
      ⟨u, _, _, huniq⟩
    have ha : (fiberComp F invH toH).hom = u := by
      apply huniq
      · exact (fiberComp F invH toH).over
      · dsimp only [fiberComp, invH, toH]
        rw [← E.mor1_assoc, hgcomp, hfcomp]
    have hb : (fiberId F y₁).hom = u := by
      apply huniq
      · exact (fiberId F y₁).over
      · dsimp only [fiberId]
        exact E.mor1_comp_id φ₁
    exact ha.trans hb.symm
  · apply fiberHom_ext
    have hself : B.mor1Comp (F.F1Map φ₂) (mor1Cast y₂.over.symm y₂.over.symm (B.mor1Id N)) =
        F.F1Map φ₂ := by
      rw [hF₂, mor1Cast_comp_id y₂.over y₂.over x.over θ]
    rcases hc₂ φ₂ (mor1Cast y₂.over.symm y₂.over.symm (B.mor1Id N)) hself with
      ⟨u, _, _, huniq⟩
    have ha : (fiberComp F toH invH).hom = u := by
      apply huniq
      · exact (fiberComp F toH invH).over
      · dsimp only [fiberComp, toH, invH]
        rw [← E.mor1_assoc, hfcomp, hgcomp]
    have hb : (fiberId F y₂).hom = u := by
      apply huniq
      · exact (fiberId F y₂).over
      · dsimp only [fiberId]
        exact E.mor1_comp_id φ₂
    exact ha.trans hb.symm

private lemma reindex_id_iso {E B : DoubleCat} (F : StrictDoubleFibration E B)
    {M : B.Obj1} (x : FiberObj F.toStrictDoubleFunctor M) :
    Nonempty (FiberIso F.toStrictDoubleFunctor (reindexObj F (B.mor1Id M) x) x) := by
  let θ := B.mor1Id M
  let θx : B.Mor1 M (F.F1 x.obj) := x.over.symm ▸ θ
  refine cartesian_iso F.toStrictDoubleFunctor θ x (F.lift1Mor θx) (E.mor1Id x.obj) ?_ ?_
    (F.lift1Cart θx) (isCartesian1_id F.toStrictDoubleFunctor x.obj)
  · dsimp only [reindexObj]
    rw [F.lift1Map θx, mor1Cast_eqRec]
  · rw [F.F1_id, mor1Cast_id_refl x.over]

private lemma reindex_comp_iso {E B : DoubleCat} (F : StrictDoubleFibration E B)
    {L N M : B.Obj1} (θ₂ : B.Mor1 N M) (θ₁ : B.Mor1 L N)
    (x : FiberObj F.toStrictDoubleFunctor M) :
    Nonempty (FiberIso F.toStrictDoubleFunctor
      (reindexObj F (B.mor1Comp θ₂ θ₁) x)
      (reindexObj F θ₁ (reindexObj F θ₂ x))) := by
  let θx : B.Mor1 L (F.F1 x.obj) := x.over.symm ▸ B.mor1Comp θ₂ θ₁
  let θ₂x : B.Mor1 N (F.F1 x.obj) := x.over.symm ▸ θ₂
  let θ₁y : B.Mor1 L (F.F1 (F.lift1Obj θ₂x)) := (F.lift1Over θ₂x).symm ▸ θ₁
  refine cartesian_iso F.toStrictDoubleFunctor (B.mor1Comp θ₂ θ₁) x
    (F.lift1Mor θx) (E.mor1Comp (F.lift1Mor θ₂x) (F.lift1Mor θ₁y)) ?_ ?_
    (F.lift1Cart θx)
    (isCartesian1_comp F.toStrictDoubleFunctor (F.lift1Cart θ₂x) (F.lift1Cart θ₁y))
  · dsimp only [reindexObj]
    rw [F.lift1Map θx, mor1Cast_eqRec]
  · dsimp only [reindexObj]
    exact (F.F1_comp (F.lift1Mor θ₂x) (F.lift1Mor θ₁y)).trans (by
      rw [F.lift1Map θ₂x, F.lift1Map θ₁y, mor1Cast_eqRec, mor1Cast_eqRec]
      exact mor1Cast_comp_mor1Cast (F.lift1Over θ₁y) (F.lift1Over θ₂x) x.over θ₂ θ₁)

private lemma cartesian_lift_unique {E B : DoubleCat} (F : StrictDoubleFibration E B)
    {N M : B.Obj1} (θ : B.Mor1 N M) (x : FiberObj F.toStrictDoubleFunctor M)
    (e' : E.Obj1) (hover : F.F1 e' = N) (φ : E.Mor1 e' x.obj)
    (hF : F.F1Map φ = mor1Cast hover.symm x.over.symm θ)
    (hc : IsCartesian1 F.toStrictDoubleFunctor φ) :
    Nonempty (FiberIso F.toStrictDoubleFunctor ⟨e', hover⟩ (reindexObj F θ x)) := by
  let θx : B.Mor1 N (F.F1 x.obj) := x.over.symm ▸ θ
  refine cartesian_iso F.toStrictDoubleFunctor θ x φ (F.lift1Mor θx) hF ?_ hc (F.lift1Cart θx)
  dsimp only [reindexObj]
  rw [F.lift1Map θx, mor1Cast_eqRec]

/-! ## Section 4: Unification of Vertical Pullbacks and Codomain-Cartesian Squares (Question 2b) -/

private lemma isVertPullback_iff_isCodCartesian (B : DoubleCat) {N M X P : B.Obj1}
    (θ : B.Mor1 N M) (p : B.Mor1 X M) (π₁ : B.Mor1 P N) (π₂ : B.Mor1 P X) :
    IsVertPullback B θ p π₁ π₂ ↔ IsCodCartesian B θ p π₁ π₂ := by
  constructor
  · rintro ⟨hsq, hpb⟩
    refine ⟨hsq, ?_⟩
    intro K W r α ψ hcomm
    rw [B.mor1_assoc] at hcomm
    exact hpb (B.mor1Comp α r) ψ hcomm
  · rintro ⟨hsq, hcart⟩
    refine ⟨hsq, ?_⟩
    intro W q₁ q₂ hcomm
    have hcomm' : B.mor1Comp (B.mor1Comp θ (B.mor1Id N)) q₁ = B.mor1Comp p q₂ := by
      rw [B.mor1_comp_id]
      exact hcomm
    rcases hcart q₁ (B.mor1Id N) q₂ hcomm' with ⟨u, hu1, hu2, huniq⟩
    rw [B.mor1_id_comp] at hu1
    refine ⟨u, hu1, hu2, ?_⟩
    intro u' hu1' hu2'
    apply huniq u'
    · rw [B.mor1_id_comp]
      exact hu1'
    · exact hu2'

/-! ## Section 5: Role of Framed Bicategories (Question 2c) -/

private lemma isBoundaryCartesian_eqRec {B : DoubleCat} {N₁ N₂ M : B.Obj1}
    (h : N₁ = N₂) (θ : B.Mor1 N₁ M) (hc : IsBoundaryCartesian B θ) :
    IsBoundaryCartesian B (h ▸ θ) := by
  subst h
  exact hc

private lemma framed_fibration_lift {E B : DoubleCat} (F : StrictDoubleFibration E B)
    (fb : IsFramedBicategory B) (e : E.Obj1) {A' B' : B.Obj0}
    (f : B.Hom0 A' (B.src (F.F1 e))) (g : B.Hom0 B' (B.tgt (F.F1 e))) :
    ∃ (e' : E.Obj1) (φ : E.Mor1 e' e),
      F.F1 e' = fb.resObj (F.F1 e) f g ∧
      IsCartesian1 F.toStrictDoubleFunctor φ ∧
      IsBoundaryCartesian B (F.F1Map φ) ∧
      IsCartesian0 F.toStrictDoubleFunctor (E.mor1Src φ) ∧
      IsCartesian0 F.toStrictDoubleFunctor (E.mor1Tgt φ) := by
  let θ := fb.resCell (F.F1 e) f g
  refine ⟨F.lift1Obj θ, F.lift1Mor θ, F.lift1Over θ, F.lift1Cart θ, ?_,
    F.src_preserves_cart (F.lift1Mor θ) (F.lift1Cart θ),
    F.tgt_preserves_cart (F.lift1Mor θ) (F.lift1Cart θ)⟩
  rw [F.lift1Map θ]
  exact isBoundaryCartesian_eqRec (F.lift1Over θ).symm θ (fb.resCart (F.F1 e) f g)

/-! ## Section 6: Final Assembly -/

end OMA.P_mo_507738

open OMA.S_mo_507738 OMA.P_mo_507738 in
theorem OMA.solution : type_of% @OMA.S_mo_507738.main :=
  ⟨fun _ hb _ _ θ =>
      ⟨baseChangeMap_id hb θ, baseChangeMap_comp hb θ, postComp_adj_baseChange hb θ⟩,
   ⟨sqHasVertPullbacks⟩,
   fun F =>
      ⟨fun θ x => reindexMap_id F θ x,
       fun {_ _} θ {_ _ _} g f => reindexMap_comp F θ g f,
       fun x => reindex_id_iso F x,
       fun θ₂ θ₁ x => reindex_comp_iso F θ₂ θ₁ x,
       fun θ x e' hover φ hF hc => cartesian_lift_unique F θ x e' hover φ hF hc⟩,
   fun B _ _ _ _ θ p π₁ π₂ => isVertPullback_iff_isCodCartesian B θ p π₁ π₂,
   fun F fb e _ _ f g => framed_fibration_lift F fb e f g⟩
