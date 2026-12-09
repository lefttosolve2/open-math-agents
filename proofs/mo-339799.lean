import OMAStatements.S_mo_339799

namespace OMA.P_mo_339799

open OMA.S_mo_339799

/-! ### Helper Lemmas on Categories, Isomorphisms, Split Monomorphisms, and Pushouts -/

private theorem pairHom_ext {A B : PairObj} {f g : PairHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  have hf : _ = _ := funext h
  cases hf
  rfl

private theorem isIso_id {C : Cat} (A : C.Obj) : IsIso (C.id A) :=
  ⟨C.id A, C.id_comp _, C.id_comp _⟩

private theorem isIso_comp {C : Cat} {A B D : C.Obj} {g : C.Hom B D} {f : C.Hom A B}
    (hg : IsIso g) (hf : IsIso f) : IsIso (C.comp g f) := by
  rcases hg with ⟨gInv, hgL, hgR⟩
  rcases hf with ⟨fInv, hfL, hfR⟩
  refine ⟨C.comp fInv gInv, ?_, ?_⟩
  · rw [C.comp_assoc, ← C.comp_assoc gInv, hgL, C.id_comp, hfL]
  · rw [C.comp_assoc, ← C.comp_assoc f, hfR, C.id_comp, hgR]

private theorem isSplitMono_of_isIso {C : Cat} {A B : C.Obj} (f : C.Hom A B)
    (hf : IsIso f) : IsSplitMono f := by
  rcases hf with ⟨g, hgf, _⟩
  exact ⟨g, hgf⟩

private theorem isSplitMono_comp {C : Cat} {A B D : C.Obj} {g : C.Hom B D} {f : C.Hom A B}
    (hg : IsSplitMono g) (hf : IsSplitMono f) : IsSplitMono (C.comp g f) := by
  rcases hg with ⟨rg, hrg⟩
  rcases hf with ⟨rf, hrf⟩
  refine ⟨C.comp rf rg, ?_⟩
  rw [C.comp_assoc, ← C.comp_assoc rg, hrg, C.id_comp, hrf]

private theorem isSplitMono_fromZero {cat : PointedCat} (A : cat.Obj) :
    IsSplitMono (cat.fromZero A) := by
  refine ⟨cat.toZero A, ?_⟩
  have h1 : cat.comp (cat.toZero A) (cat.fromZero A) = cat.toZero cat.zero :=
    cat.toZero_uniq _
  have h2 : cat.id cat.zero = cat.toZero cat.zero :=
    cat.toZero_uniq _
  rw [h1, ← h2]

private theorem isSplitMono_pushout {C : Cat} {A B D P : C.Obj}
    {i : C.Hom A B} {f : C.Hom A D} {inl : C.Hom B P} {inr : C.Hom D P}
    (hpo : IsPushout i f inl inr) (hi : IsSplitMono i) : IsSplitMono inr := by
  rcases hi with ⟨r, hr⟩
  have hcomm : C.comp (C.comp f r) i = C.comp (C.id D) f := by
    rw [C.comp_assoc, hr, C.comp_id, C.id_comp]
  rcases hpo.2 (C.comp f r) (C.id D) hcomm with ⟨ρ, _, hρR, _⟩
  exact ⟨ρ, hρR⟩

private theorem gluing_isIso {C : Cat}
    {A B D A' B' D' P P' : C.Obj}
    {i : C.Hom A B} {f : C.Hom A D} {inl : C.Hom B P} {inr : C.Hom D P}
    {i' : C.Hom A' B'} {f' : C.Hom A' D'} {inl' : C.Hom B' P'} {inr' : C.Hom D' P'}
    (a : C.Hom A A') (b : C.Hom B B') (d : C.Hom D D') (p : C.Hom P P')
    (hpo : IsPushout i f inl inr) (hpo' : IsPushout i' f' inl' inr')
    (hbi : C.comp b i = C.comp i' a)
    (hdf : C.comp d f = C.comp f' a)
    (hpl : C.comp p inl = C.comp inl' b)
    (hpr : C.comp p inr = C.comp inr' d)
    (ha : IsIso a) (hb : IsIso b) (hd : IsIso d) : IsIso p := by
  rcases ha with ⟨aInv, haL, haR⟩
  rcases hb with ⟨bInv, hbL, hbR⟩
  rcases hd with ⟨dInv, hdL, hdR⟩
  have hbi' : C.comp bInv i' = C.comp i aInv := by
    calc
      C.comp bInv i' = C.comp bInv (C.comp i' (C.id A')) := by rw [C.comp_id]
      _ = C.comp bInv (C.comp i' (C.comp a aInv)) := by rw [haR]
      _ = C.comp bInv (C.comp (C.comp i' a) aInv) := by rw [C.comp_assoc]
      _ = C.comp bInv (C.comp (C.comp b i) aInv) := by rw [← hbi]
      _ = C.comp (C.comp (C.comp bInv b) i) aInv := by rw [C.comp_assoc, C.comp_assoc, C.comp_assoc]
      _ = C.comp i aInv := by rw [hbL, C.id_comp]
  have hdf' : C.comp dInv f' = C.comp f aInv := by
    calc
      C.comp dInv f' = C.comp dInv (C.comp f' (C.id A')) := by rw [C.comp_id]
      _ = C.comp dInv (C.comp f' (C.comp a aInv)) := by rw [haR]
      _ = C.comp dInv (C.comp (C.comp f' a) aInv) := by rw [C.comp_assoc]
      _ = C.comp dInv (C.comp (C.comp d f) aInv) := by rw [← hdf]
      _ = C.comp (C.comp (C.comp dInv d) f) aInv := by rw [C.comp_assoc, C.comp_assoc, C.comp_assoc]
      _ = C.comp f aInv := by rw [hdL, C.id_comp]
  have hcomm : C.comp (C.comp inl bInv) i' = C.comp (C.comp inr dInv) f' := by
    rw [C.comp_assoc, hbi', ← C.comp_assoc, hpo.1, C.comp_assoc, ← hdf', ← C.comp_assoc]
  rcases hpo'.2 (C.comp inl bInv) (C.comp inr dInv) hcomm with ⟨q, hql, hqr, _⟩
  refine ⟨q, ?_, ?_⟩
  · rcases hpo.2 inl inr hpo.1 with ⟨h, _, _, huniq⟩
    have hqp : C.comp q p = h := huniq (C.comp q p)
      (by rw [C.comp_assoc, hpl, ← C.comp_assoc, hql, C.comp_assoc, hbL, C.comp_id])
      (by rw [C.comp_assoc, hpr, ← C.comp_assoc, hqr, C.comp_assoc, hdL, C.comp_id])
    have hid : C.id P = h := huniq (C.id P) (C.id_comp inl) (C.id_comp inr)
    rw [hqp, ← hid]
  · rcases hpo'.2 inl' inr' hpo'.1 with ⟨h, _, _, huniq⟩
    have hpq : C.comp p q = h := huniq (C.comp p q)
      (by rw [C.comp_assoc, hql, ← C.comp_assoc, hpl, C.comp_assoc, hbR, C.comp_id])
      (by rw [C.comp_assoc, hqr, ← C.comp_assoc, hpr, C.comp_assoc, hdR, C.comp_id])
    have hid : C.id P' = h := huniq (C.id P') (C.id_comp inl') (C.id_comp inr')
    rw [hpq, ← hid]

private theorem pushout_unique_iso {C : Cat} {A B D P₁ P₂ : C.Obj}
    {i : C.Hom A B} {f : C.Hom A D}
    {inl₁ : C.Hom B P₁} {inr₁ : C.Hom D P₁}
    {inl₂ : C.Hom B P₂} {inr₂ : C.Hom D P₂}
    (hpo₁ : IsPushout i f inl₁ inr₁) (hpo₂ : IsPushout i f inl₂ inr₂) :
    ∃ e : C.Hom P₁ P₂, IsIso e := by
  rcases hpo₁.2 inl₂ inr₂ hpo₂.1 with ⟨e, hel, her, _⟩
  exact ⟨e, gluing_isIso (C.id A) (C.id B) (C.id D) e hpo₁ hpo₂
    (by rw [C.id_comp, C.comp_id]) (by rw [C.id_comp, C.comp_id])
    (by rw [hel, C.comp_id]) (by rw [her, C.comp_id])
    (isIso_id A) (isIso_id B) (isIso_id D)⟩

/-! ### Part (1) & (2): Exact Functor Pullback and Cofibration Monotonicity -/

private theorem exactFunctor_pullback {catC catD : PointedCat}
    (C : WaldCat catC) (D : WaldCat catD)
    (F : ExactFunctor C D) {M : Type} (mM : CommMon M)
    (χ : catD.Obj → M) (hχ : IsWaldAdditive D mM χ) :
    IsWaldAdditive C mM (fun A => χ (F.obj A)) := by
  rcases hχ with ⟨hχ0, hχw, hχa⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rcases F.map_zero_iso with ⟨e, he⟩
    rw [hχw e (D.weq_iso e he), hχ0]
  · intro A B w hw
    exact hχw (F.map w) (F.map_weq hw)
  · intro A B Q i q z hi hpo
    have hpoF := F.map_pushout hi hpo
    rcases F.map_zero_iso with ⟨e, eInv, heL, heR⟩
    let z' : catD.Hom catD.zero (F.obj Q) := catD.comp (F.map z) eInv
    have he_toZ : catD.comp e (F.map (catC.toZero A)) = catD.toZero (F.obj A) :=
      catD.toZero_uniq _
    have hpo' : IsPushout (F.map i) (catD.toZero (F.obj A)) (F.map q) z' := by
      refine ⟨?_, ?_⟩
      · calc
          catD.comp (F.map q) (F.map i)
              = catD.comp (F.map z) (F.map (catC.toZero A)) := hpoF.1
          _ = catD.comp (F.map z) (catD.comp (catD.id _) (F.map (catC.toZero A))) := by
                rw [catD.id_comp]
          _ = catD.comp (F.map z) (catD.comp (catD.comp eInv e) (F.map (catC.toZero A))) := by
                rw [heL]
          _ = catD.comp (catD.comp (F.map z) eInv) (catD.comp e (F.map (catC.toZero A))) := by
                rw [catD.comp_assoc, catD.comp_assoc]
          _ = catD.comp z' (catD.toZero (F.obj A)) := by rw [he_toZ]
      · intro Z u v huv
        have huv' : catD.comp u (F.map i) =
            catD.comp (catD.comp v e) (F.map (catC.toZero A)) := by
          rw [catD.comp_assoc, he_toZ, huv]
        rcases hpoF.2 u (catD.comp v e) huv' with ⟨h, hq, hz, huniq⟩
        refine ⟨h, hq, ?_, ?_⟩
        · show catD.comp h (catD.comp (F.map z) eInv) = v
          rw [← catD.comp_assoc, hz, catD.comp_assoc, heR, catD.comp_id]
        · intro h' h'q h'z
          apply huniq h' h'q
          calc
            catD.comp h' (F.map z)
                = catD.comp (catD.comp h' (F.map z)) (catD.id _) := by rw [catD.comp_id]
            _ = catD.comp (catD.comp h' (F.map z)) (catD.comp eInv e) := by rw [heL]
            _ = catD.comp (catD.comp h' (catD.comp (F.map z) eInv)) e := by
                  rw [catD.comp_assoc h' (F.map z) (catD.comp eInv e),
                      ← catD.comp_assoc (F.map z) eInv e,
                      ← catD.comp_assoc h' (catD.comp (F.map z) eInv) e]
            _ = catD.comp v e := by rw [h'z]
    exact hχa (F.map i) (F.map q) z' (F.map_cof hi) hpo'

private theorem cof_monotonicity {cat : PointedCat} (W₁ W₂ : WaldCat cat)
    (hcof : ∀ {A B : cat.Obj} (f : cat.Hom A B), W₁.cof f → W₂.cof f)
    (hweq : ∀ {A B : cat.Obj} (f : cat.Hom A B), W₁.weq f → W₂.weq f) :
    ∃ F : ExactFunctor W₁ W₂,
      (∀ A : cat.Obj, F.obj A = A) ∧
      ∀ {M : Type} (mM : CommMon M) (χ : cat.Obj → M),
        IsWaldAdditive W₂ mM χ → IsWaldAdditive W₁ mM χ := by
  let F : ExactFunctor W₁ W₂ :=
    { obj := fun A => A
      map := fun f => f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map_zero_iso := ⟨cat.id cat.zero, isIso_id cat.zero⟩
      map_cof := fun hf => hcof _ hf
      map_weq := fun hw => hweq _ hw
      map_pushout := fun _ hpo => hpo }
  exact ⟨F, fun _ => rfl, fun mM χ hχ => exactFunctor_pullback W₁ W₂ F mM χ hχ⟩

/-! ### Part (3): Explicit Constructive Pushouts in `PairSet_*` -/

private inductive PoRel {A B D : PairObj} (i : PairHom A B) (f : PairHom A D) :
    (B.X ⊕ D.X) → (B.X ⊕ D.X) → Prop
  | glue (a : A.X) : PoRel i f (Sum.inl (i.toFun a)) (Sum.inr (f.toFun a))

private def pairPushoutObj {A B D : PairObj} (i : PairHom A B) (f : PairHom A D) : PairObj where
  X := Quot (PoRel i f)
  pt := Quot.mk (PoRel i f) (Sum.inr D.pt)
  sub := fun q =>
    (∃ b : B.X, B.sub b ∧ Quot.mk (PoRel i f) (Sum.inl b) = q) ∨
    (∃ d : D.X, D.sub d ∧ Quot.mk (PoRel i f) (Sum.inr d) = q)
  sub_pt := Or.inr ⟨D.pt, D.sub_pt, rfl⟩

private def pairPushoutInl {A B D : PairObj} (i : PairHom A B) (f : PairHom A D) :
    PairHom B (pairPushoutObj i f) where
  toFun := fun b => Quot.mk (PoRel i f) (Sum.inl b)
  map_pt := by
    have h1 : i.toFun A.pt = B.pt := i.map_pt
    have h2 : f.toFun A.pt = D.pt := f.map_pt
    rw [← h1]
    have hq : Quot.mk (PoRel i f) (Sum.inl (i.toFun A.pt)) =
        Quot.mk (PoRel i f) (Sum.inr (f.toFun A.pt)) :=
      Quot.sound (PoRel.glue A.pt)
    rw [hq, h2]
    rfl
  map_sub := fun b hb => Or.inl ⟨b, hb, rfl⟩

private def pairPushoutInr {A B D : PairObj} (i : PairHom A B) (f : PairHom A D) :
    PairHom D (pairPushoutObj i f) where
  toFun := fun d => Quot.mk (PoRel i f) (Sum.inr d)
  map_pt := rfl
  map_sub := fun d hd => Or.inr ⟨d, hd, rfl⟩

private theorem pairPushout_isPushout {A B D : PairObj}
    (i : PairHom A B) (f : PairHom A D) :
    IsPushout (C := pairPointedCat.toCat) i f (pairPushoutInl i f) (pairPushoutInr i f) := by
  refine ⟨?_, ?_⟩
  · apply pairHom_ext
    intro a
    exact Quot.sound (PoRel.glue a)
  · intro Z u v hcomm
    have hrel : ∀ x y, PoRel i f x y → Sum.elim u.toFun v.toFun x = Sum.elim u.toFun v.toFun y := by
      intro x y h
      cases h with
      | glue a => exact congrArg (fun g : PairHom A Z => g.toFun a) hcomm
    let hFun : Quot (PoRel i f) → Z.X := Quot.lift (Sum.elim u.toFun v.toFun) hrel
    let h : PairHom (pairPushoutObj i f) Z :=
      { toFun := hFun
        map_pt := v.map_pt
        map_sub := by
          intro q hq
          rcases hq with ⟨b, hb, hbq⟩ | ⟨d, hd, hdq⟩
          · rw [← hbq]; exact u.map_sub b hb
          · rw [← hdq]; exact v.map_sub d hd }
    refine ⟨h, pairHom_ext (fun _ => rfl), pairHom_ext (fun _ => rfl), ?_⟩
    intro h' h'l h'r
    apply pairHom_ext
    intro q
    refine Quot.ind (β := fun q => h'.toFun q = h.toFun q) (fun s => ?_) q
    cases s with
    | inl b => exact congrArg (fun g : PairHom B Z => g.toFun b) h'l
    | inr d => exact congrArg (fun g : PairHom D Z => g.toFun d) h'r

private def poPred {A B D : PairObj} (i : PairHom A B) (f : PairHom A D) (d₀ : D.X) :
    (B.X ⊕ D.X) → Prop
  | Sum.inl b => ∃ a : A.X, i.toFun a = b ∧ f.toFun a = d₀
  | Sum.inr d => d = d₀

private theorem poPred_respect {A B D : PairObj} {i : PairHom A B} (f : PairHom A D)
    (hi : Function.Injective i.toFun) (d₀ : D.X) :
    ∀ x y, PoRel i f x y → poPred i f d₀ x = poPred i f d₀ y := by
  intro x y h
  cases h with
  | glue a =>
    apply propext
    constructor
    · rintro ⟨a', ha', hf'⟩
      rw [← hi ha']
      exact hf'
    · intro hf
      exact ⟨a, rfl, hf⟩

private theorem pairPushout_inr_inj {A B D : PairObj} {i : PairHom A B} (f : PairHom A D)
    (hi : Function.Injective i.toFun) :
    Function.Injective (pairPushoutInr i f).toFun := by
  intro d₁ d₂ hEq
  let P : Quot (PoRel i f) → Prop := Quot.lift (poPred i f d₂) (poPred_respect f hi d₂)
  have hP : P (Quot.mk (PoRel i f) (Sum.inr d₁)) = P (Quot.mk (PoRel i f) (Sum.inr d₂)) :=
    congrArg P hEq
  exact hP.mpr rfl

private theorem pairPushout_inl_eq_inr {A B D : PairObj} {i : PairHom A B} (f : PairHom A D)
    (hi : Function.Injective i.toFun) {b : B.X} {d₀ : D.X}
    (hEq : Quot.mk (PoRel i f) (Sum.inl b) = Quot.mk (PoRel i f) (Sum.inr d₀)) :
    ∃ a : A.X, i.toFun a = b ∧ f.toFun a = d₀ := by
  let P : Quot (PoRel i f) → Prop := Quot.lift (poPred i f d₀) (poPred_respect f hi d₀)
  have hP : P (Quot.mk (PoRel i f) (Sum.inl b)) = P (Quot.mk (PoRel i f) (Sum.inr d₀)) :=
    congrArg P hEq
  exact hP.mpr rfl

/-! ### Two Distinct Waldhausen Structures on `(pairPointedCat, IsIso)` -/

private def waldSplit : WaldCat pairPointedCat where
  cof := IsSplitMono
  weq := IsIso
  cof_iso := fun f hf => isSplitMono_of_isIso f hf
  cof_fromZero := fun A => isSplitMono_fromZero A
  cof_comp := fun hg hf => isSplitMono_comp hg hf
  cof_pushout := fun i f hi =>
    ⟨pairPushoutObj i f, pairPushoutInl i f, pairPushoutInr i f,
     pairPushout_isPushout i f, isSplitMono_pushout (pairPushout_isPushout i f) hi⟩
  weq_iso := fun _ h => h
  weq_comp := fun hg hf => isIso_comp hg hf
  gluing := fun a b d p _ _ hpo hpo' hbi hdf hpl hpr ha hb hd =>
    gluing_isIso a b d p hpo hpo' hbi hdf hpl hpr ha hb hd

private def waldMono : WaldCat pairPointedCat where
  cof := fun f => Function.Injective f.toFun
  weq := IsIso
  cof_iso := by
    intro A B f ⟨g, hgf, _⟩ x y hxy
    have hx := congrArg (fun k : PairHom A A => k.toFun x) hgf
    have hy := congrArg (fun k : PairHom A A => k.toFun y) hgf
    exact hx.symm.trans ((congrArg g.toFun hxy).trans hy)
  cof_fromZero := fun _ ⟨⟩ ⟨⟩ _ => rfl
  cof_comp := fun hg hf => hg.comp hf
  cof_pushout := fun i f hi =>
    ⟨pairPushoutObj i f, pairPushoutInl i f, pairPushoutInr i f,
     pairPushout_isPushout i f, pairPushout_inr_inj f hi⟩
  weq_iso := fun _ h => h
  weq_comp := fun hg hf => isIso_comp hg hf
  gluing := fun a b d p _ _ hpo hpo' hbi hdf hpl hpr ha hb hd =>
    gluing_isIso a b d p hpo hpo' hbi hdf hpl hpr ha hb hd

/-! ### Separation Witnesses (`monoPS` and `noExtraA`) -/

private theorem monoPS_inj : Function.Injective monoPS.toFun :=
  fun _ _ h => h

private theorem monoPS_not_split : ¬ IsSplitMono monoPS := by
  rintro ⟨r, hr⟩
  have ht : r.toFun true = true :=
    congrArg (fun g : PairHom objP objP => g.toFun true) hr
  have hsub : objP.sub (r.toFun true) := r.map_sub true trivial
  rw [ht] at hsub
  exact Bool.noConfusion hsub

private theorem noExtraA_iso_inv {A B : PairObj} (w : PairHom A B)
    (hw : IsIso (C := pairPointedCat.toCat) w) :
    noExtraA A = noExtraA B := by
  rcases hw with ⟨wInv, hwL, hwR⟩
  apply propext
  constructor
  · intro hA y hy
    have hsub : A.sub (wInv.toFun y) := wInv.map_sub y hy
    have hpt : wInv.toFun y = A.pt := hA (wInv.toFun y) hsub
    have hy' : w.toFun (wInv.toFun y) = y :=
      congrArg (fun g : PairHom B B => g.toFun y) hwR
    rw [← hy', hpt, w.map_pt]
  · intro hB x hx
    have hsub : B.sub (w.toFun x) := w.map_sub x hx
    have hpt : w.toFun x = B.pt := hB (w.toFun x) hsub
    have hx' : wInv.toFun (w.toFun x) = x :=
      congrArg (fun g : PairHom A A => g.toFun x) hwL
    rw [← hx', hpt, wInv.map_pt]

private theorem noExtraA_waldSplit : IsWaldAdditive waldSplit propAndMon noExtraA := by
  refine ⟨?_, ?_, ?_⟩
  · exact propext ⟨fun _ => trivial, fun _ ⟨⟩ _ => rfl⟩
  · intro A B w hw
    exact noExtraA_iso_inv w hw
  · intro A B Q i q z hi hpo
    rcases hi with ⟨r, hr⟩
    have hi_inj : Function.Injective i.toFun := by
      intro x y hxy
      have hx := congrArg (fun k : PairHom A A => k.toFun x) hr
      have hy := congrArg (fun k : PairHom A A => k.toFun y) hr
      exact hx.symm.trans ((congrArg r.toFun hxy).trans hy)
    let Q₀ := pairPushoutObj i (pairPointedCat.toZero A)
    have hpo₀ := pairPushout_isPushout i (pairPointedCat.toZero A)
    rcases pushout_unique_iso hpo₀ hpo with ⟨e, he⟩
    rw [← noExtraA_iso_inv e he]
    apply propext
    constructor
    · intro hB
      refine ⟨?_, ?_⟩
      · intro a ha
        have hba : i.toFun a = B.pt := hB (i.toFun a) (i.map_sub a ha)
        have hba' : i.toFun a = i.toFun A.pt := hba.trans i.map_pt.symm
        exact hi_inj hba'
      · intro x hx
        rcases hx with ⟨b, hb, hbx⟩ | ⟨d, _, hdx⟩
        · rw [← hbx, hB b hb]
          exact (pairPushoutInl i (pairPointedCat.toZero A)).map_pt
        · rw [← hdx]
          cases d
          rfl
    · rintro ⟨hA, hQ⟩ b hb
      have hqb : Q₀.sub (Quot.mk (PoRel i (pairPointedCat.toZero A)) (Sum.inl b)) :=
        Or.inl ⟨b, hb, rfl⟩
      have heq : Quot.mk (PoRel i (pairPointedCat.toZero A)) (Sum.inl b) =
          Quot.mk (PoRel i (pairPointedCat.toZero A)) (Sum.inr ()) :=
        hQ _ hqb
      rcases pairPushout_inl_eq_inr (pairPointedCat.toZero A) hi_inj heq with ⟨a, ha, _⟩
      have hra : r.toFun b = a := by
        rw [← ha]
        exact congrArg (fun k : PairHom A A => k.toFun a) hr
      have hsubA : A.sub a := by
        rw [← hra]
        exact r.map_sub b hb
      have hapt : a = A.pt := hA a hsubA
      rw [← ha, hapt, i.map_pt]

private theorem monoPS_cofiber_isZero :
    IsPushout (C := pairPointedCat.toCat)
      monoPS (pairPointedCat.toZero objP)
      (pairPointedCat.toZero objS) (pairPointedCat.id pairPointedCat.zero) := by
  refine ⟨pairPointedCat.toZero_uniq _, ?_⟩
  intro Z u v hcomm
  refine ⟨v, ?_, pairPointedCat.comp_id v, ?_⟩
  · apply pairHom_ext
    intro b
    have hb := congrArg (fun g : PairHom objP Z => g.toFun b) hcomm
    exact hb.symm
  · intro h' _ h'r
    rw [← pairPointedCat.comp_id h', h'r]

private theorem noExtraA_not_waldMono : ¬ IsWaldAdditive waldMono propAndMon noExtraA := by
  intro h
  have hadd := h.2.2 monoPS (pairPointedCat.toZero objS)
    (pairPointedCat.id pairPointedCat.zero) monoPS_inj monoPS_cofiber_isZero
  have hP : noExtraA objP := fun _ hb => hb
  have h0 : noExtraA pairPointedCat.zero := fun ⟨⟩ _ => rfl
  have hS : noExtraA objS := hadd.mpr ⟨hP, h0⟩
  exact Bool.noConfusion (hS true trivial)

end OMA.P_mo_339799

/-! ### Final Solution Binding -/

theorem OMA.solution : type_of% @OMA.S_mo_339799.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro catC catD C D F M mM χ hχ
    exact OMA.P_mo_339799.exactFunctor_pullback C D F mM χ hχ
  · intro cat W₁ W₂ hcof hweq
    exact OMA.P_mo_339799.cof_monotonicity W₁ W₂ hcof hweq
  · exact ⟨OMA.P_mo_339799.waldSplit, OMA.P_mo_339799.waldMono,
      fun _ => Iff.rfl,
      fun _ => Iff.rfl,
      fun _ => Iff.rfl,
      fun _ => Iff.rfl,
      ⟨OMA.P_mo_339799.monoPS_inj, OMA.P_mo_339799.monoPS_not_split⟩,
      OMA.P_mo_339799.noExtraA_waldSplit,
      OMA.P_mo_339799.noExtraA_not_waldMono⟩
