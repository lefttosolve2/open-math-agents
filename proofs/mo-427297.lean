import OMAStatements.S_mo_427297

namespace OMA.P_mo_427297

open OMA.S_mo_427297

/-! ## Section 1: Extensionality and Yoneda Equivalence -/

private lemma polyHom_ext {P Q : Poly} {f g : PolyHom P Q}
    (hp : f.onPos = g.onPos)
    (hd : ∀ (i : P.Pos) (d : Q.Dir (f.onPos i)),
      f.onDir i d = g.onDir i (congrFun hp i ▸ d)) :
    f = g := by
  cases f with
  | mk fp fd =>
    cases g with
    | mk gp gd =>
      dsimp only at hp hd
      subst hp
      congr 1
      funext i d
      exact hd i d

private lemma polyNatTrans_ext {P Q : Poly} {α β : PolyNatTrans P Q}
    (h : ∀ (X : Type) (x : eval P X), α.app X x = β.app X x) :
    α = β := by
  cases α with
  | mk fa na =>
    cases β with
    | mk fb nb =>
      have hfun : fa = fb := by
        funext X x
        exact h X x
      subst hfun
      rfl

private lemma natToPolyHom_polyHomToNat {P Q : Poly} (f : PolyHom P Q) :
    natToPolyHom (polyHomToNat f) = f := by
  cases f
  rfl

private lemma polyHomToNat_natToPolyHom {P Q : Poly} (α : PolyNatTrans P Q) :
    polyHomToNat (natToPolyHom α) = α := by
  apply polyNatTrans_ext
  intro X x
  rcases x with ⟨i, g⟩
  have hnat := α.naturality g ⟨i, fun d => d⟩
  exact hnat.symm

private lemma eval_punit_bijective (P : Poly) :
    Function.Bijective (fun x : eval P PUnit => (x.1 : ev1 P)) := by
  constructor
  · rintro ⟨i, g₁⟩ ⟨j, g₂⟩ hij
    dsimp only at hij
    subst hij
    congr 1
    funext d
    cases g₁ d
    cases g₂ d
    rfl
  · intro i
    exact ⟨⟨i, fun _ => PUnit.unit⟩, rfl⟩

/-! ## Section 2: Adjoint Quadruple `lin ⊣ ev1 ⊣ constPoly ⊣ ev0` -/

private lemma adjLinEv1_left (A : Type) (P : Poly) (f : PolyHom (lin A) P) :
    adjLinEv1Inv (adjLinEv1To f) = f :=
  polyHom_ext rfl (fun a d => by cases f.onDir a d; rfl)

private lemma adjLinEv1_right (A : Type) (P : Poly) (g : A → ev1 P) :
    adjLinEv1To (adjLinEv1Inv g) = g :=
  rfl

private lemma adjLinEv1_natural {A B : Type} {P Q : Poly}
    (h : B → A) (k : PolyHom P Q) (f : PolyHom (lin A) P) :
    adjLinEv1To (polyComp k (polyComp f (linMap h))) =
      fun b => ev1Map k (adjLinEv1To f (h b)) :=
  rfl

private lemma adjEv1Const_left (P : Poly) (A : Type) (f : PolyHom P (constPoly A)) :
    adjEv1ConstInv (adjEv1ConstTo f) = f :=
  polyHom_ext rfl (fun _ d => PEmpty.elim d)

private lemma adjEv1Const_right (P : Poly) (A : Type) (g : ev1 P → A) :
    adjEv1ConstTo (adjEv1ConstInv g) = g :=
  rfl

private lemma adjEv1Const_natural {P Q : Poly} {A B : Type}
    (k : PolyHom Q P) (h : A → B) (f : PolyHom P (constPoly A)) :
    adjEv1ConstTo (polyComp (constPolyMap h) (polyComp f k)) =
      fun q => h (adjEv1ConstTo f (ev1Map k q)) :=
  rfl

private lemma adjConstEv0_left (A : Type) (P : Poly) (f : PolyHom (constPoly A) P) :
    adjConstEv0Inv (adjConstEv0To f) = f := by
  cases f
  rfl

private lemma adjConstEv0_right (A : Type) (P : Poly) (g : A → ev0 P) :
    adjConstEv0To (adjConstEv0Inv g) = g :=
  rfl

private lemma adjConstEv0_natural {A B : Type} {P Q : Poly}
    (h : B → A) (k : PolyHom P Q) (f : PolyHom (constPoly A) P) :
    adjConstEv0To (polyComp k (polyComp f (constPolyMap h))) =
      fun b => ev0Map k (adjConstEv0To f (h b)) := by
  funext b
  exact Sigma.ext rfl (heq_of_eq (funext fun d =>
    PEmpty.elim (f.onDir (h b) (k.onDir (f.onPos (h b)) d))))

/-! ## Section 3: Full Faithfulness, Exactness, and Dual Nullstellensatz -/

private lemma linMap_bijective (A B : Type) :
    Function.Bijective (linMap (A := A) (B := B)) := by
  constructor
  · intro f g hfg
    exact congrArg PolyHom.onPos hfg
  · intro φ
    refine ⟨φ.onPos, polyHom_ext rfl (fun a u => by cases φ.onDir a u; rfl)⟩

private lemma constPolyMap_bijective (A B : Type) :
    Function.Bijective (constPolyMap (A := A) (B := B)) := by
  constructor
  · intro f g hfg
    exact congrArg PolyHom.onPos hfg
  · intro φ
    exact ⟨φ.onPos, polyHom_ext rfl (fun _ e => PEmpty.elim e)⟩

private lemma ev0_zeroPoly_isEmpty : IsEmpty (ev0 zeroPoly) :=
  ⟨fun ⟨e, _⟩ => PEmpty.elim e⟩

private lemma ev0_sumPoly_equiv (P Q : Poly) :
    ∃ (toSum : ev0 (sumPoly P Q) → ev0 P ⊕ ev0 Q)
      (fromSum : ev0 P ⊕ ev0 Q → ev0 (sumPoly P Q)),
      (∀ x, fromSum (toSum x) = x) ∧ (∀ y, toSum (fromSum y) = y) := by
  refine ⟨fun x => match x with
    | ⟨Sum.inl i, g⟩ => Sum.inl ⟨i, g⟩
    | ⟨Sum.inr j, g⟩ => Sum.inr ⟨j, g⟩,
    fun y => match y with
    | Sum.inl ⟨i, g⟩ => ⟨Sum.inl i, g⟩
    | Sum.inr ⟨j, g⟩ => ⟨Sum.inr j, g⟩,
    ?_, ?_⟩
  · rintro ⟨i | j, g⟩ <;> rfl
  · rintro (⟨i, g⟩ | ⟨j, g⟩) <;> rfl

private lemma ev0_lin_isEmpty (A : Type) : IsEmpty (ev0 (lin A)) :=
  ⟨fun ⟨_, g⟩ => PEmpty.elim (g PUnit.unit)⟩

private lemma ev0ToEv1_injective (P : Poly) : Function.Injective (ev0ToEv1 P) := by
  rintro ⟨i, g₁⟩ ⟨j, g₂⟩ hij
  dsimp only [ev0ToEv1] at hij
  subst hij
  congr 1
  funext d
  exact PEmpty.elim (g₁ d)

private lemma ev0ToEv1_constPoly_bijective (A : Type) :
    Function.Bijective (ev0ToEv1 (constPoly A)) :=
  ⟨ev0ToEv1_injective (constPoly A), fun a => ⟨⟨a, PEmpty.elim⟩, rfl⟩⟩

private lemma ev0ToEv1_bijective_iff (P : Poly) :
    Function.Bijective (ev0ToEv1 P) ↔ ∀ i : P.Pos, IsEmpty (P.Dir i) := by
  constructor
  · intro hbij i
    obtain ⟨⟨i', g⟩, hi⟩ := hbij.2 i
    dsimp only [ev0ToEv1] at hi
    subst hi
    exact ⟨fun d => PEmpty.elim (g d)⟩
  · intro hemp
    exact ⟨ev0ToEv1_injective P, fun i => ⟨⟨i, fun d => False.elim ((hemp i).false d)⟩, rfl⟩⟩

/-! ## Section 4: Induced Modalities `L ⊣ R ⊣ S`, Fixed Points, and Decomposition -/

private lemma modL_adj_modR (P Q : Poly) :
    ∃ (toLR : PolyHom (modL P) Q → PolyHom P (modR Q))
      (invLR : PolyHom P (modR Q) → PolyHom (modL P) Q),
      (∀ f, invLR (toLR f) = f) ∧ (∀ g, toLR (invLR g) = g) :=
  ⟨fun f => adjEv1ConstInv (adjLinEv1To f),
   fun g => adjLinEv1Inv (adjEv1ConstTo g),
   fun f => adjLinEv1_left (ev1 P) Q f,
   fun g => adjEv1Const_left P (ev1 Q) g⟩

private lemma modR_adj_modS (P Q : Poly) :
    ∃ (toRS : PolyHom (modR P) Q → PolyHom P (modS Q))
      (invRS : PolyHom P (modS Q) → PolyHom (modR P) Q),
      (∀ f, invRS (toRS f) = f) ∧ (∀ g, toRS (invRS g) = g) :=
  ⟨fun f => adjEv1ConstInv (adjConstEv0To f),
   fun g => adjConstEv0Inv (adjEv1ConstTo g),
   fun f => adjConstEv0_left (ev1 P) Q f,
   fun g => adjEv1Const_left P (ev0 Q) g⟩

private lemma mod_idempotent (P : Poly) :
    Nonempty (PolyIso (modL (modL P)) (modL P)) ∧
    Nonempty (PolyIso (modR (modR P)) (modR P)) ∧
    Nonempty (PolyIso (modS (modS P)) (modS P)) := by
  refine ⟨⟨⟨polyId _, polyId _, rfl, rfl⟩⟩, ⟨⟨polyId _, polyId _, rfl, rfl⟩⟩, ?_⟩
  refine ⟨⟨⟨fun x => x.1, fun _ => PEmpty.elim⟩,
    ⟨fun x => ⟨x, PEmpty.elim⟩, fun _ => PEmpty.elim⟩, ?_, ?_⟩⟩
  · refine polyHom_ext ?_ (fun _ e => PEmpty.elim e)
    funext x
    rcases x with ⟨a, g⟩
    exact Sigma.ext rfl (heq_of_eq (funext fun e => PEmpty.elim e))
  · exact polyHom_ext rfl (fun _ e => PEmpty.elim e)

private lemma modL_modal_iff (P : Poly) :
    Nonempty (PolyIso (modL P) P) ↔ ∀ i : P.Pos, ∃ d₀ : P.Dir i, ∀ d : P.Dir i, d = d₀ := by
  constructor
  · rintro ⟨e⟩ i
    have hpos : e.toHom.onPos (e.invHom.onPos i) = i :=
      congrFun (congrArg PolyHom.onPos e.to_inv) i
    refine ⟨e.invHom.onDir i PUnit.unit, fun d => ?_⟩
    have hdir : e.invHom.onDir i (e.toHom.onDir (e.invHom.onPos i) (hpos.symm ▸ d)) = d := by
      have h1 : ∀ (φ : PolyHom P P) (hφ : φ = polyId P)
          (hp : φ.onPos i = i) (d' : P.Dir i),
          φ.onDir i (hp.symm ▸ d') = d' := by
        intro φ hφ hp d'
        subst hφ
        rfl
      exact h1 (polyComp e.toHom e.invHom) e.to_inv hpos d
    have hu : e.toHom.onDir (e.invHom.onPos i) (hpos.symm ▸ d) = PUnit.unit := by
      cases e.toHom.onDir (e.invHom.onPos i) (hpos.symm ▸ d)
      rfl
    rw [hu] at hdir
    exact hdir.symm
  · intro h
    let d0 : ∀ i : P.Pos, P.Dir i := fun i => Classical.choose (h i)
    have hd0 : ∀ (i : P.Pos) (d : P.Dir i), d = d0 i := fun i => Classical.choose_spec (h i)
    refine ⟨⟨⟨fun i => i, fun _ _ => PUnit.unit⟩, ⟨fun i => i, fun i _ => d0 i⟩, ?_, ?_⟩⟩
    · exact polyHom_ext rfl (fun _ u => by cases u; rfl)
    · exact polyHom_ext rfl (fun i d => (hd0 i d).symm)

private lemma modR_modal_iff (P : Poly) :
    Nonempty (PolyIso P (modR P)) ↔ ∀ i : P.Pos, IsEmpty (P.Dir i) := by
  constructor
  · rintro ⟨e⟩ i
    have hpos : e.invHom.onPos (e.toHom.onPos i) = i :=
      congrFun (congrArg PolyHom.onPos e.inv_to) i
    exact ⟨fun d => PEmpty.elim (e.invHom.onDir (e.toHom.onPos i) (hpos.symm ▸ d))⟩
  · intro hemp
    refine ⟨⟨⟨fun i => i, fun _ => PEmpty.elim⟩,
      ⟨fun i => i, fun i d => False.elim ((hemp i).false d)⟩, ?_, ?_⟩⟩
    · exact polyHom_ext rfl (fun i d => False.elim ((hemp i).false d))
    · exact polyHom_ext rfl (fun _ e => PEmpty.elim e)

private lemma modS_modal_iff (P : Poly) :
    Nonempty (PolyIso (modS P) P) ↔ ∀ i : P.Pos, IsEmpty (P.Dir i) := by
  constructor
  · rintro ⟨e⟩ i
    have hpos : e.toHom.onPos (e.invHom.onPos i) = i :=
      congrFun (congrArg PolyHom.onPos e.to_inv) i
    exact ⟨fun d => PEmpty.elim (e.toHom.onDir (e.invHom.onPos i) (hpos.symm ▸ d))⟩
  · intro hemp
    refine ⟨⟨⟨fun x => x.1, fun x d => x.2 d⟩,
      ⟨fun i => ⟨i, fun d => False.elim ((hemp i).false d)⟩, fun _ => PEmpty.elim⟩, ?_, ?_⟩⟩
    · refine polyHom_ext ?_ (fun _ e => PEmpty.elim e)
      funext x
      rcases x with ⟨i, g⟩
      exact Sigma.ext rfl (heq_of_eq (funext fun d => PEmpty.elim (g d)))
    · exact polyHom_ext rfl (fun i d => False.elim ((hemp i).false d))

private lemma canonical_decomp (P : Poly) :
    Nonempty (PolyIso P (sumPoly (modS P) (nonConstPart P))) ∧
    IsEmpty (ev0 (nonConstPart P)) := by
  constructor
  · classical
    let toPos : P.Pos → (sumPoly (modS P) (nonConstPart P)).Pos := fun i =>
      if h : Nonempty (P.Dir i) then
        Sum.inr ⟨i, h⟩
      else
        Sum.inl ⟨i, fun d => False.elim (h ⟨d⟩)⟩
    have htp_pos : ∀ (i : P.Pos) (h : Nonempty (P.Dir i)), toPos i = Sum.inr ⟨i, h⟩ :=
      fun _ h => dif_pos h
    have htp_neg : ∀ (i : P.Pos) (h : ¬ Nonempty (P.Dir i)),
        toPos i = Sum.inl ⟨i, fun d => False.elim (h ⟨d⟩)⟩ :=
      fun _ h => dif_neg h
    let toDir : ∀ i : P.Pos, (sumPoly (modS P) (nonConstPart P)).Dir (toPos i) → P.Dir i :=
      fun i d =>
        if h : Nonempty (P.Dir i) then
          cast (congrArg (sumPoly (modS P) (nonConstPart P)).Dir (htp_pos i h)) d
        else
          PEmpty.elim (cast (congrArg (sumPoly (modS P) (nonConstPart P)).Dir (htp_neg i h)) d)
    let invPos : (sumPoly (modS P) (nonConstPart P)).Pos → P.Pos := fun s =>
      match s with
      | Sum.inl x => x.1
      | Sum.inr y => y.1
    let invDir : ∀ s : (sumPoly (modS P) (nonConstPart P)).Pos,
        P.Dir (invPos s) → (sumPoly (modS P) (nonConstPart P)).Dir s := fun s =>
      match s with
      | Sum.inl x => x.2
      | Sum.inr _ => fun d => d
    have hinv_to_pos : (fun i => invPos (toPos i)) = fun i => i := by
      funext i
      by_cases h : Nonempty (P.Dir i)
      · rw [htp_pos i h]
      · rw [htp_neg i h]
    have hto_inv_pos : (fun s => toPos (invPos s)) = fun s => s := by
      funext s
      rcases s with ⟨i, g⟩ | ⟨i, hne⟩
      · have hnot : ¬ Nonempty (P.Dir i) := fun ⟨d⟩ => PEmpty.elim (g d)
        change toPos i = Sum.inl ⟨i, g⟩
        rw [htp_neg i hnot]
        congr 1
        exact Sigma.ext rfl (heq_of_eq (funext fun d => PEmpty.elim (g d)))
      · change toPos i = Sum.inr ⟨i, hne⟩
        rw [htp_pos i hne]
    refine ⟨⟨⟨toPos, toDir⟩, ⟨invPos, invDir⟩, ?_, ?_⟩⟩
    · refine polyHom_ext hinv_to_pos ?_
      intro i d
      by_cases h : Nonempty (P.Dir i)
      · have hcast : ∀ (s : (sumPoly (modS P) (nonConstPart P)).Pos)
            (hs : s = Sum.inr ⟨i, h⟩) (hinv : invPos s = i)
            (d' : P.Dir (invPos s)),
            (cast (congrArg (sumPoly (modS P) (nonConstPart P)).Dir hs) (invDir s d') : P.Dir i) =
              (hinv ▸ d') := by
          intro s hs hinv d'
          subst hs
          rfl
        dsimp only [polyComp, polyId, toDir]
        rw [dif_pos h]
        exact hcast (toPos i) (htp_pos i h) (congrFun hinv_to_pos i) d
      · exact False.elim (h ⟨congrFun hinv_to_pos i ▸ d⟩)
    · refine polyHom_ext hto_inv_pos ?_
      intro s d
      rcases s with ⟨i, g⟩ | ⟨i, hne⟩
      · exact PEmpty.elim
          (cast (congrArg (sumPoly (modS P) (nonConstPart P)).Dir (congrFun hto_inv_pos (Sum.inl ⟨i, g⟩))) d)
      · dsimp only [polyComp, polyId, invPos, invDir, toDir]
        rw [dif_pos hne]
        have hcast : ∀ (t : (sumPoly (modS P) (nonConstPart P)).Pos)
            (ht : t = Sum.inr ⟨i, hne⟩)
            (d' : (sumPoly (modS P) (nonConstPart P)).Dir t),
            cast (congrArg (sumPoly (modS P) (nonConstPart P)).Dir ht) d' = (ht ▸ d') := by
          intro t ht d'
          subst ht
          rfl
        exact hcast (toPos i) (htp_pos i hne) d
  · exact ⟨fun ⟨⟨_, ⟨d⟩⟩, g⟩ => PEmpty.elim (g d)⟩

end OMA.P_mo_427297

/-! ## Section 5: Main Theorem -/

open OMA.S_mo_427297 OMA.P_mo_427297

theorem OMA.solution : type_of% @OMA.S_mo_427297.main :=
  ⟨fun _ _ => ⟨natToPolyHom_polyHomToNat, polyHomToNat_natToPolyHom⟩,
   eval_punit_bijective,
   fun A P => ⟨adjLinEv1_left A P, adjLinEv1_right A P⟩,
   adjLinEv1_natural,
   fun P A => ⟨adjEv1Const_left P A, adjEv1Const_right P A⟩,
   adjEv1Const_natural,
   fun A P => ⟨adjConstEv0_left A P, adjConstEv0_right A P⟩,
   adjConstEv0_natural,
   linMap_bijective,
   constPolyMap_bijective,
   ev0_zeroPoly_isEmpty,
   ev0_sumPoly_equiv,
   ⟨PEmpty.elim⟩,
   fun _ _ => ⟨rfl, rfl⟩,
   ev0_lin_isEmpty,
   fun A => ⟨ev0ToEv1_constPoly_bijective A, rfl, rfl⟩,
   ev0ToEv1_injective,
   fun _ _ => rfl,
   ev0ToEv1_bijective_iff,
   modL_adj_modR,
   modR_adj_modS,
   mod_idempotent,
   fun P => ⟨modL_modal_iff P, modR_modal_iff P, modS_modal_iff P⟩,
   canonical_decomp⟩
