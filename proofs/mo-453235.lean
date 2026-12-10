import OMAStatements.S_mo_453235

/-!
# MathOverflow 453235: Commuting homotopy colimits and arbitrary products in spaces (Proof)

Source: https://mathoverflow.net/questions/453235
Title: Commuting homotopy colimits and arbitrary products in spaces
-/

namespace OMA.P_mo_453235

open OMA.S_mo_453235

/-! ### Part 1: Zig-zag algebra and connected-component equivalence relation -/

private def zigZagAppend {D : SmallCat} :
    ∀ {a b c : D.Obj}, ZigZag D a b -> ZigZag D b c -> ZigZag D a c
  | _, _, _, .nil _, z2 => z2
  | _, _, _, .fwd f z1, z2 => .fwd f (zigZagAppend z1 z2)
  | _, _, _, .bwd f z1, z2 => .bwd f (zigZagAppend z1 z2)

private def eltsZigZagAppend {D : SmallCat} {X : SetDiagram D} :
    ∀ {a b c : D.Obj} {z1 : ZigZag D a b} {z2 : ZigZag D b c}
      {x : X.obj a} {y : X.obj b} {w : X.obj c},
      EltsZigZag X z1 x y -> EltsZigZag X z2 y w ->
      EltsZigZag X (zigZagAppend z1 z2) x w
  | _, _, _, _, _, _, _, _, .nil _, e2 => e2
  | _, _, _, _, _, _, _, _, .fwd f e1, e2 => .fwd f (eltsZigZagAppend e1 e2)
  | _, _, _, _, _, _, _, _, .bwd f x' hx e1, e2 => .bwd f x' hx (eltsZigZagAppend e1 e2)

private def zigZagRev {D : SmallCat} :
    ∀ {a b : D.Obj}, ZigZag D a b -> ZigZag D b a
  | _, _, .nil a => .nil a
  | _, _, .fwd f z => zigZagAppend (zigZagRev z) (.bwd f (.nil _))
  | _, _, .bwd f z => zigZagAppend (zigZagRev z) (.fwd f (.nil _))

private def eltsZigZagRev {D : SmallCat} {X : SetDiagram D} :
    ∀ {a b : D.Obj} {z : ZigZag D a b} {x : X.obj a} {y : X.obj b},
      EltsZigZag X z x y -> EltsZigZag X (zigZagRev z) y x
  | _, _, _, _, _, .nil x => .nil x
  | _, _, _, _, _, .fwd f rest =>
    eltsZigZagAppend (eltsZigZagRev rest) (.bwd f _ rfl (.nil _))
  | _, _, _, _, _, .bwd f _ hx rest =>
    eltsZigZagAppend (eltsZigZagRev rest) (.fwd f (hx ▸ .nil _))

private theorem inSameComponent_refl {D : SmallCat} {X : SetDiagram D} (p : EltsObj X) :
    InSameComponent X p p :=
  ⟨.nil p.base, ⟨.nil p.elem⟩⟩

private theorem inSameComponent_symm {D : SmallCat} {X : SetDiagram D}
    {p q : EltsObj X} (h : InSameComponent X p q) : InSameComponent X q p := by
  rcases h with ⟨z, ⟨e⟩⟩
  exact ⟨zigZagRev z, ⟨eltsZigZagRev e⟩⟩

private theorem inSameComponent_trans {D : SmallCat} {X : SetDiagram D}
    {p q r : EltsObj X} (h1 : InSameComponent X p q) (h2 : InSameComponent X q r) :
    InSameComponent X p r := by
  rcases h1 with ⟨z1, ⟨e1⟩⟩
  rcases h2 with ⟨z2, ⟨e2⟩⟩
  exact ⟨zigZagAppend z1 z2, ⟨eltsZigZagAppend e1 e2⟩⟩

private theorem colim_mk_eq_imp {D : SmallCat} {X : SetDiagram D}
    {p q : EltsObj X} (h : Quot.mk (InSameComponent X) p = Quot.mk (InSameComponent X) q) :
    InSameComponent X p q := by
  let pred : Colim X -> Prop :=
    Quot.lift (fun r => InSameComponent X p r) (fun _ _ hrs =>
      propext ⟨fun hpr => inSameComponent_trans hpr hrs,
               fun hps => inSameComponent_trans hps (inSameComponent_symm hrs)⟩)
  have hp : pred (Quot.mk (InSameComponent X) p) := inSameComponent_refl p
  rw [h] at hp
  exact hp

/-! ### Part 2: Adamek-Koubek-Velebil surjectivity, injectivity, and bijectivity criteria -/

private def eltsZigZagProj {D : SmallCat} {X : SetDiagram D} {I : Type} (i : I) :
    ∀ {a b : D.Obj} {z : ZigZag D a b}
      {y : (powerDiagram X I).obj a} {y' : (powerDiagram X I).obj b},
      EltsZigZag (powerDiagram X I) z y y' -> EltsZigZag X z (y i) (y' i)
  | _, _, _, _, _, .nil u => .nil (u i)
  | _, _, _, _, _, .fwd f rest => .fwd f (eltsZigZagProj i rest)
  | _, _, _, _, _, .bwd f u' hu rest => .bwd f (u' i) (congrFun hu i) (eltsZigZagProj i rest)

private theorem eltsZigZag_nil_eq {D : SmallCat} {X : SetDiagram D} {a : D.Obj}
    {x y : X.obj a} (e : EltsZigZag X (.nil a) x y) : x = y := by
  cases e
  rfl

private def eltsZigZagCombine {D : SmallCat} {X : SetDiagram D} {I : Type} :
    ∀ {a b : D.Obj} (z : ZigZag D a b)
      (y : (powerDiagram X I).obj a) (y' : (powerDiagram X I).obj b),
      (∀ i : I, EltsZigZag X z (y i) (y' i)) ->
      EltsZigZag (powerDiagram X I) z y y'
  | _, _, .nil _, y, y', h => by
    have heq : y = y' := funext (fun i => eltsZigZag_nil_eq (h i))
    subst heq
    exact .nil y
  | _, _, .fwd f z, y, y', h =>
    .fwd f (eltsZigZagCombine z ((powerDiagram X I).map f y) y' (fun i =>
      match h i with
      | .fwd _ rest => rest))
  | _, _, @ZigZag.bwd _ _ b _ f z, y, y', h =>
    let y1 : (powerDiagram X I).obj b := fun i =>
      match h i with
      | .bwd _ u' _ _ => u'
    have hy1 : (powerDiagram X I).map f y1 = y := funext (fun i => by
      dsimp [powerDiagram, y1]
      cases h i with
      | bwd _ _ hu _ => exact hu)
    .bwd f y1 hy1 (eltsZigZagCombine z y1 y' (fun i => by
      dsimp [y1]
      cases h i with
      | bwd _ _ _ rest => exact rest))

private theorem surjective_iff_akv1 (D : SmallCat) (X : SetDiagram D) (I : Type) :
    Function.Surjective (comparisonMap X I) ↔ AKVCondition1 X I := by
  constructor
  · intro hsurj d x
    rcases hsurj (fun i => Quot.mk (InSameComponent X) ⟨d i, x i⟩) with ⟨c, hc⟩
    rcases Quot.exists_rep c with ⟨⟨e, y⟩, rfl⟩
    refine ⟨e, y, fun i => ?_⟩
    have hi : Quot.mk (InSameComponent X) ⟨e, y i⟩ = Quot.mk (InSameComponent X) ⟨d i, x i⟩ :=
      congrFun hc i
    exact inSameComponent_symm (colim_mk_eq_imp hi)
  · intro hakv f
    have hex : ∀ i : I, ∃ p : EltsObj X, Quot.mk (InSameComponent X) p = f i :=
      fun i => Quot.exists_rep (f i)
    let p : I -> EltsObj X := fun i => Classical.choose (hex i)
    have hp : ∀ i : I, Quot.mk (InSameComponent X) (p i) = f i :=
      fun i => Classical.choose_spec (hex i)
    rcases hakv (fun i => (p i).base) (fun i => (p i).elem) with ⟨e, y, hy⟩
    refine ⟨Quot.mk (InSameComponent (powerDiagram X I)) ⟨e, y⟩, ?_⟩
    funext i
    rw [← hp i]
    exact Quot.sound (inSameComponent_symm (hy i))

private theorem injective_iff_akv2 (D : SmallCat) (X : SetDiagram D) (I : Type) :
    Function.Injective (comparisonMap X I) ↔ AKVCondition2 X I := by
  constructor
  · intro hinj d d' x x' hcomp
    have heq : comparisonMap X I (Quot.mk (InSameComponent (powerDiagram X I)) ⟨d, x⟩) =
        comparisonMap X I (Quot.mk (InSameComponent (powerDiagram X I)) ⟨d', x'⟩) := by
      funext i
      exact Quot.sound (hcomp i)
    have hq := hinj heq
    rcases colim_mk_eq_imp hq with ⟨z, ⟨ez⟩⟩
    exact ⟨z, fun i => ⟨eltsZigZagProj i ez⟩⟩
  · intro hakv c1 c2 hEq
    rcases Quot.exists_rep c1 with ⟨⟨d, x⟩, rfl⟩
    rcases Quot.exists_rep c2 with ⟨⟨d', x'⟩, rfl⟩
    have hcomp : ∀ i : I, InSameComponent X ⟨d, x i⟩ ⟨d', x' i⟩ := fun i =>
      colim_mk_eq_imp (congrFun hEq i)
    rcases hakv d d' x x' hcomp with ⟨z, hz⟩
    let efam : ∀ i : I, EltsZigZag X z (x i) (x' i) := fun i => Classical.choice (hz i)
    exact Quot.sound ⟨z, ⟨eltsZigZagCombine z x x' efam⟩⟩

private theorem bijective_iff_akv (D : SmallCat) (X : SetDiagram D) (I : Type) :
    IsBijective (comparisonMap X I) ↔ AKVCondition1 X I ∧ AKVCondition2 X I := by
  constructor
  · rintro ⟨hinj, hsurj⟩
    exact ⟨(surjective_iff_akv1 D X I).mp hsurj, (injective_iff_akv2 D X I).mp hinj⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(injective_iff_akv2 D X I).mpr h2, (surjective_iff_akv1 D X I).mpr h1⟩

/-! ### Part 3: I-filteredness implies uniform length-2 cospans and bijectivity -/

private theorem collapse_eltsZigZag_to_cospan {D : SmallCat} {X : SetDiagram D}
    (hbin : ∀ a b : D.Obj, ∃ e : D.Obj, Nonempty (D.Hom a e × D.Hom b e))
    (hcoeq : ∀ {a b : D.Obj} (f g : D.Hom a b),
      ∃ c : D.Obj, ∃ h : D.Hom b c, D.comp h f = D.comp h g)
    {a b : D.Obj} {z : ZigZag D a b} {x : X.obj a} {y : X.obj b}
    (ez : EltsZigZag X z x y) :
    ∃ (e : D.Obj) (u : D.Hom a e) (v : D.Hom b e), X.map u x = X.map v y := by
  induction ez with
  | @nil a x =>
    exact ⟨a, D.id a, D.id a, rfl⟩
  | @fwd a b c f z x y rest ih =>
    rcases ih with ⟨e, u, v, huv⟩
    refine ⟨e, D.comp u f, v, ?_⟩
    rw [X.map_comp, huv]
  | @bwd a b c f z x y x' hx rest ih =>
    rcases ih with ⟨e1, u1, v1, huv1⟩
    rcases hbin a e1 with ⟨e2, ⟨⟨p, q⟩⟩⟩
    rcases hcoeq (D.comp p f) (D.comp q u1) with ⟨e, h, hcomm⟩
    refine ⟨e, D.comp h p, D.comp h (D.comp q v1), ?_⟩
    rw [← hx]
    calc X.map (D.comp h p) (X.map f x')
        = X.map (D.comp (D.comp h p) f) x' := (X.map_comp (D.comp h p) f x').symm
      _ = X.map (D.comp h (D.comp p f)) x' := by rw [D.comp_assoc]
      _ = X.map (D.comp h (D.comp q u1)) x' := by rw [hcomm]
      _ = X.map h (X.map q (X.map u1 x')) := by rw [X.map_comp, X.map_comp]
      _ = X.map h (X.map q (X.map v1 y)) := by rw [huv1]
      _ = X.map (D.comp h (D.comp q v1)) y := by rw [X.map_comp, X.map_comp]

private theorem filtered_uniformLengthTwo (D : SmallCat) (X : SetDiagram D) (I : Type)
    (hF : IsFilteredFor I D) : UniformLengthTwoZigZag X I := by
  intro d d' x x' hcomp
  by_cases hI : Nonempty I
  · rcases hI with ⟨i0⟩
    have hcospan : ∀ i : I, ∃ e : D.Obj, ∃ u : D.Hom d e, ∃ v : D.Hom d' e,
        X.map u (x i) = X.map v (x' i) := by
      intro i
      rcases hcomp i with ⟨zi, ⟨ezi⟩⟩
      exact collapse_eltsZigZag_to_cospan hF.bin_cocone hF.bin_coeq ezi
    let ei : I -> D.Obj := fun i => Classical.choose (hcospan i)
    let ui : ∀ i : I, D.Hom d (ei i) := fun i => Classical.choose (Classical.choose_spec (hcospan i))
    let vi : ∀ i : I, D.Hom d' (ei i) := fun i =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hcospan i)))
    have hEq_i : ∀ i : I, X.map (ui i) (x i) = X.map (vi i) (x' i) := fun i =>
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcospan i)))
    rcases hF.fam_cocone ei with ⟨e, ⟨c⟩⟩
    rcases hF.fam_coeq (fun i => D.comp (c i) (ui i)) with ⟨e1, p, hp⟩
    rcases hF.fam_coeq (fun i => D.comp p (D.comp (c i) (vi i))) with ⟨e2, q, hq⟩
    let U : D.Hom d e2 := D.comp q (D.comp p (D.comp (c i0) (ui i0)))
    let V : D.Hom d' e2 := D.comp q (D.comp p (D.comp (c i0) (vi i0)))
    refine ⟨.fwd U (.bwd V (.nil d')), Nat.le_refl 2, fun i => ?_⟩
    have hU : U = D.comp q (D.comp p (D.comp (c i) (ui i))) := by
      dsimp [U]
      rw [hp i0 i]
    have hV : V = D.comp q (D.comp p (D.comp (c i) (vi i))) := by
      dsimp [V]
      rw [hq i0 i]
    have hmap : X.map V (x' i) = X.map U (x i) := by
      rw [hU, hV, X.map_comp, X.map_comp, X.map_comp, X.map_comp, X.map_comp, X.map_comp, hEq_i i]
    exact ⟨.fwd U (.bwd V (x' i) hmap (.nil (x' i)))⟩
  · rcases hF.bin_cocone d d' with ⟨e, ⟨⟨u, v⟩⟩⟩
    refine ⟨.fwd u (.bwd v (.nil d')), Nat.le_refl 2, fun i => False.elim (hI ⟨i⟩)⟩

private theorem filtered_akv1 (D : SmallCat) (X : SetDiagram D) (I : Type)
    (hF : IsFilteredFor I D) : AKVCondition1 X I := by
  intro d x
  rcases hF.fam_cocone d with ⟨e, ⟨c⟩⟩
  refine ⟨e, fun i => X.map (c i) (x i), fun i => ?_⟩
  exact ⟨.fwd (c i) (.nil e), ⟨.fwd (c i) (.nil (X.map (c i) (x i)))⟩⟩

private theorem filtered_implies_uniform_and_bijective (D : SmallCat) (X : SetDiagram D) (I : Type)
    (hF : IsFilteredFor I D) :
    UniformLengthTwoZigZag X I ∧ IsBijective (comparisonMap X I) := by
  have hU := filtered_uniformLengthTwo D X I hF
  have h1 := filtered_akv1 D X I hF
  have h2 : AKVCondition2 X I := by
    intro d d' x x' hcomp
    rcases hU d d' x x' hcomp with ⟨z, _, hz⟩
    exact ⟨z, hz⟩
  exact ⟨hU, (bijective_iff_akv D X I).mpr ⟨h1, h2⟩⟩

/-! ### Part 4: Concrete positive and negative witnesses on `(Nat, <=)` -/

private def asNat (a : natPosetCat.Obj) : Nat := a

private def asVal {a : natPosetCat.Obj} (x : truncSubDiagram.obj a) : Nat := x

private def finMax : ∀ (n : Nat), (Fin n -> Nat) -> Nat
  | 0, _ => 0
  | n + 1, f => Nat.max (f ⟨n, Nat.lt_succ_self n⟩) (finMax n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))

private theorem finMax_le : ∀ (n : Nat) (f : Fin n -> Nat) (i : Fin n), f i ≤ finMax n f
  | 0, _, i => False.elim (Nat.not_lt_zero i.val i.isLt)
  | n + 1, f, ⟨k, hk⟩ => by
    by_cases hkn : k = n
    · subst hkn
      exact Nat.le_max_left _ _
    · have hlt : k < n := by omega
      have ih := finMax_le n (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨k, hlt⟩
      exact Nat.le_trans ih (Nat.le_max_right _ _)

private theorem natPosetCat_filtered_fin (n : Nat) : IsFilteredFor (Fin n) natPosetCat where
  nonempty := ⟨(0 : Nat)⟩
  bin_cocone a b := ⟨Nat.max (asNat a) (asNat b),
    ⟨⟨⟨Nat.le_max_left (asNat a) (asNat b)⟩, ⟨Nat.le_max_right (asNat a) (asNat b)⟩⟩⟩⟩
  bin_coeq {_ b} _ _ := ⟨b, natPosetCat.id b, rfl⟩
  fam_cocone f := ⟨finMax n (fun i => asNat (f i)), ⟨fun i => ⟨finMax_le n (fun j => asNat (f j)) i⟩⟩⟩
  fam_coeq {_ b} _ := ⟨b, natPosetCat.id b, fun _ _ => rfl⟩

private theorem truncSub_inSameComponent_zero (n : natPosetCat.Obj) (k : truncSubDiagram.obj n) :
    InSameComponent truncSubDiagram ⟨n, k⟩ ⟨(0 : Nat), (0 : Nat)⟩ := by
  let o0 : natPosetCat.Obj := (0 : Nat)
  let m : natPosetCat.Obj := asNat n + asVal k
  let f1 : natPosetCat.Hom n m := ⟨Nat.le_add_right (asNat n) (asVal k)⟩
  let f2 : natPosetCat.Hom o0 m := ⟨Nat.zero_le (asNat m)⟩
  have h1 : asVal (truncSubDiagram.map f1 k) = 0 := by
    show asVal k - (asNat n + asVal k - asNat n) = 0
    omega
  let z0 : truncSubDiagram.obj o0 := (0 : Nat)
  have h2 : truncSubDiagram.map f2 z0 = truncSubDiagram.map f1 k := by
    show (0 : Nat) - (asNat m - 0) = asVal (truncSubDiagram.map f1 k)
    rw [h1]
    omega
  let zz : ZigZag natPosetCat n o0 := .fwd f1 (.bwd f2 (.nil o0))
  let ez : EltsZigZag truncSubDiagram zz k z0 := .fwd f1 (.bwd f2 z0 h2 (.nil z0))
  exact ⟨zz, ⟨ez⟩⟩

private theorem truncSubDiagram_akv1 : AKVCondition1 truncSubDiagram Nat := by
  intro d x
  exact ⟨(0 : Nat), fun _ => (0 : Nat), fun i => truncSub_inSameComponent_zero (d i) (x i)⟩

private def zigZagMax : ∀ {a b : natPosetCat.Obj}, ZigZag natPosetCat a b -> Nat
  | a, _, .nil _ => asNat a
  | a, _, .fwd _ z => Nat.max (asNat a) (zigZagMax z)
  | a, _, .bwd _ z => Nat.max (asNat a) (zigZagMax z)

private theorem le_zigZagMax {a b : natPosetCat.Obj} (z : ZigZag natPosetCat a b) :
    asNat a ≤ zigZagMax z := by
  cases z with
  | nil _ => exact Nat.le_refl (asNat a)
  | fwd _ _ => exact Nat.le_max_left (asNat a) _
  | bwd _ _ => exact Nat.le_max_left (asNat a) _

private theorem truncSub_invariant
    {a b : natPosetCat.Obj} {z : ZigZag natPosetCat a b}
    {x : truncSubDiagram.obj a} {y : truncSubDiagram.obj b}
    (ez : EltsZigZag truncSubDiagram z x y) :
    zigZagMax z < asNat a + asVal x -> asNat a + asVal x = asNat b + asVal y := by
  induction ez with
  | nil _ => intro _; rfl
  | @fwd a c b f z x y rest ih =>
    intro hlt
    have hac : asNat a ≤ asNat c := f.down
    have hcz : asNat c ≤ zigZagMax z := le_zigZagMax z
    have hmax : zigZagMax (.fwd f z) = Nat.max (asNat a) (zigZagMax z) := rfl
    rw [hmax] at hlt
    have hzlt : zigZagMax z < asNat a + asVal x :=
      Nat.lt_of_le_of_lt (Nat.le_max_right (asNat a) (zigZagMax z)) hlt
    have hmap : asVal (truncSubDiagram.map f x) = asVal x - (asNat c - asNat a) := rfl
    have hlt' : zigZagMax z < asNat c + asVal (truncSubDiagram.map f x) := by
      rw [hmap]; omega
    have hih := ih hlt'
    rw [hmap] at hih
    omega
  | @bwd a c b f z x y x' hx rest ih =>
    intro hlt
    have hca : asNat c ≤ asNat a := f.down
    have hmax : zigZagMax (.bwd f z) = Nat.max (asNat a) (zigZagMax z) := rfl
    rw [hmax] at hlt
    have halt : asNat a < asNat a + asVal x :=
      Nat.lt_of_le_of_lt (Nat.le_max_left (asNat a) (zigZagMax z)) hlt
    have hzlt : zigZagMax z < asNat a + asVal x :=
      Nat.lt_of_le_of_lt (Nat.le_max_right (asNat a) (zigZagMax z)) hlt
    have hxeq : asVal x' - (asNat a - asNat c) = asVal x := congrArg asVal hx
    have hlt' : zigZagMax z < asNat c + asVal x' := by omega
    have hih := ih hlt'
    omega

private theorem truncSubDiagram_not_akv2 : ¬ AKVCondition2 truncSubDiagram Nat := by
  intro h2
  have hcomp : ∀ i : Nat, InSameComponent truncSubDiagram ⟨(0 : Nat), i⟩ ⟨(0 : Nat), (0 : Nat)⟩ :=
    fun i => truncSub_inSameComponent_zero (0 : Nat) i
  rcases h2 (0 : Nat) (0 : Nat) (fun i => i) (fun _ => (0 : Nat)) hcomp with ⟨z, hz⟩
  let M : Nat := zigZagMax z + 1
  rcases hz M with ⟨ez⟩
  have heq := truncSub_invariant ez (by show zigZagMax z < 0 + M; omega)
  have h0 : 0 + M = 0 + 0 := heq
  omega

theorem main_proof :
    (∀ (D : SmallCat) (X : SetDiagram D) (I : Type),
      Function.Surjective (comparisonMap X I) ↔ AKVCondition1 X I) ∧
    (∀ (D : SmallCat) (X : SetDiagram D) (I : Type),
      Function.Injective (comparisonMap X I) ↔ AKVCondition2 X I) ∧
    (∀ (D : SmallCat) (X : SetDiagram D) (I : Type),
      IsBijective (comparisonMap X I) ↔ AKVCondition1 X I ∧ AKVCondition2 X I) ∧
    (∀ (D : SmallCat) (X : SetDiagram D) (I : Type),
      IsFilteredFor I D ->
      UniformLengthTwoZigZag X I ∧ IsBijective (comparisonMap X I)) ∧
    ((∀ (n : Nat) (X : SetDiagram natPosetCat),
        IsBijective (comparisonMap X (Fin n))) ∧
      (AKVCondition1 truncSubDiagram Nat ∧
        Function.Surjective (comparisonMap truncSubDiagram Nat) ∧
        ¬ AKVCondition2 truncSubDiagram Nat ∧
        ¬ Function.Injective (comparisonMap truncSubDiagram Nat) ∧
        ¬ IsBijective (comparisonMap truncSubDiagram Nat))) := by
  refine ⟨surjective_iff_akv1, injective_iff_akv2, bijective_iff_akv,
    filtered_implies_uniform_and_bijective, ?_, ?_⟩
  · intro n X
    exact (filtered_implies_uniform_and_bijective natPosetCat X (Fin n)
      (natPosetCat_filtered_fin n)).2
  · have h1 := truncSubDiagram_akv1
    have hsurj := (surjective_iff_akv1 natPosetCat truncSubDiagram Nat).mpr h1
    have hn2 := truncSubDiagram_not_akv2
    have hninj : ¬ Function.Injective (comparisonMap truncSubDiagram Nat) :=
      fun hinj => hn2 ((injective_iff_akv2 natPosetCat truncSubDiagram Nat).mp hinj)
    have hnbij : ¬ IsBijective (comparisonMap truncSubDiagram Nat) :=
      fun hbij => hninj hbij.1
    exact ⟨h1, hsurj, hn2, hninj, hnbij⟩

end OMA.P_mo_453235

theorem OMA.solution : type_of% @OMA.S_mo_453235.main :=
  OMA.P_mo_453235.main_proof
