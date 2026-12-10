import OMAStatements.S_mo_435414

/-!
# MathOverflow 435414: Invariants of objects in Ch(Ab) up to chain homotopy (Proof)

Source: https://mathoverflow.net/questions/435414
Title: Invariants of objects in Ch(Ab) up to chain homotopy
-/

namespace OMA.P_mo_435414

open OMA.S_mo_435414

/-! ### Section 1: Abelian group and homomorphism lemmas -/

private theorem ab_add_zero (A : AbGroup) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_right_neg (A : AbGroup) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_eq_of_add_eq_zero (A : AbGroup) {a b : A.Carrier}
    (h : A.add a b = A.zero) : a = A.neg b := by
  calc a = A.add A.zero a := (A.zero_add a).symm
    _ = A.add (A.add (A.neg b) b) a := by rw [A.add_left_neg]
    _ = A.add (A.neg b) (A.add b a) := A.add_assoc _ _ _
    _ = A.add (A.neg b) (A.add a b) := by rw [A.add_comm b a]
    _ = A.add (A.neg b) A.zero := by rw [h]
    _ = A.neg b := ab_add_zero A _

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero :=
  (ab_neg_eq_of_add_eq_zero A (A.zero_add A.zero)).symm

private theorem ab_neg_neg (A : AbGroup) (a : A.Carrier) : A.neg (A.neg a) = a :=
  (ab_neg_eq_of_add_eq_zero A (ab_add_right_neg A a)).symm

private theorem ab_neg_add (A : AbGroup) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply ab_neg_eq_of_add_eq_zero
  rw [A.add_assoc, ← A.add_assoc (A.neg b) a b, A.add_comm (A.neg b) a,
    A.add_assoc a (A.neg b) b, A.add_left_neg, ab_add_zero, A.add_left_neg]

private theorem ab_sub_eq_iff (A : AbGroup) (a b c : A.Carrier) :
    A.add a (A.neg b) = c ↔ a = A.add c b := by
  constructor
  · intro h
    calc a = A.add a A.zero := (ab_add_zero A a).symm
      _ = A.add a (A.add (A.neg b) b) := by rw [A.add_left_neg]
      _ = A.add (A.add a (A.neg b)) b := (A.add_assoc _ _ _).symm
      _ = A.add c b := by rw [h]
  · intro h
    rw [h, A.add_assoc, ab_add_right_neg, ab_add_zero]

private theorem abHom_map_zero {A B : AbGroup} (f : AbHom A B) :
    f.toFun A.zero = B.zero := by
  have h1 : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
    rw [← f.map_add, A.zero_add]
  calc f.toFun A.zero = B.add B.zero (f.toFun A.zero) := (B.zero_add _).symm
    _ = B.add (B.add (B.neg (f.toFun A.zero)) (f.toFun A.zero)) (f.toFun A.zero) := by
        rw [B.add_left_neg]
    _ = B.add (B.neg (f.toFun A.zero)) (B.add (f.toFun A.zero) (f.toFun A.zero)) :=
        B.add_assoc _ _ _
    _ = B.add (B.neg (f.toFun A.zero)) (f.toFun A.zero) := by rw [h1]
    _ = B.zero := B.add_left_neg _

private theorem abHom_map_neg {A B : AbGroup} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply ab_neg_eq_of_add_eq_zero
  rw [← f.map_add, A.add_left_neg, abHom_map_zero]

private theorem abHom_ext {A B : AbGroup} {f g : AbHom A B}
    (h : ∀ x : A.Carrier, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  funext x
  exact h x

private theorem chainMap_ext {X Y : ChainComplex} {f g : ChainMap X Y}
    (h : ∀ n : Int, f.f n = g.f n) : f = g := by
  cases f
  cases g
  congr
  funext n
  exact h n

/-! ### Section 2: Cast helpers along `Int` degree equalities -/

private def castObj (X : ChainComplex) {m n : Int} (h : m = n) (x : (X.obj m).Carrier) :
    (X.obj n).Carrier :=
  cast (congrArg (fun k => (X.obj k).Carrier) h) x

private theorem castObj_zero (X : ChainComplex) {m n : Int} (h : m = n) :
    castObj X h (X.obj m).zero = (X.obj n).zero := by
  subst h; rfl

private theorem castObj_add (X : ChainComplex) {m n : Int} (h : m = n)
    (a b : (X.obj m).Carrier) :
    castObj X h ((X.obj m).add a b) = (X.obj n).add (castObj X h a) (castObj X h b) := by
  subst h; rfl

private theorem castObj_neg (X : ChainComplex) {m n : Int} (h : m = n)
    (a : (X.obj m).Carrier) :
    castObj X h ((X.obj m).neg a) = (X.obj n).neg (castObj X h a) := by
  subst h; rfl

private theorem castObj_chainMap {X Y : ChainComplex} (f : ChainMap X Y)
    {m n : Int} (h : m = n) (x : (X.obj m).Carrier) :
    (f.f n).toFun (castObj X h x) = castObj Y h ((f.f m).toFun x) := by
  subst h; rfl

private theorem castObj_d (X : ChainComplex) {m n : Int} (h : m = n)
    (x : (X.obj m).Carrier) :
    (X.d n).toFun (castObj X h x) =
      castObj X (by omega : m - 1 = n - 1) ((X.d m).toFun x) := by
  subst h; rfl

private theorem castObj_comp (X : ChainComplex) {l m n : Int}
    (h1 : l = m) (h2 : m = n) (x : (X.obj l).Carrier) :
    castObj X h2 (castObj X h1 x) = castObj X (h1.trans h2) x := by
  subst h1; subst h2; rfl

private def castHom (X : ChainComplex) {m n : Int} (h : m = n) :
    AbHom (X.obj m) (X.obj n) where
  toFun := castObj X h
  map_add a b := castObj_add X h a b

private theorem functor_map_castHom (F : AddFunctor) (X : ChainComplex)
    {m n : Int} (h : m = n) (x : (F.obj (X.obj m)).Carrier) :
    (F.map (castHom X h)).toFun x = castObj (applyFunctor F X) h x := by
  subst h
  have hid : castHom X (rfl : m = m) = AbHom.id (X.obj m) := abHom_ext (fun _ => rfl)
  rw [hid, F.map_id]
  rfl

/-! ### Section 3: Part 1 — Homology functoriality & chain homotopy invariance -/

private def mapCycle {X Y : ChainComplex} (f : ChainMap X Y) (n : Int)
    (x : { z : (X.obj n).Carrier // IsCycle X n z }) :
    { z : (Y.obj n).Carrier // IsCycle Y n z } :=
  ⟨(f.f n).toFun x.val, by
    show (Y.d n).toFun ((f.f n).toFun x.val) = (Y.obj (n - 1)).zero
    rw [f.comm, x.property, abHom_map_zero]⟩

private def mapHomology {X Y : ChainComplex} (f : ChainMap X Y) (n : Int) :
    Homology X n -> Homology Y n :=
  Quot.lift (fun x => Quot.mk (Homologous Y n) (mapCycle f n x)) (by
    intro x y hxy
    apply Quot.sound
    rcases hxy with ⟨w, hw⟩
    refine ⟨(f.f (n + 1)).toFun w, ?_⟩
    change (X.obj n).add x.val ((X.obj n).neg y.val) =
      castObj X (by omega : n + 1 - 1 = n) ((X.d (n + 1)).toFun w) at hw
    show (Y.obj n).add ((f.f n).toFun x.val) ((Y.obj n).neg ((f.f n).toFun y.val)) =
      castObj Y (by omega : n + 1 - 1 = n) ((Y.d (n + 1)).toFun ((f.f (n + 1)).toFun w))
    rw [← abHom_map_neg, ← (f.f n).map_add, hw, castObj_chainMap, f.comm])

private theorem mapHomology_id (X : ChainComplex) (n : Int) (a : Homology X n) :
    mapHomology (ChainMap.id X) n a = a := by
  induction a using Quot.ind with
  | _ x => rfl

private theorem mapHomology_comp {X Y Z : ChainComplex}
    (g : ChainMap Y Z) (f : ChainMap X Y) (n : Int) (a : Homology X n) :
    mapHomology (ChainMap.comp g f) n a = mapHomology g n (mapHomology f n a) := by
  induction a using Quot.ind with
  | _ x => rfl

private theorem chainHomotopy_mapHomology_eq {X Y : ChainComplex}
    {f g : ChainMap X Y} (H : ChainHomotopy f g) (n : Int) (a : Homology X n) :
    mapHomology f n a = mapHomology g n a := by
  rcases H with ⟨h, hh⟩
  induction a using Quot.ind with
  | _ x =>
    apply Quot.sound
    refine ⟨(h n).toFun x.val, ?_⟩
    have hx := hh n x.val
    have hcyc : (X.d n).toFun x.val = (X.obj (n - 1)).zero := x.property
    rw [hcyc, abHom_map_zero] at hx
    dsimp only at hx
    have hcz : cast (congrArg (fun k => (Y.obj k).Carrier) (by omega : n - 1 + 1 = n))
        (Y.obj (n - 1 + 1)).zero = (Y.obj n).zero := castObj_zero Y (by omega)
    rw [hcz, ab_add_zero] at hx
    exact hx

private theorem part1 (X Y : ChainComplex) (heq : ChainHomotopyEquiv X Y) (n : Int) :
    Nonempty (HomologyIso X Y n) := by
  rcases heq with ⟨f, g, hgf, hfg⟩
  refine ⟨{
    toFun := mapHomology f n
    invFun := mapHomology g n
    left_inv := fun a => by
      rw [← mapHomology_comp, chainHomotopy_mapHomology_eq hgf, mapHomology_id]
    right_inv := fun b => by
      rw [← mapHomology_comp, chainHomotopy_mapHomology_eq hfg, mapHomology_id]
  }⟩

/-! ### Section 4: Part 2 — Additive functors preserve chain homotopy equivalence -/

private def applyFunctorMap (F : AddFunctor) {X Y : ChainComplex} (f : ChainMap X Y) :
    ChainMap (applyFunctor F X) (applyFunctor F Y) where
  f n := F.map (f.f n)
  comm n x := by
    dsimp [applyFunctor] at x ⊢
    rw [← F.map_comp, ← F.map_comp]
    have hcomp : AbHom.comp (Y.d n) (f.f n) = AbHom.comp (f.f (n - 1)) (X.d n) :=
      abHom_ext (f.comm n)
    rw [hcomp]

private theorem applyFunctor_chainHomotopy (F : AddFunctor) {X Y : ChainComplex}
    {f g : ChainMap X Y} (H : ChainHomotopy f g) :
    ChainHomotopy (applyFunctorMap F f) (applyFunctorMap F g) := by
  rcases H with ⟨h, hh⟩
  refine ⟨fun n => F.map (h n), ?_⟩
  intro n x
  dsimp only [applyFunctor, applyFunctorMap] at x ⊢
  let lhsHom : AbHom (X.obj n) (Y.obj n) := AbHom.add (f.f n) (AbHom.neg (g.f n))
  let term1 : AbHom (X.obj n) (Y.obj n) :=
    AbHom.comp (castHom Y (by omega : n + 1 - 1 = n)) (AbHom.comp (Y.d (n + 1)) (h n))
  let term2 : AbHom (X.obj n) (Y.obj n) :=
    AbHom.comp (castHom Y (by omega : n - 1 + 1 = n)) (AbHom.comp (h (n - 1)) (X.d n))
  let rhsHom : AbHom (X.obj n) (Y.obj n) := AbHom.add term1 term2
  have heq : lhsHom = rhsHom := abHom_ext (fun y => hh n y)
  have happ : (F.map lhsHom).toFun x = (F.map rhsHom).toFun x := by rw [heq]
  have hlhs : (F.map lhsHom).toFun x =
      (F.obj (Y.obj n)).add ((F.map (f.f n)).toFun x)
        ((F.obj (Y.obj n)).neg ((F.map (g.f n)).toFun x)) := by
    dsimp only [lhsHom]
    rw [F.map_add, F.map_neg]
  have hrhs : (F.map rhsHom).toFun x =
      (F.obj (Y.obj n)).add
        (castObj (applyFunctor F Y) (by omega : n + 1 - 1 = n)
          ((F.map (Y.d (n + 1))).toFun ((F.map (h n)).toFun x)))
        (castObj (applyFunctor F Y) (by omega : n - 1 + 1 = n)
          ((F.map (h (n - 1))).toFun ((F.map (X.d n)).toFun x))) := by
    dsimp only [rhsHom, term1, term2]
    rw [F.map_add, F.map_comp, F.map_comp, F.map_comp, F.map_comp,
      functor_map_castHom, functor_map_castHom]
  show (F.obj (Y.obj n)).add ((F.map (f.f n)).toFun x)
      ((F.obj (Y.obj n)).neg ((F.map (g.f n)).toFun x)) =
    (F.obj (Y.obj n)).add
      (castObj (applyFunctor F Y) (by omega : n + 1 - 1 = n)
        ((F.map (Y.d (n + 1))).toFun ((F.map (h n)).toFun x)))
      (castObj (applyFunctor F Y) (by omega : n - 1 + 1 = n)
        ((F.map (h (n - 1))).toFun ((F.map (X.d n)).toFun x)))
  rw [← hlhs, ← hrhs]
  exact happ

private theorem applyFunctor_chainHomotopyEquiv (F : AddFunctor) {X Y : ChainComplex}
    (heq : ChainHomotopyEquiv X Y) :
    ChainHomotopyEquiv (applyFunctor F X) (applyFunctor F Y) := by
  rcases heq with ⟨f, g, hgf, hfg⟩
  refine ⟨applyFunctorMap F f, applyFunctorMap F g, ?_, ?_⟩
  · have h1 := applyFunctor_chainHomotopy F hgf
    have hcomp : applyFunctorMap F (ChainMap.comp g f) =
        ChainMap.comp (applyFunctorMap F g) (applyFunctorMap F f) :=
      chainMap_ext (fun n => abHom_ext (fun x => F.map_comp (g.f n) (f.f n) x))
    have hid : applyFunctorMap F (ChainMap.id X) = ChainMap.id (applyFunctor F X) :=
      chainMap_ext (fun n => abHom_ext (fun x => F.map_id (X.obj n) x))
    rw [hcomp, hid] at h1
    exact h1
  · have h2 := applyFunctor_chainHomotopy F hfg
    have hcomp : applyFunctorMap F (ChainMap.comp f g) =
        ChainMap.comp (applyFunctorMap F f) (applyFunctorMap F g) :=
      chainMap_ext (fun n => abHom_ext (fun x => F.map_comp (f.f n) (g.f n) x))
    have hid : applyFunctorMap F (ChainMap.id Y) = ChainMap.id (applyFunctor F Y) :=
      chainMap_ext (fun n => abHom_ext (fun x => F.map_id (Y.obj n) x))
    rw [hcomp, hid] at h2
    exact h2

private theorem part2 (F : AddFunctor) (X Y : ChainComplex) (heq : ChainHomotopyEquiv X Y) :
    ChainHomotopyEquiv (applyFunctor F X) (applyFunctor F Y) ∧
    ∀ n : Int, Nonempty (HomologyIso (applyFunctor F X) (applyFunctor F Y) n) :=
  let hF := applyFunctor_chainHomotopyEquiv F heq
  ⟨hF, part1 (applyFunctor F X) (applyFunctor F Y) hF⟩

/-! ### Section 5: Part 3 — `resZ2Complex` vs `concZ2Complex` -/

private theorem resZ2Obj_zero_of_ne {n : Int} (h0 : n ≠ 0) (h1 : n ≠ 1) :
    resZ2Obj n = zeroAbGroup := by
  unfold resZ2Obj
  split
  · exact False.elim (h0 rfl)
  · exact False.elim (h1 rfl)
  · rfl

private theorem concZ2Obj_zero_of_ne {n : Int} (h0 : n ≠ 0) :
    concZ2Complex.obj n = zeroAbGroup := by
  unfold concZ2Complex
  dsimp
  split
  · exact False.elim (h0 rfl)
  · rfl

private theorem abGroup_eq_zero_trivial {A : AbGroup} (h : A = zeroAbGroup) (x : A.Carrier) :
    x = A.zero := by
  subst h
  cases x
  rfl

private theorem homology_subsingleton_of_cycles_eq (X : ChainComplex) (n : Int)
    (hc : ∀ x y : { z : (X.obj n).Carrier // IsCycle X n z }, x = y) :
    ∀ a b : Homology X n, a = b := by
  intro a b
  induction a using Quot.ind with
  | _ x =>
    induction b using Quot.ind with
    | _ y => rw [hc x y]

private theorem homology_zero_iso (X Y : ChainComplex) (n : Int)
    (hX : ∀ x : (X.obj n).Carrier, IsCycle X n x -> x = (X.obj n).zero)
    (hY : ∀ y : (Y.obj n).Carrier, IsCycle Y n y -> y = (Y.obj n).zero) :
    Nonempty (HomologyIso X Y n) := by
  let x0 : { z : (X.obj n).Carrier // IsCycle X n z } :=
    ⟨(X.obj n).zero, abHom_map_zero (X.d n)⟩
  let y0 : { z : (Y.obj n).Carrier // IsCycle Y n z } :=
    ⟨(Y.obj n).zero, abHom_map_zero (Y.d n)⟩
  have hXsub : ∀ a b : Homology X n, a = b :=
    homology_subsingleton_of_cycles_eq X n
      (fun u v => Subtype.ext (by rw [hX u.val u.property, hX v.val v.property]))
  have hYsub : ∀ a b : Homology Y n, a = b :=
    homology_subsingleton_of_cycles_eq Y n
      (fun u v => Subtype.ext (by rw [hY u.val u.property, hY v.val v.property]))
  exact ⟨{
    toFun := fun _ => Quot.mk (Homologous Y n) y0
    invFun := fun _ => Quot.mk (Homologous X n) x0
    left_inv := fun a => hXsub _ a
    right_inv := fun b => hYsub _ b
  }⟩

private theorem part3a (n : Int) : Nonempty (HomologyIso resZ2Complex concZ2Complex n) := by
  by_cases h0 : n = 0
  · subst h0
    let toFun : Homology resZ2Complex 0 -> Homology concZ2Complex 0 :=
      Quot.lift
        (fun x =>
          let xi : Int := x.val
          Quot.mk (Homologous concZ2Complex 0) ⟨(decide (xi % 2 ≠ 0) : Bool), rfl⟩)
        (by
          intro x y hxy
          rcases hxy with ⟨w, hw⟩
          let xi : Int := x.val
          let yi : Int := y.val
          let wi : Int := w
          have hEq : xi + (-yi) = wi + wi := hw
          have hmod : decide (xi % 2 ≠ 0) = decide (yi % 2 ≠ 0) := by
            by_cases hx : xi % 2 = 0
            · have hy : yi % 2 = 0 := by omega
              simp [hx, hy]
            · have hy : yi % 2 ≠ 0 := by omega
              simp [hx, hy]
          exact congrArg (Quot.mk (Homologous concZ2Complex 0)) (Subtype.ext hmod))
    let invFun : Homology concZ2Complex 0 -> Homology resZ2Complex 0 :=
      Quot.lift
        (fun b =>
          let bi : Bool := b.val
          Quot.mk (Homologous resZ2Complex 0) ⟨(if bi then (1 : Int) else (0 : Int)), rfl⟩)
        (by
          intro a b hab
          rcases hab with ⟨_, hw⟩
          let ai : Bool := a.val
          let bi : Bool := b.val
          have hxor : xor ai bi = false := hw
          have hEq : ai = bi := by
            cases ha : ai <;> cases hb : bi <;> simp [ha, hb] at hxor <;> rfl
          exact congrArg (Quot.mk (Homologous resZ2Complex 0))
            (Subtype.ext (by show (if ai then (1 : Int) else (0 : Int)) = (if bi then (1 : Int) else (0 : Int)); rw [hEq])))
    refine ⟨{
      toFun := toFun
      invFun := invFun
      left_inv := fun a => by
        induction a using Quot.ind with
        | _ x =>
          apply Quot.sound
          let xi : Int := x.val
          refine ⟨(-(xi / 2) : Int), ?_⟩
          show (if decide (xi % 2 ≠ 0) then (1 : Int) else (0 : Int)) + (-xi) =
            (-(xi / 2)) + (-(xi / 2))
          by_cases hx : xi % 2 = 0
          · simp [hx]; omega
          · simp [hx]; omega
      right_inv := fun b => by
        induction b using Quot.ind with
        | _ y =>
          let yi : Bool := y.val
          cases hy : yi
          · have : y = ⟨false, y.property⟩ := Subtype.ext hy
            rw [this]; rfl
          · have : y = ⟨true, y.property⟩ := Subtype.ext hy
            rw [this]; rfl
    }⟩
  · by_cases h1 : n = 1
    · subst h1
      apply homology_zero_iso
      · intro x hx
        let xi : Int := x
        have hxx : xi + xi = 0 := hx
        show xi = 0
        omega
      · intro y _
        cases y; rfl
    · apply homology_zero_iso
      · intro x _
        exact abGroup_eq_zero_trivial (resZ2Obj_zero_of_ne h0 h1) x
      · intro y _
        exact abGroup_eq_zero_trivial (concZ2Obj_zero_of_ne h0) y

private theorem hom_zmod2_int_zero (g : AbHom zmod2AbGroup intAbGroup) (b : Bool) :
    g.toFun b = intAbGroup.zero := by
  cases b
  · exact abHom_map_zero g
  · let v : Int := g.toFun true
    have h2 : v + v = 0 := by
      have hadd := g.map_add true true
      have hz : g.toFun false = intAbGroup.zero := abHom_map_zero g
      have h3 : g.toFun false = intAbGroup.add (g.toFun true) (g.toFun true) := hadd
      rw [hz] at h3
      exact h3.symm
    show v = 0
    omega

private theorem part3b : ¬ ChainHomotopyEquiv resZ2Complex concZ2Complex := by
  rintro ⟨f, g, _, ⟨h, hh⟩⟩
  have h0 := hh 0 true
  dsimp only at h0
  have hg : (g.f 0).toFun true = (resZ2Complex.obj 0).zero := hom_zmod2_int_zero (g.f 0) true
  have hfg : (f.f 0).toFun ((g.f 0).toFun true) = (concZ2Complex.obj 0).zero := by
    rw [hg]
    exact abHom_map_zero (f.f 0)
  have hd1 : (concZ2Complex.d (0 + 1)).toFun ((h 0).toFun true) = (concZ2Complex.obj (0 + 1 - 1)).zero := rfl
  have hd0 : (concZ2Complex.d 0).toFun true = (concZ2Complex.obj (0 - 1)).zero := rfl
  have hh0 : (h (0 - 1)).toFun ((concZ2Complex.d 0).toFun true) =
      (concZ2Complex.obj (0 - 1 + 1)).zero := by
    rw [hd0]
    exact abHom_map_zero (h (0 - 1))
  have hc1 : castObj concZ2Complex (by omega : (0 : Int) + 1 - 1 = 0)
      ((concZ2Complex.d (0 + 1)).toFun ((h 0).toFun true)) = (concZ2Complex.obj 0).zero := by
    rw [hd1]
    exact castObj_zero concZ2Complex (by omega)
  have hc2 : castObj concZ2Complex (by omega : (0 : Int) - 1 + 1 = 0)
      ((h (0 - 1)).toFun ((concZ2Complex.d 0).toFun true)) = (concZ2Complex.obj 0).zero := by
    rw [hh0]
    exact castObj_zero concZ2Complex (by omega)
  change (concZ2Complex.obj 0).add ((f.f 0).toFun ((g.f 0).toFun true))
      ((concZ2Complex.obj 0).neg true) =
    (concZ2Complex.obj 0).add
      (castObj concZ2Complex (by omega : (0 : Int) + 1 - 1 = 0)
        ((concZ2Complex.d (0 + 1)).toFun ((h 0).toFun true)))
      (castObj concZ2Complex (by omega : (0 : Int) - 1 + 1 = 0)
        ((h (0 - 1)).toFun ((concZ2Complex.d 0).toFun true))) at h0
  rw [hfg, hc1, hc2] at h0
  cases h0

private theorem part3c :
    ¬ Nonempty (HomologyIso (applyFunctor torsion2Functor resZ2Complex)
      (applyFunctor torsion2Functor concZ2Complex) 0) := by
  rintro ⟨e⟩
  let X := applyFunctor torsion2Functor resZ2Complex
  let Y := applyFunctor torsion2Functor concZ2Complex
  have hXsub : ∀ a b : Homology X 0, a = b := by
    apply homology_subsingleton_of_cycles_eq
    intro u v
    apply Subtype.ext
    apply Subtype.ext
    let ui : Int := u.val.val
    let vi : Int := v.val.val
    have hu : ui + ui = 0 := u.val.property
    have hv : vi + vi = 0 := v.val.property
    show ui = vi
    omega
  let c0 : { z : (Y.obj 0).Carrier // IsCycle Y 0 z } := ⟨⟨false, rfl⟩, rfl⟩
  let c1 : { z : (Y.obj 0).Carrier // IsCycle Y 0 z } := ⟨⟨true, rfl⟩, rfl⟩
  let readBool : Homology Y 0 -> Bool :=
    Quot.lift (fun c => c.val.val) (by
      intro x y hxy
      rcases hxy with ⟨w, hw⟩
      have hval : xor x.val.val y.val.val = false := congrArg Subtype.val hw
      cases hx : x.val.val <;> cases hy : y.val.val <;> simp [hx, hy] at hval <;> rfl)
  have hneq : Quot.mk (Homologous Y 0) c0 ≠ Quot.mk (Homologous Y 0) c1 := by
    intro heq
    have hb := congrArg readBool heq
    cases hb
  have heq_inv : e.invFun (Quot.mk (Homologous Y 0) c0) =
      e.invFun (Quot.mk (Homologous Y 0) c1) := hXsub _ _
  have heq_out : Quot.mk (Homologous Y 0) c0 = Quot.mk (Homologous Y 0) c1 := by
    rw [← e.right_inv (Quot.mk (Homologous Y 0) c0),
      ← e.right_inv (Quot.mk (Homologous Y 0) c1), heq_inv]
  exact hneq heq_out

/-! ### Section 6: Part 4 — Projective bounded-below complexes & Whitehead lifting -/

private def cycleGroup (Q : ChainComplex) (n : Int) : AbGroup where
  Carrier := { z : (Q.obj n).Carrier // IsCycle Q n z }
  zero := ⟨(Q.obj n).zero, abHom_map_zero (Q.d n)⟩
  add x y := ⟨(Q.obj n).add x.val y.val, by
    show (Q.d n).toFun ((Q.obj n).add x.val y.val) = (Q.obj (n - 1)).zero
    rw [(Q.d n).map_add, x.property, y.property, (Q.obj (n - 1)).zero_add]⟩
  neg x := ⟨(Q.obj n).neg x.val, by
    show (Q.d n).toFun ((Q.obj n).neg x.val) = (Q.obj (n - 1)).zero
    rw [abHom_map_neg, x.property, ab_neg_zero]⟩
  add_assoc x y z := Subtype.ext ((Q.obj n).add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext ((Q.obj n).zero_add x.val)
  add_comm x y := Subtype.ext ((Q.obj n).add_comm x.val y.val)
  add_left_neg x := Subtype.ext ((Q.obj n).add_left_neg x.val)

private def dToCycle (Q : ChainComplex) (n : Int) :
    AbHom (Q.obj (n + 1)) (cycleGroup Q n) where
  toFun w := ⟨castObj Q (by omega : n + 1 - 1 = n) ((Q.d (n + 1)).toFun w), by
    show (Q.d n).toFun (castObj Q (by omega : n + 1 - 1 = n) ((Q.d (n + 1)).toFun w)) =
      (Q.obj (n - 1)).zero
    rw [castObj_d, Q.d_comp_d, castObj_zero]⟩
  map_add a b := Subtype.ext (by
    show castObj Q (by omega : n + 1 - 1 = n) ((Q.d (n + 1)).toFun ((Q.obj (n + 1)).add a b)) =
      (Q.obj n).add (castObj Q (by omega : n + 1 - 1 = n) ((Q.d (n + 1)).toFun a))
        (castObj Q (by omega : n + 1 - 1 = n) ((Q.d (n + 1)).toFun b))
    rw [(Q.d (n + 1)).map_add, castObj_add])

private theorem dToCycle_surj (Q : ChainComplex) (hQ : IsAcyclic Q) (n : Int)
    (z : (cycleGroup Q n).Carrier) :
    ∃ w : (Q.obj (n + 1)).Carrier, (dToCycle Q n).toFun w = z := by
  rcases hQ n z.val z.property with ⟨w, hw⟩
  exact ⟨w, Subtype.ext hw⟩

private noncomputable def liftZero (P Q : ChainComplex) (f : ChainMap P Q)
    (hP : IsBoundedBelowProjective P) (hQ : IsAcyclic Q) :
    { h : AbHom (P.obj 0) (Q.obj 1) //
      ∀ x : (P.obj 0).Carrier,
        castObj Q (by omega : (0 : Int) + 1 - 1 = 0) ((Q.d 1).toFun (h.toFun x)) =
          (f.f 0).toFun x } := by
  let f0 : AbHom (P.obj 0) (cycleGroup Q 0) := {
    toFun := fun x => ⟨(f.f 0).toFun x, by
      show (Q.d 0).toFun ((f.f 0).toFun x) = (Q.obj (0 - 1)).zero
      rw [f.comm, hP.1 (0 - 1) (by omega) ((P.d 0).toFun x), abHom_map_zero]⟩
    map_add := fun a b => Subtype.ext ((f.f 0).map_add a b)
  }
  have hex := hP.2 0 (Q.obj 1) (cycleGroup Q 0) (dToCycle Q 0) f0 (dToCycle_surj Q hQ 0)
  exact ⟨Classical.choose hex, fun x => congrArg Subtype.val (Classical.choose_spec hex x)⟩

private noncomputable def liftSucc (P Q : ChainComplex) (f : ChainMap P Q)
    (hP : IsBoundedBelowProjective P) (hQ : IsAcyclic Q) (k : Nat)
    (hk : AbHom (P.obj (k : Int)) (Q.obj ((k : Int) + 1)))
    (hk_cyc : ∀ y : (P.obj (k : Int)).Carrier, IsCycle P (k : Int) y ->
      castObj Q (by omega : (k : Int) + 1 - 1 = (k : Int))
        ((Q.d ((k : Int) + 1)).toFun (hk.toFun y)) = (f.f (k : Int)).toFun y) :
    { h : AbHom (P.obj ((k + 1 : Nat) : Int)) (Q.obj (((k + 1 : Nat) : Int) + 1)) //
      ∀ x : (P.obj ((k + 1 : Nat) : Int)).Carrier,
        castObj Q (by omega : ((k + 1 : Nat) : Int) + 1 - 1 = ((k + 1 : Nat) : Int))
          ((Q.d (((k + 1 : Nat) : Int) + 1)).toFun (h.toFun x)) =
        (Q.obj ((k + 1 : Nat) : Int)).add ((f.f ((k + 1 : Nat) : Int)).toFun x)
          ((Q.obj ((k + 1 : Nat) : Int)).neg
            (castObj Q (by omega : (k : Int) + 1 = ((k + 1 : Nat) : Int))
              (hk.toFun (castObj P (by omega : ((k + 1 : Nat) : Int) - 1 = (k : Int))
                ((P.d ((k + 1 : Nat) : Int)).toFun x))))) } := by
  let n : Int := ((k + 1 : Nat) : Int)
  have hkn : (k : Int) + 1 = n := by omega
  have hnk : n - 1 = (k : Int) := by omega
  let prevHom : AbHom (P.obj n) (Q.obj n) :=
    AbHom.comp (castHom Q hkn)
      (AbHom.comp hk (AbHom.comp (castHom P hnk) (P.d n)))
  let remHom : AbHom (P.obj n) (Q.obj n) := AbHom.add (f.f n) (AbHom.neg prevHom)
  let rCyc : AbHom (P.obj n) (cycleGroup Q n) := {
    toFun := fun x => ⟨remHom.toFun x, by
      show (Q.d n).toFun ((Q.obj n).add ((f.f n).toFun x) ((Q.obj n).neg (prevHom.toFun x))) =
        (Q.obj (n - 1)).zero
      rw [(Q.d n).map_add, abHom_map_neg]
      let y : (P.obj (k : Int)).Carrier := castObj P hnk ((P.d n).toFun x)
      have hy_cyc : IsCycle P (k : Int) y := by
        show (P.d (k : Int)).toFun (castObj P hnk ((P.d n).toFun x)) = (P.obj ((k : Int) - 1)).zero
        rw [castObj_d, P.d_comp_d, castObj_zero]
      have h1 : (Q.d n).toFun ((f.f n).toFun x) =
          castObj Q hnk.symm ((f.f (k : Int)).toFun y) := by
        rw [f.comm]
        have hback : (P.d n).toFun x = castObj P hnk.symm y := by
          dsimp [y]
          rw [castObj_comp]
          rfl
        rw [hback, castObj_chainMap]
      have h2 : (Q.d n).toFun (prevHom.toFun x) =
          castObj Q hnk.symm ((f.f (k : Int)).toFun y) := by
        change (Q.d n).toFun (castObj Q hkn (hk.toFun y)) = _
        rw [castObj_d]
        have h3 := hk_cyc y hy_cyc
        rw [← h3, castObj_comp]
      rw [h1, h2, ab_add_right_neg]⟩
    map_add := fun a b => Subtype.ext (remHom.map_add a b)
  }
  have hex := hP.2 n (Q.obj (n + 1)) (cycleGroup Q n) (dToCycle Q n) rCyc (dToCycle_surj Q hQ n)
  exact ⟨Classical.choose hex, fun x => congrArg Subtype.val (Classical.choose_spec hex x)⟩

private noncomputable def liftRec (P Q : ChainComplex) (f : ChainMap P Q)
    (hP : IsBoundedBelowProjective P) (hQ : IsAcyclic Q) :
    (k : Nat) ->
      { h : AbHom (P.obj (k : Int)) (Q.obj ((k : Int) + 1)) //
        ∀ y : (P.obj (k : Int)).Carrier, IsCycle P (k : Int) y ->
          castObj Q (by omega : (k : Int) + 1 - 1 = (k : Int))
            ((Q.d ((k : Int) + 1)).toFun (h.toFun y)) = (f.f (k : Int)).toFun y }
  | 0 => ⟨(liftZero P Q f hP hQ).val, fun y _ => (liftZero P Q f hP hQ).property y⟩
  | k + 1 =>
    let prev := liftRec P Q f hP hQ k
    let step := liftSucc P Q f hP hQ k prev.val prev.property
    ⟨step.val, fun y hy => by
      have hs := step.property y
      have hd0 : (P.d ((k + 1 : Nat) : Int)).toFun y = (P.obj (((k + 1 : Nat) : Int) - 1)).zero := hy
      rw [hd0, castObj_zero, abHom_map_zero, castObj_zero, ab_neg_zero, ab_add_zero] at hs
      exact hs⟩

private theorem part4a (P Q : ChainComplex) (f : ChainMap P Q)
    (hP : IsBoundedBelowProjective P) (hQ : IsAcyclic Q) :
    ChainHomotopy f (ChainMap.zero P Q) := by
  let h : ∀ n : Int, AbHom (P.obj n) (Q.obj (n + 1)) := fun n =>
    match n with
    | Int.ofNat k => (liftRec P Q f hP hQ k).val
    | Int.negSucc _ => AbHom.zero _ _
  refine ⟨h, ?_⟩
  intro n x
  match n with
  | Int.negSucc k =>
    have hlt : Int.negSucc k < 0 := Int.negSucc_lt_zero k
    have hx0 : x = (P.obj (Int.negSucc k)).zero := hP.1 (Int.negSucc k) hlt x
    rw [hx0, abHom_map_zero, abHom_map_zero, abHom_map_zero, ab_neg_zero, ab_add_zero]
    have h1 : (h (Int.negSucc k)).toFun (P.obj (Int.negSucc k)).zero =
        (Q.obj (Int.negSucc k + 1)).zero := abHom_map_zero _
    have h2 : (h (Int.negSucc k - 1)).toFun (P.obj (Int.negSucc k - 1)).zero =
        (Q.obj (Int.negSucc k - 1 + 1)).zero := abHom_map_zero _
    show (Q.obj (Int.negSucc k)).zero =
      (Q.obj (Int.negSucc k)).add
        (castObj Q (by omega) ((Q.d (Int.negSucc k + 1)).toFun ((h (Int.negSucc k)).toFun (P.obj (Int.negSucc k)).zero)))
        (castObj Q (by omega) ((h (Int.negSucc k - 1)).toFun (P.obj (Int.negSucc k - 1)).zero))
    rw [h1, h2, abHom_map_zero, castObj_zero, castObj_zero, (Q.obj _).zero_add]
  | Int.ofNat 0 =>
    have hz := (liftZero P Q f hP hQ).property x
    have hprev : (h ((0 : Int) - 1)).toFun ((P.d 0).toFun x) = (Q.obj ((0 : Int) - 1 + 1)).zero :=
      rfl
    show (Q.obj 0).add ((f.f 0).toFun x) ((Q.obj 0).neg (Q.obj 0).zero) =
      (Q.obj 0).add
        (castObj Q (by omega : (0 : Int) + 1 - 1 = 0) ((Q.d 1).toFun ((liftZero P Q f hP hQ).val.toFun x)))
        (castObj Q (by omega : (0 : Int) - 1 + 1 = 0) ((h ((0 : Int) - 1)).toFun ((P.d 0).toFun x)))
    rw [hz, hprev, castObj_zero, ab_neg_zero, ab_add_zero]
  | Int.ofNat (k + 1) =>
    let prev := liftRec P Q f hP hQ k
    have hs := (liftSucc P Q f hP hQ k prev.val prev.property).property x
    have hsub : (Q.obj ((k + 1 : Nat) : Int)).add ((f.f ((k + 1 : Nat) : Int)).toFun x)
        ((Q.obj ((k + 1 : Nat) : Int)).neg (Q.obj ((k + 1 : Nat) : Int)).zero) =
        (f.f ((k + 1 : Nat) : Int)).toFun x := by
      rw [ab_neg_zero, ab_add_zero]
    have hcast : ∀ {m1 m2 : Int} (hm : m1 = m2) (u : (P.obj m1).Carrier),
        (h m1).toFun u = castObj Q (by omega : m2 + 1 = m1 + 1) ((h m2).toFun (castObj P hm u)) := by
      intro m1 m2 hm u
      subst hm
      rfl
    have hback : (h (((k + 1 : Nat) : Int) - 1)).toFun ((P.d ((k + 1 : Nat) : Int)).toFun x) =
        castObj Q (by omega : (k : Int) + 1 = ((k + 1 : Nat) : Int) - 1 + 1)
          (prev.val.toFun (castObj P (by omega : ((k + 1 : Nat) : Int) - 1 = (k : Int))
            ((P.d ((k + 1 : Nat) : Int)).toFun x))) :=
      hcast (by omega : ((k + 1 : Nat) : Int) - 1 = (k : Int)) ((P.d ((k + 1 : Nat) : Int)).toFun x)
    show (Q.obj ((k + 1 : Nat) : Int)).add ((f.f ((k + 1 : Nat) : Int)).toFun x)
        ((Q.obj ((k + 1 : Nat) : Int)).neg (Q.obj ((k + 1 : Nat) : Int)).zero) =
      (Q.obj ((k + 1 : Nat) : Int)).add
        (castObj Q (by omega) ((Q.d (((k + 1 : Nat) : Int) + 1)).toFun ((liftRec P Q f hP hQ (k + 1)).val.toFun x)))
        (castObj Q (by omega) ((h (((k + 1 : Nat) : Int) - 1)).toFun ((P.d ((k + 1 : Nat) : Int)).toFun x)))
    rw [hsub, hback, castObj_comp]
    have hstep : (liftRec P Q f hP hQ (k + 1)).val =
        (liftSucc P Q f hP hQ k prev.val prev.property).val := rfl
    rw [hstep]
    exact ((ab_sub_eq_iff (Q.obj ((k + 1 : Nat) : Int)) _ _ _).mp hs.symm)

private theorem chainHomotopy_symm {X Y : ChainComplex} {f g : ChainMap X Y}
    (H : ChainHomotopy f g) : ChainHomotopy g f := by
  rcases H with ⟨h, hh⟩
  refine ⟨fun n => AbHom.neg (h n), ?_⟩
  intro n x
  have h1 := hh n x
  have hneg := congrArg (Y.obj n).neg h1
  rw [ab_neg_add, ab_neg_neg, (Y.obj n).add_comm] at hneg
  rw [ab_neg_add] at hneg
  have ht1 : (Y.obj n).neg (castObj Y (by omega : n + 1 - 1 = n) ((Y.d (n + 1)).toFun ((h n).toFun x))) =
      castObj Y (by omega : n + 1 - 1 = n) ((Y.d (n + 1)).toFun ((AbHom.neg (h n)).toFun x)) := by
    rw [← castObj_neg, ← abHom_map_neg]
    rfl
  have ht2 : (Y.obj n).neg (castObj Y (by omega : n - 1 + 1 = n) ((h (n - 1)).toFun ((X.d n).toFun x))) =
      castObj Y (by omega : n - 1 + 1 = n) ((AbHom.neg (h (n - 1))).toFun ((X.d n).toFun x)) := by
    rw [← castObj_neg]
    rfl
  change (Y.obj n).add ((g.f n).toFun x) ((Y.obj n).neg ((f.f n).toFun x)) =
    (Y.obj n).add
      (castObj Y (by omega : n + 1 - 1 = n) ((Y.d (n + 1)).toFun ((AbHom.neg (h n)).toFun x)))
      (castObj Y (by omega : n - 1 + 1 = n) ((AbHom.neg (h (n - 1))).toFun ((X.d n).toFun x)))
  rw [← ht1, ← ht2]
  exact hneg

private theorem part4b (P : ChainComplex) (hP : IsBoundedBelowProjective P) (hA : IsAcyclic P) :
    ChainHomotopyEquiv P zeroComplex := by
  refine ⟨ChainMap.zero P zeroComplex, ChainMap.zero zeroComplex P, ?_, ?_⟩
  · have hcomp : ChainMap.comp (ChainMap.zero zeroComplex P) (ChainMap.zero P zeroComplex) =
        ChainMap.zero P P :=
      chainMap_ext (fun _ => abHom_ext (fun _ => rfl))
    rw [hcomp]
    exact chainHomotopy_symm (part4a P P (ChainMap.id P) hP hA)
  · refine ⟨fun n => AbHom.zero (zeroComplex.obj n) (zeroComplex.obj (n + 1)), ?_⟩
    intro _ _
    rfl

private def nsmul (A : AbGroup) (a : A.Carrier) : Nat -> A.Carrier
  | 0 => A.zero
  | n + 1 => A.add (nsmul A a n) a

private theorem map_nsmul {A B : AbGroup} (p : AbHom A B) (a : A.Carrier) (n : Nat) :
    p.toFun (nsmul A a n) = nsmul B (p.toFun a) n := by
  induction n with
  | zero => exact abHom_map_zero p
  | succ k ih =>
    show p.toFun (A.add (nsmul A a k) a) = B.add (nsmul B (p.toFun a) k) (p.toFun a)
    rw [p.map_add, ih]

private def zsmul (A : AbGroup) (a : A.Carrier) : Int -> A.Carrier
  | Int.ofNat n => nsmul A a n
  | Int.negSucc n => A.neg (nsmul A a (n + 1))

private theorem zsmul_add_one (A : AbGroup) (a : A.Carrier) (x : Int) :
    zsmul A a (x + 1) = A.add (zsmul A a x) a := by
  cases x with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      show A.zero = A.add (A.neg (A.add A.zero a)) a
      rw [A.zero_add, A.add_left_neg]
    | succ k =>
      show A.neg (nsmul A a (k + 1)) = A.add (A.neg (A.add (nsmul A a (k + 1)) a)) a
      rw [ab_neg_add, A.add_assoc, A.add_left_neg, ab_add_zero]

private theorem zsmul_sub_one (A : AbGroup) (a : A.Carrier) (x : Int) :
    zsmul A a (x - 1) = A.add (zsmul A a x) (A.neg a) := by
  have h := zsmul_add_one A a (x - 1)
  have hx : x - 1 + 1 = x := by omega
  rw [hx] at h
  exact ((ab_sub_eq_iff A (zsmul A a x) a (zsmul A a (x - 1))).mpr h).symm

private theorem zsmul_add (A : AbGroup) (a : A.Carrier) (x y : Int) :
    zsmul A a (x + y) = A.add (zsmul A a x) (zsmul A a y) := by
  cases y with
  | ofNat n =>
    induction n with
    | zero =>
      have hx : x + (0 : Int) = x := by omega
      change zsmul A a (x + (0 : Int)) = A.add (zsmul A a x) A.zero
      rw [hx]
      exact (ab_add_zero A _).symm
    | succ k ih =>
      have hx : x + ((k + 1 : Nat) : Int) = (x + (k : Int)) + 1 := by omega
      have ih' : zsmul A a (x + (k : Int)) = A.add (zsmul A a x) (nsmul A a k) := ih
      change zsmul A a (x + ((k + 1 : Nat) : Int)) = A.add (zsmul A a x) (A.add (nsmul A a k) a)
      rw [hx, zsmul_add_one, ih', A.add_assoc]
  | negSucc n =>
    induction n with
    | zero =>
      have hx : x + Int.negSucc 0 = x - 1 := by omega
      rw [hx, zsmul_sub_one]
      show A.add (zsmul A a x) (A.neg a) = A.add (zsmul A a x) (A.neg (A.add A.zero a))
      rw [A.zero_add]
    | succ k ih =>
      have hx : x + Int.negSucc (k + 1) = (x + Int.negSucc k) - 1 := by omega
      rw [hx, zsmul_sub_one, ih, A.add_assoc]
      show A.add (zsmul A a x) (A.add (A.neg (nsmul A a (k + 1))) (A.neg a)) =
        A.add (zsmul A a x) (A.neg (A.add (nsmul A a (k + 1)) a))
      rw [ab_neg_add]

private theorem map_zsmul {A B : AbGroup} (p : AbHom A B) (a : A.Carrier) (x : Int) :
    p.toFun (zsmul A a x) = zsmul B (p.toFun a) x := by
  cases x with
  | ofNat n => exact map_nsmul p a n
  | negSucc n =>
    show p.toFun (A.neg (nsmul A a (n + 1))) = B.neg (nsmul B (p.toFun a) (n + 1))
    rw [abHom_map_neg, map_nsmul]

private theorem intHom_eq_nsmul {B : AbGroup} (f : AbHom intAbGroup B) (n : Nat) :
    f.toFun (n : Int) = nsmul B (f.toFun (1 : Int)) n := by
  induction n with
  | zero => exact abHom_map_zero f
  | succ k ih =>
    have h1 : (((k + 1 : Nat) : Int) : intAbGroup.Carrier) = intAbGroup.add (k : Int) (1 : Int) := by
      show ((k + 1 : Nat) : Int) = (k : Int) + 1; omega
    have h2 : f.toFun (((k + 1 : Nat) : Int) : intAbGroup.Carrier) =
        B.add (f.toFun (k : Int)) (f.toFun (1 : Int)) := by
      rw [h1]
      exact f.map_add (k : Int) (1 : Int)
    show f.toFun (((k + 1 : Nat) : Int) : intAbGroup.Carrier) =
      B.add (nsmul B (f.toFun (1 : Int)) k) (f.toFun (1 : Int))
    rw [h2, ih]

private theorem intHom_eq_zsmul {B : AbGroup} (f : AbHom intAbGroup B) (x : Int) :
    f.toFun x = zsmul B (f.toFun (1 : Int)) x := by
  cases x with
  | ofNat n => exact intHom_eq_nsmul f n
  | negSucc n =>
    have h1 : (Int.negSucc n : intAbGroup.Carrier) = intAbGroup.neg ((n + 1 : Nat) : Int) := by
      show Int.negSucc n = -((n + 1 : Nat) : Int); omega
    have h2 : f.toFun (Int.negSucc n : intAbGroup.Carrier) =
        B.neg (f.toFun ((n + 1 : Nat) : Int)) := by
      rw [h1]
      exact abHom_map_neg f ((n + 1 : Nat) : Int)
    show f.toFun (Int.negSucc n : intAbGroup.Carrier) =
      B.neg (nsmul B (f.toFun (1 : Int)) (n + 1))
    rw [h2, intHom_eq_nsmul f (n + 1)]

private theorem part4c : IsProjective intAbGroup := by
  intro A B p f hsurj
  rcases hsurj (f.toFun (1 : Int)) with ⟨a0, ha0⟩
  let g : AbHom intAbGroup A := {
    toFun := fun x => zsmul A a0 x
    map_add := fun x y => zsmul_add A a0 x y
  }
  refine ⟨g, ?_⟩
  intro x
  let xi : Int := x
  change p.toFun (zsmul A a0 xi) = f.toFun xi
  rw [map_zsmul, ha0, ← intHom_eq_zsmul]

private theorem part4d : ¬ IsProjective zmod2AbGroup := by
  intro hproj
  let p : AbHom intAbGroup zmod2AbGroup := {
    toFun := fun x =>
      let xi : Int := x
      decide (xi % 2 ≠ 0)
    map_add := fun x y => by
      let xi : Int := x
      let yi : Int := y
      show decide ((xi + yi) % 2 ≠ 0) = xor (decide (xi % 2 ≠ 0)) (decide (yi % 2 ≠ 0))
      by_cases hx : xi % 2 = 0 <;> by_cases hy : yi % 2 = 0
      · have hxy : (xi + yi) % 2 = 0 := by omega
        simp [hx, hy, hxy]
      · have hxy : (xi + yi) % 2 ≠ 0 := by omega
        simp [hx, hy, hxy]
      · have hxy : (xi + yi) % 2 ≠ 0 := by omega
        simp [hx, hy, hxy]
      · have hxy : (xi + yi) % 2 = 0 := by omega
        simp [hx, hy, hxy]
  }
  have hsurj : ∀ b : zmod2AbGroup.Carrier, ∃ x : intAbGroup.Carrier, p.toFun x = b := by
    intro b
    cases b
    · exact ⟨(0 : Int), rfl⟩
    · exact ⟨(1 : Int), rfl⟩
  rcases hproj intAbGroup zmod2AbGroup p (AbHom.id zmod2AbGroup) hsurj with ⟨g, hg⟩
  have htrue := hg true
  have hg0 : g.toFun true = intAbGroup.zero := hom_zmod2_int_zero g true
  rw [hg0] at htrue
  cases htrue

/-! ### Main Theorem -/

theorem main :
    (∀ (X Y : ChainComplex), ChainHomotopyEquiv X Y ->
      ∀ n : Int, Nonempty (HomologyIso X Y n)) ∧
    (∀ (F : AddFunctor) (X Y : ChainComplex), ChainHomotopyEquiv X Y ->
      ChainHomotopyEquiv (applyFunctor F X) (applyFunctor F Y) ∧
      ∀ n : Int, Nonempty (HomologyIso (applyFunctor F X) (applyFunctor F Y) n)) ∧
    ((∀ n : Int, Nonempty (HomologyIso resZ2Complex concZ2Complex n)) ∧
      ¬ ChainHomotopyEquiv resZ2Complex concZ2Complex ∧
      ¬ Nonempty (HomologyIso (applyFunctor torsion2Functor resZ2Complex)
        (applyFunctor torsion2Functor concZ2Complex) 0)) ∧
    ((∀ (P Q : ChainComplex) (f : ChainMap P Q),
        IsBoundedBelowProjective P -> IsAcyclic Q ->
        ChainHomotopy f (ChainMap.zero P Q)) ∧
      (∀ P : ChainComplex,
        IsBoundedBelowProjective P -> IsAcyclic P ->
        ChainHomotopyEquiv P zeroComplex) ∧
      IsProjective intAbGroup ∧ ¬ IsProjective zmod2AbGroup) :=
  ⟨part1, part2, ⟨part3a, part3b, part3c⟩, ⟨part4a, part4b, part4c, part4d⟩⟩

end OMA.P_mo_435414

theorem OMA.solution : type_of% @OMA.S_mo_435414.main :=
  OMA.P_mo_435414.main
