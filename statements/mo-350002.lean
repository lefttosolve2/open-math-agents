import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_350002

/-!
# Bar / Singular Functor and Quotients by Cofibrations (MO-350002)

Given a cosimplicial object `U : Δ → C` in a category `C` with terminal object `*`
and pushouts, the singular functor `S_U : C → sSet` is defined by
`S_U(c)_n = Hom_C(U_n, c)`. For a morphism `i : A → X`, defining `X / A` as the
pushout of `* ← A → X`, there is a canonical comparison map
`η : S_U(X) / S_U(A) → S_U(X / A)`.

We formalize:
1. The simplex category `Δ`, simplicial sets `sSet`, levelwise quotient pushouts
   `Y / B` in `sSet`, the singular functor `S_U`, preservation of monomorphisms,
   and existence-uniqueness of the comparison map `η : S_U(X) / S_U(A) → S_U(X / A)`.
2. Sufficient conditions for `η` to be a weak equivalence:
   (a) General Quillen-equivalence / gluing theorem for an adjunction `L ⊣ S_U`:
       `L` automatically preserves pushouts, the adjoint transpose of `η` is the
       pushout map induced by `(L(*) → *, ε_A, ε_X)`, and gluing + Quillen
       equivalence reflection yield that `η` is a weak equivalence.
   (b) Concrete positive witness: for `C = sSet` and `U = Δ^•` (the standard
       cosimplicial simplex), `η` is an isomorphism of simplicial sets for every
       monomorphism `A ↪ X`.
3. Necessity of restrictions on `U` via two concrete counterexamples where `π_0(η)`
   fails to be a bijection:
   (a) Disconnected `U_0`: `C = Set`, constant `U_n = Bool`, `Bool ↪ Bool ⊕ PUnit`
       (`π_0(η)` is not injective).
   (b) Contractible but non-resolution `U`: `C = sSet`, constant `U_n = Λ^2_1`,
       `∂Δ^1 ↪ Δ^1` with quotient `S^1` (`π_0(η)` is not surjective).
-/

/-! ## Categories, Terminal Objects, Monomorphisms, and Pushouts -/

structure RawCat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z

structure IsCat (C : RawCat) : Prop where
  id_comp : ∀ {X Y : C.Obj} (f : C.Hom X Y), C.comp (C.id Y) f = f
  comp_id : ∀ {X Y : C.Obj} (f : C.Hom X Y), C.comp f (C.id X) = f
  comp_assoc : ∀ {W X Y Z : C.Obj} (h : C.Hom Y Z) (g : C.Hom X Y) (f : C.Hom W X),
    C.comp (C.comp h g) f = C.comp h (C.comp g f)

def IsTerminal (C : RawCat) (T : C.Obj) : Prop :=
  ∀ X : C.Obj, ∃ t : C.Hom X T, ∀ t' : C.Hom X T, t' = t

def IsMono {C : RawCat} {A X : C.Obj} (i : C.Hom A X) : Prop :=
  ∀ (W : C.Obj) (u v : C.Hom W A), C.comp i u = C.comp i v → u = v

def IsPushout {C : RawCat} {A B X P : C.Obj}
    (f : C.Hom A B) (g : C.Hom A X) (iB : C.Hom B P) (iX : C.Hom X P) : Prop :=
  C.comp iB f = C.comp iX g ∧
  ∀ (Z : C.Obj) (uB : C.Hom B Z) (uX : C.Hom X Z),
    C.comp uB f = C.comp uX g →
    ∃ u : C.Hom P Z,
      (C.comp u iB = uB ∧ C.comp u iX = uX) ∧
      ∀ v : C.Hom P Z, (C.comp v iB = uB ∧ C.comp v iX = uX) → v = u

/-! ## The Simplex Category Δ and Simplicial Sets -/

structure DeltaHom (m n : Nat) where
  fn : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j : Fin (m + 1), i.val ≤ j.val → (fn i).val ≤ (fn j).val

def deltaId (n : Nat) : DeltaHom n n where
  fn := fun i => i
  mono := fun _ _ h => h

def deltaComp {k m n : Nat} (g : DeltaHom m n) (f : DeltaHom k m) : DeltaHom k n where
  fn := fun i => g.fn (f.fn i)
  mono := fun i j h => g.mono (f.fn i) (f.fn j) (f.mono i j h)

structure CosimpObj (C : RawCat) where
  obj : Nat → C.Obj
  map : ∀ {m n : Nat}, DeltaHom m n → C.Hom (obj m) (obj n)
  map_id : ∀ n : Nat, map (deltaId n) = C.id (obj n)
  map_comp : ∀ {k m n : Nat} (g : DeltaHom m n) (f : DeltaHom k m),
    map (deltaComp g f) = C.comp (map g) (map f)

structure SSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, DeltaHom m n → obj n → obj m
  map_id : ∀ (n : Nat) (x : obj n), map (deltaId n) x = x
  map_comp : ∀ {k m n : Nat} (g : DeltaHom m n) (f : DeltaHom k m) (x : obj n),
    map (deltaComp g f) x = map f (map g x)

structure SSetHom (X Y : SSet) where
  fn : ∀ n : Nat, X.obj n → Y.obj n
  nat : ∀ {m n : Nat} (α : DeltaHom m n) (x : X.obj n),
    fn m (X.map α x) = Y.map α (fn n x)

def ssetId (X : SSet) : SSetHom X X where
  fn := fun _ x => x
  nat := fun _ _ => rfl

def ssetComp {X Y Z : SSet} (g : SSetHom Y Z) (f : SSetHom X Y) : SSetHom X Z where
  fn := fun n x => g.fn n (f.fn n x)
  nat := fun α x => Eq.trans (congrArg (g.fn _) (f.nat α x)) (g.nat α (f.fn _ x))

def ssetTerminal : SSet where
  obj _ := PUnit
  map _ _ := PUnit.unit
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

def ssetToTerminal (X : SSet) : SSetHom X ssetTerminal where
  fn _ _ := PUnit.unit
  nat _ _ := rfl

def IsSSetMono {A X : SSet} (i : SSetHom A X) : Prop :=
  ∀ (n : Nat) (a₁ a₂ : A.obj n), i.fn n a₁ = i.fn n a₂ → a₁ = a₂

def IsSSetIso {X Y : SSet} (f : SSetHom X Y) : Prop :=
  ∃ g : SSetHom Y X, ssetComp g f = ssetId X ∧ ssetComp f g = ssetId Y

def IsSSetPushout {A B X P : SSet}
    (f : SSetHom A B) (g : SSetHom A X) (iB : SSetHom B P) (iX : SSetHom X P) : Prop :=
  ssetComp iB f = ssetComp iX g ∧
  ∀ (Z : SSet) (uB : SSetHom B Z) (uX : SSetHom X Z),
    ssetComp uB f = ssetComp uX g →
    ∃ u : SSetHom P Z,
      (ssetComp u iB = uB ∧ ssetComp u iX = uX) ∧
      ∀ v : SSetHom P Z, (ssetComp v iB = uB ∧ ssetComp v iX = uX) → v = u

/-! ## Levelwise Quotient X / A in Simplicial Sets -/

inductive QuotRel {A X : SSet} (i : SSetHom A X) (n : Nat) : Option (X.obj n) → Option (X.obj n) → Prop
  | collapse (a : A.obj n) : QuotRel i n (some (i.fn n a)) none

def ssetQuotMap {A X : SSet} (i : SSetHom A X) {m n : Nat} (α : DeltaHom m n) :
    Quot (QuotRel i n) → Quot (QuotRel i m) :=
  Quot.lift
    (fun o => match o with
      | none => Quot.mk (QuotRel i m) none
      | some x => Quot.mk (QuotRel i m) (some (X.map α x)))
    (fun _ _ h => match h with
      | .collapse a =>
        Eq.trans
          (congrArg (fun x => Quot.mk (QuotRel i m) (some x)) (i.nat α a).symm)
          (Quot.sound (QuotRel.collapse (A.map α a))))

def ssetQuot {A X : SSet} (i : SSetHom A X) : SSet where
  obj n := Quot (QuotRel i n)
  map α := ssetQuotMap i α
  map_id n q :=
    Quot.ind (β := fun q => ssetQuotMap i (deltaId n) q = q)
      (fun o => match o with
        | none => rfl
        | some x => congrArg (fun y => Quot.mk (QuotRel i n) (some y)) (X.map_id n x))
      q
  map_comp g f q :=
    Quot.ind (β := fun q => ssetQuotMap i (deltaComp g f) q = ssetQuotMap i f (ssetQuotMap i g q))
      (fun o => match o with
        | none => rfl
        | some x => congrArg (fun y => Quot.mk (QuotRel i _) (some y)) (X.map_comp g f x))
      q

def ssetQuotInl {A X : SSet} (i : SSetHom A X) : SSetHom ssetTerminal (ssetQuot i) where
  fn n _ := Quot.mk (QuotRel i n) none
  nat _ _ := rfl

def ssetQuotInr {A X : SSet} (i : SSetHom A X) : SSetHom X (ssetQuot i) where
  fn n x := Quot.mk (QuotRel i n) (some x)
  nat _ _ := rfl

/-! ## Singular Functor S_U : C → sSet -/

def singObj {C : RawCat} (hC : IsCat C) (U : CosimpObj C) (X : C.Obj) : SSet where
  obj n := C.Hom (U.obj n) X
  map α f := C.comp f (U.map α)
  map_id n f := Eq.trans (congrArg (C.comp f) (U.map_id n)) (hC.comp_id f)
  map_comp g f x := Eq.trans (congrArg (C.comp x) (U.map_comp g f)) (hC.comp_assoc x (U.map g) (U.map f)).symm

def singMap {C : RawCat} (hC : IsCat C) (U : CosimpObj C) {X Y : C.Obj} (f : C.Hom X Y) :
    SSetHom (singObj hC U X) (singObj hC U Y) where
  fn _ g := C.comp f g
  nat α g := (hC.comp_assoc f g (U.map α)).symm

/-! ## Connected Components π_0 of a Simplicial Set -/

def d0Face : DeltaHom 0 1 where
  fn _ := ⟨1, Nat.lt_succ_self 1⟩
  mono _ _ _ := Nat.le_refl 1

def d1Face : DeltaHom 0 1 where
  fn _ := ⟨0, Nat.zero_lt_succ 1⟩
  mono _ _ _ := Nat.le_refl 0

inductive Pi0Rel (X : SSet) : X.obj 0 → X.obj 0 → Prop
  | edge (e : X.obj 1) : Pi0Rel X (X.map d1Face e) (X.map d0Face e)

def pi0 (X : SSet) : Type :=
  Quot (Pi0Rel X)

def pi0Map {X Y : SSet} (f : SSetHom X Y) : pi0 X → pi0 Y :=
  Quot.lift (fun x => Quot.mk (Pi0Rel Y) (f.fn 0 x))
    (fun _ _ h => match h with
      | .edge e =>
        Eq.trans
          (congrArg (Quot.mk (Pi0Rel Y)) (f.nat d1Face e))
          (Eq.trans
            (Quot.sound (Pi0Rel.edge (f.fn 1 e)))
            (congrArg (Quot.mk (Pi0Rel Y)) (f.nat d0Face e).symm)))

/-! ## Adjunction L ⊣ S_U for the Quillen-Equivalence Criterion -/

structure SSetFunctor (C : RawCat) where
  obj : SSet → C.Obj
  map : ∀ {X Y : SSet}, SSetHom X Y → C.Hom (obj X) (obj Y)
  map_id : ∀ X : SSet, map (ssetId X) = C.id (obj X)
  map_comp : ∀ {X Y Z : SSet} (g : SSetHom Y Z) (f : SSetHom X Y),
    map (ssetComp g f) = C.comp (map g) (map f)

structure IsLeftAdjointToSing {C : RawCat} (hC : IsCat C) (U : CosimpObj C)
    (L : SSetFunctor C) where
  unit : ∀ K : SSet, SSetHom K (singObj hC U (L.obj K))
  counit : ∀ X : C.Obj, C.Hom (L.obj (singObj hC U X)) X
  unit_nat : ∀ {K K' : SSet} (f : SSetHom K K'),
    ssetComp (singMap hC U (L.map f)) (unit K) = ssetComp (unit K') f
  counit_nat : ∀ {X Y : C.Obj} (g : C.Hom X Y),
    C.comp g (counit X) = C.comp (counit Y) (L.map (singMap hC U g))
  tri_left : ∀ K : SSet,
    C.comp (counit (L.obj K)) (L.map (unit K)) = C.id (L.obj K)
  tri_right : ∀ X : C.Obj,
    ssetComp (singMap hC U (counit X)) (unit (singObj hC U X)) = ssetId (singObj hC U X)

def adjTranspose {C : RawCat} {hC : IsCat C} {U : CosimpObj C} {L : SSetFunctor C}
    (adj : IsLeftAdjointToSing hC U L) {K : SSet} {X : C.Obj}
    (f : SSetHom K (singObj hC U X)) : C.Hom (L.obj K) X :=
  C.comp (adj.counit X) (L.map f)

/-! ## Concrete Categories and Cosimplicial Objects for Witnesses -/

def setCat : RawCat where
  Obj := Type
  Hom A B := A → B
  id _ x := x
  comp g f x := g (f x)

def ssetCat : RawCat where
  Obj := SSet
  Hom := SSetHom
  id := ssetId
  comp := ssetComp

def stdSimplex (k : Nat) : SSet where
  obj n := DeltaHom n k
  map α β := deltaComp β α
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

def stdSimplexMap {k l : Nat} (γ : DeltaHom k l) : SSetHom (stdSimplex k) (stdSimplex l) where
  fn _ β := deltaComp γ β
  nat _ _ := rfl

def stdCosimp : CosimpObj ssetCat where
  obj := stdSimplex
  map := stdSimplexMap
  map_id _ := rfl
  map_comp _ _ := rfl

def constCosimp {C : RawCat} (hC : IsCat C) (V : C.Obj) : CosimpObj C where
  obj _ := V
  map _ := C.id V
  map_id _ := rfl
  map_comp _ _ := (hC.id_comp (C.id V)).symm

def bdDelta1 : SSet where
  obj n := { f : DeltaHom n 1 // (∀ i, (f.fn i).val = 0) ∨ (∀ i, (f.fn i).val = 1) }
  map α x := ⟨deltaComp x.1 α,
    match x.2 with
    | Or.inl h => Or.inl (fun i => h (α.fn i))
    | Or.inr h => Or.inr (fun i => h (α.fn i))⟩
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

def bdDelta1Incl : SSetHom bdDelta1 (stdSimplex 1) where
  fn _ x := x.1
  nat _ _ := rfl

def horn21 : SSet where
  obj n := { f : DeltaHom n 2 // (∀ i, (f.fn i).val ≤ 1) ∨ (∀ i, 1 ≤ (f.fn i).val) }
  map α x := ⟨deltaComp x.1 α,
    match x.2 with
    | Or.inl h => Or.inl (fun i => h (α.fn i))
    | Or.inr h => Or.inr (fun i => h (α.fn i))⟩
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-! ## Main Theorem Statement -/

def part1_singular_functor_and_comparison_map : Prop :=
  (∀ (A X : SSet) (i : SSetHom A X),
    IsSSetPushout (ssetToTerminal A) i (ssetQuotInl i) (ssetQuotInr i)) ∧
  (∀ (C : RawCat) (hC : IsCat C) (U : CosimpObj C) {A X : C.Obj} (i : C.Hom A X),
    IsMono i → IsSSetMono (singMap hC U i)) ∧
  (∀ (C : RawCat) (hC : IsCat C) (U : CosimpObj C)
     {T A X Q : C.Obj} (tA : C.Hom A T) (i : C.Hom A X)
     (qT : C.Hom T Q) (qX : C.Hom X Q),
    IsTerminal C T →
    IsPushout tA i qT qX →
    ∃ η : SSetHom (ssetQuot (singMap hC U i)) (singObj hC U Q),
      (ssetComp η (ssetQuotInr (singMap hC U i)) = singMap hC U qX ∧
       ∀ (tS : SSetHom ssetTerminal (singObj hC U T)),
         ssetComp η (ssetQuotInl (singMap hC U i)) = ssetComp (singMap hC U qT) tS) ∧
      ∀ η' : SSetHom (ssetQuot (singMap hC U i)) (singObj hC U Q),
        (ssetComp η' (ssetQuotInr (singMap hC U i)) = singMap hC U qX ∧
         ∀ (tS : SSetHom ssetTerminal (singObj hC U T)),
           ssetComp η' (ssetQuotInl (singMap hC U i)) = ssetComp (singMap hC U qT) tS) →
        η' = η)

def part2_sufficient_conditions_and_positive_witness : Prop :=
  -- (2A) General Quillen-equivalence / gluing sufficient condition
  (∀ (C : RawCat) (hC : IsCat C) (U : CosimpObj C) (L : SSetFunctor C)
     (adj : IsLeftAdjointToSing hC U L)
     (WeqC : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
     (CofC : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
     (WeqS : ∀ {K K' : SSet}, SSetHom K K' → Prop)
     {T A X Q : C.Obj} (tA : C.Hom A T) (i : C.Hom A X)
     (qT : C.Hom T Q) (qX : C.Hom X Q)
     (tL : C.Hom (L.obj ssetTerminal) T)
     (η : SSetHom (ssetQuot (singMap hC U i)) (singObj hC U Q)),
    IsTerminal C T →
    IsPushout tA i qT qX →
    IsMono i →
    -- η is the canonical comparison map
    ssetComp η (ssetQuotInr (singMap hC U i)) = singMap hC U qX →
    (∀ (tS : SSetHom ssetTerminal (singObj hC U T)),
      ssetComp η (ssetQuotInl (singMap hC U i)) = ssetComp (singMap hC U qT) tS) →
    -- L preserves cofibrations (monomorphisms in sSet map to CofC)
    (∀ {K K' : SSet} (j : SSetHom K K'), IsSSetMono j → CofC (L.map j)) →
    -- Gluing lemma in C for pushouts along cofibrations
    (∀ {A₁ B₁ X₁ P₁ A₂ B₂ X₂ P₂ : C.Obj}
       {f₁ : C.Hom A₁ B₁} {g₁ : C.Hom A₁ X₁} {iB₁ : C.Hom B₁ P₁} {iX₁ : C.Hom X₁ P₁}
       {f₂ : C.Hom A₂ B₂} {g₂ : C.Hom A₂ X₂} {iB₂ : C.Hom B₂ P₂} {iX₂ : C.Hom X₂ P₂}
       (a : C.Hom A₁ A₂) (b : C.Hom B₁ B₂) (x : C.Hom X₁ X₂) (p : C.Hom P₁ P₂),
      IsPushout f₁ g₁ iB₁ iX₁ → IsPushout f₂ g₂ iB₂ iX₂ →
      CofC g₁ → CofC g₂ →
      C.comp b f₁ = C.comp f₂ a → C.comp x g₁ = C.comp g₂ a →
      C.comp p iB₁ = C.comp iB₂ b → C.comp p iX₁ = C.comp iX₂ x →
      WeqC a → WeqC b → WeqC x → WeqC p) →
    -- Quillen-equivalence reflection on the fibrant target Q
    (∀ {K : SSet} (m : SSetHom K (singObj hC U Q)), WeqC (adjTranspose adj m) → WeqS m) →
    -- Hypotheses on the cofibration i and counit / terminal comparison
    CofC i →
    WeqC tL →
    WeqC (adj.counit A) →
    WeqC (adj.counit X) →
    WeqS η) ∧
  -- (2B) Concrete positive witness: standard cosimplicial simplex Δ^• in sSet
  (IsCat ssetCat ∧
   ∀ (hS : IsCat ssetCat) (A X : SSet) (i : SSetHom A X),
     ∃ η : SSetHom (ssetQuot (singMap hS stdCosimp i)) (singObj hS stdCosimp (ssetQuot i)),
       ssetComp η (ssetQuotInr (singMap hS stdCosimp i)) = singMap hS stdCosimp (ssetQuotInr i) ∧
       IsSSetIso η)

def part3_necessity_counterexamples : Prop :=
  -- (3A) Disconnected U_0 = Bool in Set: π_0(η) fails to be injective
  (∃ (hSet : IsCat setCat)
     (A X Q : setCat.Obj) (tA : setCat.Hom A Unit) (i : setCat.Hom A X)
     (qT : setCat.Hom Unit Q) (qX : setCat.Hom X Q)
     (η : SSetHom (ssetQuot (singMap hSet (constCosimp hSet Bool) i))
                  (singObj hSet (constCosimp hSet Bool) Q)),
    IsTerminal setCat Unit ∧
    IsMono i ∧
    IsPushout tA i qT qX ∧
    ssetComp η (ssetQuotInr (singMap hSet (constCosimp hSet Bool) i)) =
      singMap hSet (constCosimp hSet Bool) qX ∧
    ∃ c₁ c₂ : pi0 (ssetQuot (singMap hSet (constCosimp hSet Bool) i)),
      c₁ ≠ c₂ ∧ pi0Map η c₁ = pi0Map η c₂) ∧
  -- (3B) Contractible U_n = Λ^2_1 in sSet: π_0(η) fails to be surjective on ∂Δ^1 ↪ Δ^1
  (∃ (hS : IsCat ssetCat)
     (η : SSetHom (ssetQuot (singMap hS (constCosimp hS horn21) bdDelta1Incl))
                  (singObj hS (constCosimp hS horn21) (ssetQuot bdDelta1Incl))),
    IsMono (C := ssetCat) bdDelta1Incl ∧
    IsPushout (C := ssetCat) (ssetToTerminal bdDelta1) bdDelta1Incl
      (ssetQuotInl bdDelta1Incl) (ssetQuotInr bdDelta1Incl) ∧
    ssetComp η (ssetQuotInr (singMap hS (constCosimp hS horn21) bdDelta1Incl)) =
      singMap hS (constCosimp hS horn21) (ssetQuotInr bdDelta1Incl) ∧
    (∀ (tS : SSetHom ssetTerminal (singObj hS (constCosimp hS horn21) ssetTerminal)),
      ssetComp η (ssetQuotInl (singMap hS (constCosimp hS horn21) bdDelta1Incl)) =
        ssetComp (singMap hS (constCosimp hS horn21) (ssetQuotInl bdDelta1Incl)) tS) ∧
    ∃ c : pi0 (singObj hS (constCosimp hS horn21) (ssetQuot bdDelta1Incl)),
      ∀ x : pi0 (ssetQuot (singMap hS (constCosimp hS horn21) bdDelta1Incl)),
        pi0Map η x ≠ c)

theorem main :
    part1_singular_functor_and_comparison_map ∧
    part2_sufficient_conditions_and_positive_witness ∧
    part3_necessity_counterexamples := by
  sorry

end OMA.S_mo_350002
