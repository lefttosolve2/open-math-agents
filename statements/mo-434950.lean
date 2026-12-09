import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_434950

/-!
# Internal Characterization of Operads with Trivial Algebras in Cocartesian Monoidal Categories

This file formalizes the 1-categorical (Set-enriched, single-colored) symmetric operad
classification for the question:

> For which operads $O$ does the forgetful functor $\operatorname{Alg}_O(D) \to D$ form an
> equivalence for every cocartesian monoidal category $D$?

We formulate:
1. Symmetric operads `SymOperad Op` via partial compositions `comp i μ ν` and symmetric
   group actions `act μ σ`, together with the canonical block-insertion permutation `permInsert`.
2. Cocartesian monoidal categories `CocartesianCat` (categories with finite copowers `X^{\sqcup n}`
   satisfying the coproduct universal property), the category of `O`-algebras `OAlgStruct D O X`
   and algebra homomorphisms `IsOAlgHom D O`, and the canonical instance `setCocart` on `Type`.
3. The enveloping slot monoid `SlotMonoid O` (the monoid of unary operations of the
   Boardman–Vogt tensor product $O \otimes \mathrm{Com}$), constructed constructively as a
   quotient of lists of operation-slot pairs.
4. `main`:
   - **(1) Exact Classification (IFF)**: `Alg_O(D) ≅ D` for all cocartesian monoidal `D`
     iff `Alg_O(Set) → Set` is full iff `SlotMonoid O` is trivial.
   - **(2) Reduced Operads Sufficiency**: Any operad with `Nonempty (Op 0)` and
     subsingleton `Op 1` has trivial `SlotMonoid O`.
   - **(3) Positive Witnesses**:
     - `comOperad` ($E_\infty$ in Set) and `assocOperad` ($E_1$ in Set) have trivial `SlotMonoid`.
     - `twoConstOperad` has `Op 0 = Bool`, `Op 1 = Unit`, `Op (n+2) = Empty` (strictly
       non-reduced since $|O(0)| = 2 \neq 1$), yet still has trivial `SlotMonoid`, showing
       the condition is strictly more general than reducedness $O(0) = O(1) = *$.
   - **(4) Negative Witnesses**:
     - `comPlusOperad` ($O(0) = \emptyset$, $|O(1)| = 1$) has non-trivial `SlotMonoid` and
       the forgetful functor `Alg_O(Set) → Set` fails to be full.
     - `z2UnaryOperad` ($|O(0)| = 1$, $|O(1)| = 2$) has non-trivial `SlotMonoid` and
       the forgetful functor `Alg_O(Set) → Set` fails to be full.
-/

/-! ## Section 1: Block-Insertion Permutations and Symmetric Operads -/

/-- Forward map of inserting permutation `τ : Fin n ≃ Fin n` into slot `i : Fin (m + 1)`
of permutation `σ : Fin (m + 1) ≃ Fin (m + 1)`. -/
def permInsertFun {m n : Nat} (i : Fin (m + 1)) (σ : Fin (m + 1) ≃ Fin (m + 1))
    (τ : Fin n ≃ Fin n) (x : Fin (m + n)) : Fin (m + n) :=
  let ri := (σ i).val
  if hx1 : x.val < i.val then
    let r := (σ ⟨x.val, by omega⟩).val
    if hr : r < ri then ⟨r, by omega⟩
    else ⟨r - 1 + n, by
      have hne : r ≠ ri := fun h => by
        have h1 : (⟨x.val, by omega⟩ : Fin (m + 1)) = i := σ.injective (Fin.ext h)
        have h2 : x.val = i.val := congrArg Fin.val h1
        omega
      omega⟩
  else if hx2 : x.val < i.val + n then
    ⟨ri + (τ ⟨x.val - i.val, by omega⟩).val, by omega⟩
  else
    let r := (σ ⟨x.val - n + 1, by omega⟩).val
    if hr : r < ri then ⟨r, by omega⟩
    else ⟨r - 1 + n, by
      have hne : r ≠ ri := fun h => by
        have h1 : (⟨x.val - n + 1, by omega⟩ : Fin (m + 1)) = i := σ.injective (Fin.ext h)
        have h2 : x.val - n + 1 = i.val := congrArg Fin.val h1
        omega
      omega⟩

/-- Transport an operation across an arity equality. -/
def castOp {Op : Nat → Type} {a b : Nat} (h : a = b) (x : Op a) : Op b :=
  h ▸ x

/-- A single-colored symmetric operad in `Type` given by partial compositions `comp`
and right symmetric group actions `act`. -/
structure SymOperad (Op : Nat → Type) : Type where
  unit : Op 1
  act : ∀ {n : Nat}, Op n → (Fin n ≃ Fin n) → Op n
  act_refl : ∀ {n : Nat} (μ : Op n), act μ (Equiv.refl (Fin n)) = μ
  act_trans : ∀ {n : Nat} (μ : Op n) (σ τ : Fin n ≃ Fin n),
    act (act μ σ) τ = act μ (τ.trans σ)
  comp : ∀ {m n : Nat}, Fin (m + 1) → Op (m + 1) → Op n → Op (m + n)
  comp_unit_left : ∀ {n : Nat} (ν : Op n),
    comp ⟨0, by decide⟩ unit ν = castOp (Nat.zero_add n).symm ν
  comp_unit_right : ∀ {m : Nat} (i : Fin (m + 1)) (μ : Op (m + 1)),
    comp i μ unit = μ
  comp_seq : ∀ {m n k : Nat} (i : Fin (m + 1)) (j : Fin (n + 1))
      (μ : Op (m + 1)) (ν : Op (n + 1)) (ξ : Op k),
    comp ⟨i.val + j.val, by omega⟩ (castOp (Nat.add_assoc m n 1).symm (comp i μ ν)) ξ =
    castOp (Nat.add_assoc m n k).symm (comp i μ (comp j ν ξ))
  comp_par : ∀ {m n₁ n₂ : Nat} (i j : Fin (m + 2)) (hij : i.val < j.val),
      ∀ (μ : Op (m + 2)) (ν₁ : Op n₁) (ν₂ : Op n₂),
    comp ⟨j.val - 1 + n₁, by omega⟩ (castOp (Nat.add_right_comm m 1 n₁) (comp i μ ν₁)) ν₂ =
    castOp (Nat.add_right_comm m n₂ n₁)
      (comp ⟨i.val, by have := j.isLt; omega⟩ (castOp (Nat.add_right_comm m 1 n₂) (comp j μ ν₂)) ν₁)
  comp_act_right : ∀ {m n : Nat} (i : Fin (m + 1)) (μ : Op (m + 1)) (ν : Op n)
      (τ : Fin n ≃ Fin n) (e : Fin (m + n) ≃ Fin (m + n)),
    (∀ x, e x = permInsertFun i (Equiv.refl (Fin (m + 1))) τ x) →
    comp i μ (act ν τ) = act (comp i μ ν) e
  comp_act_left : ∀ {m n : Nat} (i : Fin (m + 1)) (μ : Op (m + 1))
      (σ : Fin (m + 1) ≃ Fin (m + 1)) (ν : Op n) (e : Fin (m + n) ≃ Fin (m + n)),
    (∀ x, e x = permInsertFun i σ (Equiv.refl (Fin n)) x) →
    comp i (act μ σ) ν = act (comp (σ i) μ ν) e

/-! ## Section 2: Cocartesian Monoidal Categories and Operad Algebras -/

/-- A category equipped with finite copowers `X^{\sqcup n}` satisfying the coproduct
universal property (hence a cocartesian monoidal category). -/
structure CocartesianCat.{u, v} (Obj : Type u) (Hom : Obj → Obj → Type v) : Type (max u v) where
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  copow : Obj → Nat → Obj
  inj : ∀ (X : Obj) (n : Nat), Fin n → Hom X (copow X n)
  cotuple : ∀ {X Y : Obj} {n : Nat}, (Fin n → Hom X Y) → Hom (copow X n) Y
  cotuple_inj : ∀ {X Y : Obj} {n : Nat} (f : Fin n → Hom X Y) (i : Fin n),
    comp (cotuple f) (inj X n i) = f i
  cotuple_uniq : ∀ {X Y : Obj} {n : Nat} (g : Hom (copow X n) Y),
    cotuple (fun i => comp g (inj X n i)) = g

/-- Induced functorial map `X^{\sqcup n} → Y^{\sqcup n}` on copowers. -/
def copowMap.{u, v} {Obj : Type u} {Hom : Obj → Obj → Type v} (D : CocartesianCat Obj Hom)
    {X Y : Obj} {n : Nat} (f : Hom X Y) : Hom (D.copow X n) (D.copow Y n) :=
  D.cotuple (fun i => D.comp (D.inj Y n i) f)

/-- Induced permutation automorphism `X^{\sqcup n} → X^{\sqcup n}` for `σ : Fin n ≃ Fin n`. -/
def copowPerm.{u, v} {Obj : Type u} {Hom : Obj → Obj → Type v} (D : CocartesianCat Obj Hom)
    (X : Obj) {n : Nat} (σ : Fin n ≃ Fin n) : Hom (D.copow X n) (D.copow X n) :=
  D.cotuple (fun j => D.inj X n (σ j))

/-- Induced partial-composition map `X^{\sqcup (m + n)} → X^{\sqcup (m + 1)}` inserting
`g : X^{\sqcup n} → X` into slot `i : Fin (m + 1)`. -/
def copowInsert.{u, v} {Obj : Type u} {Hom : Obj → Obj → Type v} (D : CocartesianCat Obj Hom)
    (X : Obj) {m n : Nat} (i : Fin (m + 1)) (g : Hom (D.copow X n) X) :
    Hom (D.copow X (m + n)) (D.copow X (m + 1)) :=
  D.cotuple (fun j =>
    if hj1 : j.val < i.val then
      D.inj X (m + 1) ⟨j.val, by omega⟩
    else if hj2 : j.val < i.val + n then
      D.comp (D.inj X (m + 1) i) (D.comp g (D.inj X n ⟨j.val - i.val, by omega⟩))
    else
      D.inj X (m + 1) ⟨j.val - n + 1, by omega⟩)

/-- An `O`-algebra structure on an object `X` in a cocartesian monoidal category `D`. -/
structure OAlgStruct.{u, v} {Obj : Type u} {Hom : Obj → Obj → Type v}
    (D : CocartesianCat Obj Hom) {Op : Nat → Type} (O : SymOperad Op) (X : Obj) : Type v where
  eval : ∀ {n : Nat}, Op n → Hom (D.copow X n) X
  eval_unit : eval O.unit = D.cotuple (fun _ => D.id X)
  eval_act : ∀ {n : Nat} (μ : Op n) (σ : Fin n ≃ Fin n),
    eval (O.act μ σ) = D.comp (eval μ) (copowPerm D X σ)
  eval_comp : ∀ {m n : Nat} (i : Fin (m + 1)) (μ : Op (m + 1)) (ν : Op n),
    eval (O.comp i μ ν) = D.comp (eval μ) (copowInsert D X i (eval ν))

/-- Predicate that a morphism `f : X → Y` in `D` is an `O`-algebra homomorphism. -/
def IsOAlgHom.{u, v} {Obj : Type u} {Hom : Obj → Obj → Type v}
    (D : CocartesianCat Obj Hom) {Op : Nat → Type} (O : SymOperad Op)
    {X Y : Obj} (sX : OAlgStruct D O X) (sY : OAlgStruct D O Y) (f : Hom X Y) : Prop :=
  ∀ {n : Nat} (μ : Op n), D.comp f (sX.eval μ) = D.comp (sY.eval μ) (copowMap D f)

/-- The canonical cocartesian monoidal category of sets (`Type` with disjoint union). -/
def setCocart : CocartesianCat.{1, 0} Type (fun X Y => X → Y) where
  id := fun _ x => x
  comp := fun g f x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  copow := fun X n => Fin n × X
  inj := fun _ _ i x => (i, x)
  cotuple := fun f p => f p.1 p.2
  cotuple_inj := fun _ _ => rfl
  cotuple_uniq := fun _ => rfl

/-! ## Section 3: Enveloping Slot Monoid `SlotMonoid O` -/

/-- A single generator `(n, μ, i)` of the enveloping slot monoid of `O`. -/
structure SlotGen (Op : Nat → Type) : Type where
  arity : Nat
  op : Op arity
  slot : Fin arity

/-- Congruence relation on words of slot generators defining `SlotMonoid O`
(the unary monoid of the Boardman–Vogt tensor product $O \otimes \mathrm{Com}$). -/
inductive SlotRel {Op : Nat → Type} (O : SymOperad Op) :
    List (SlotGen Op) → List (SlotGen Op) → Prop where
  | refl (w : List (SlotGen Op)) : SlotRel O w w
  | symm {w₁ w₂} : SlotRel O w₁ w₂ → SlotRel O w₂ w₁
  | trans {w₁ w₂ w₃} : SlotRel O w₁ w₂ → SlotRel O w₂ w₃ → SlotRel O w₁ w₃
  | append {u₁ u₂ v₁ v₂} : SlotRel O u₁ u₂ → SlotRel O v₁ v₂ →
      SlotRel O (u₁ ++ v₁) (u₂ ++ v₂)
  | unit_gen : SlotRel O [⟨1, O.unit, ⟨0, by decide⟩⟩] []
  | act_gen {n : Nat} (μ : Op n) (σ : Fin n ≃ Fin n) (j : Fin n) :
      SlotRel O [⟨n, O.act μ σ, j⟩] [⟨n, μ, σ j⟩]
  | comp_lt {m n : Nat} (i : Fin (m + 1)) (μ : Op (m + 1)) (ν : Op n)
      (j : Fin (m + n)) (hj : j.val < i.val) :
      SlotRel O [⟨m + n, O.comp i μ ν, j⟩] [⟨m + 1, μ, ⟨j.val, by omega⟩⟩]
  | comp_mid {m n : Nat} (i : Fin (m + 1)) (μ : Op (m + 1)) (ν : Op n)
      (j : Fin (m + n)) (hj1 : i.val ≤ j.val) (hj2 : j.val < i.val + n) :
      SlotRel O [⟨m + n, O.comp i μ ν, j⟩]
        [⟨m + 1, μ, i⟩, ⟨n, ν, ⟨j.val - i.val, by omega⟩⟩]
  | comp_gt {m n : Nat} (i : Fin (m + 1)) (μ : Op (m + 1)) (ν : Op n)
      (j : Fin (m + n)) (hj : i.val + n ≤ j.val) :
      SlotRel O [⟨m + n, O.comp i μ ν, j⟩] [⟨m + 1, μ, ⟨j.val - n + 1, by omega⟩⟩]

/-- Setoid on `List (SlotGen Op)` induced by `SlotRel O`. -/
def slotSetoid {Op : Nat → Type} (O : SymOperad Op) : Setoid (List (SlotGen Op)) where
  r := SlotRel O
  iseqv := ⟨SlotRel.refl, SlotRel.symm, SlotRel.trans⟩

/-- The enveloping slot monoid `SlotMonoid O`. -/
def SlotMonoid {Op : Nat → Type} (O : SymOperad Op) : Type :=
  Quotient (slotSetoid O)

/-- Identity element `1` of `SlotMonoid O`. -/
def slotOne {Op : Nat → Type} (O : SymOperad Op) : SlotMonoid O :=
  Quotient.mk (slotSetoid O) []

/-- `SlotMonoid O` is trivial iff every element equals `1`. -/
def IsTrivialSlotMonoid {Op : Nat → Type} (O : SymOperad Op) : Prop :=
  ∀ x : SlotMonoid O, x = slotOne O

/-! ## Section 4: Concrete Operad Families for Positive and Negative Witnesses -/

/-- Underlying family for the commutative operad $\mathrm{Com}$ ($E_\infty$ in Set). -/
def ComOp : Nat → Type := fun _ => Unit

/-- Underlying family for the associative operad $\mathrm{Assoc}$ ($E_1$ in Set). -/
def AssocOp : Nat → Type := fun n => Fin n ≃ Fin n

/-- Underlying family for the non-reduced operad with two nullary operations (`Bool`),
a unique unary identity (`Unit`), and no operations of arity $\ge 2$. -/
def TwoConstOp : Nat → Type
  | 0 => Bool
  | 1 => Unit
  | _ + 2 => Empty

/-- Underlying family for the non-unital commutative semigroup operad $\mathrm{Com}_+$
($O(0) = \emptyset$, $O(n) = \mathrm{Unit}$ for $n \ge 1$). -/
def ComPlusOp : Nat → Type
  | 0 => Empty
  | _ + 1 => Unit

/-- Underlying family for the $\mathbb{Z}/2\mathbb{Z}$-unary operad with one constant
($O(0) = \mathrm{Unit}$), two unary operations ($O(1) = \mathrm{Bool}$), and no
operations of arity $\ge 2$. -/
def Z2UnaryOp : Nat → Type
  | 0 => Unit
  | 1 => Bool
  | _ + 2 => Empty

/-- Partial composition for `TwoConstOp`. -/
def twoConstComp : ∀ {m n : Nat}, Fin (m + 1) → TwoConstOp (m + 1) → TwoConstOp n → TwoConstOp (m + n)
  | 0, 0, _, (), b => b
  | 0, 1, _, (), () => ()
  | 0, _ + 2, _, (), ν => nomatch ν
  | _ + 1, _, _, μ, _ => nomatch μ

/-- Partial composition for `ComPlusOp`. -/
def comPlusComp : ∀ {m n : Nat}, Fin (m + 1) → ComPlusOp (m + 1) → ComPlusOp n → ComPlusOp (m + n)
  | _, 0, _, _, ν => nomatch ν
  | _, _ + 1, _, (), () => ()

/-- Partial composition for `Z2UnaryOp`. -/
def z2UnaryComp : ∀ {m n : Nat}, Fin (m + 1) → Z2UnaryOp (m + 1) → Z2UnaryOp n → Z2UnaryOp (m + n)
  | 0, 0, _, _, () => ()
  | 0, 1, _, b₁, b₂ => xor b₁ b₂
  | 0, _ + 2, _, _, ν => nomatch ν
  | _ + 1, _, _, μ, _ => nomatch μ

/--
Main theorem answering `mo-434950` for all 1-categorical (Set-enriched, single-colored)
symmetric operads:
1. **Exact Classification (IFF)**: `Alg_O(D) ≅ D` (unique `O`-algebra structure on every
   object and every morphism is an algebra hom) for all cocartesian monoidal categories `D`
   iff the forgetful functor `Alg_O(Set) → Set` is full iff `SlotMonoid O` is trivial.
2. **Reduced Sufficiency**: Any operad with `Nonempty (Op 0)` and subsingleton `Op 1`
   has trivial `SlotMonoid O`.
3. **Positive Witnesses**:
   - Canonical `comOperad` ($E_\infty$), `assocOperad` ($E_1$, with `comp` given by
     `permInsertFun`), and non-reduced `twoConstOperad` ($|O(0)| = 2 \neq 1$) all exist
     as `SymOperad` instances and have trivial `SlotMonoid`.
4. **Negative Witnesses**:
   - Canonical `comPlusOperad` ($O(0) = \emptyset$, $|O(1)| = 1$) and `z2UnaryOperad`
     ($|O(0)| = 1$, $|O(1)| = 2$) both exist as `SymOperad` instances, have non-trivial
     `SlotMonoid`, and fail fullness of the forgetful functor `Alg_O(Set) → Set`.
-/
theorem main :
    -- (1) Exact IFF characterization
    (∀ {Op : Nat → Type} (O : SymOperad Op),
      (∀ {Obj : Type 1} {Hom : Obj → Obj → Type} (D : CocartesianCat.{1, 0} Obj Hom),
        (∀ X : Obj, ∃ s : OAlgStruct D O X, ∀ s' : OAlgStruct D O X, s' = s) ∧
        (∀ {X Y : Obj} (sX : OAlgStruct D O X) (sY : OAlgStruct D O Y) (f : Hom X Y),
          IsOAlgHom D O sX sY f)) ↔
      IsTrivialSlotMonoid O) ∧
    (∀ {Op : Nat → Type} (O : SymOperad Op),
      (∀ {X Y : Type} (sX : OAlgStruct setCocart O X) (sY : OAlgStruct setCocart O Y) (f : X → Y),
        IsOAlgHom setCocart O sX sY f) ↔
      IsTrivialSlotMonoid O) ∧
    -- (2) Reduced operads sufficiency (Schlank-Yanovski 1-categorical theorem)
    (∀ {Op : Nat → Type} (O : SymOperad Op),
      Nonempty (Op 0) → (∀ u : Op 1, u = O.unit) → IsTrivialSlotMonoid O) ∧
    -- (3) Positive witnesses: Com (E_infty), Assoc (E_1), and non-reduced TwoConstOp
    (∃ comOp : SymOperad ComOp, IsTrivialSlotMonoid comOp) ∧
    (∃ assocOp : SymOperad AssocOp,
      assocOp.unit = Equiv.refl (Fin 1) ∧
      (∀ {n : Nat} (σ τ : Fin n ≃ Fin n), assocOp.act σ τ = τ.trans σ) ∧
      (∀ {m n : Nat} (i : Fin (m + 1)) (σ : Fin (m + 1) ≃ Fin (m + 1))
        (τ : Fin n ≃ Fin n) (x : Fin (m + n)),
        (assocOp.comp i σ τ : Fin (m + n) ≃ Fin (m + n)).toFun x = permInsertFun i σ τ x) ∧
      IsTrivialSlotMonoid assocOp) ∧
    (∃ twoConstOp : SymOperad TwoConstOp,
      (∀ {m n : Nat} (i : Fin (m + 1)) (μ : TwoConstOp (m + 1)) (ν : TwoConstOp n),
        twoConstOp.comp i μ ν = twoConstComp i μ ν) ∧
      (∃ c₁ c₂ : TwoConstOp 0, c₁ ≠ c₂) ∧
      IsTrivialSlotMonoid twoConstOp) ∧
    -- (4) Negative witnesses: Com_+ (empty O(0)) and Z2Unary (non-trivial O(1))
    (∃ comPlusOp : SymOperad ComPlusOp,
      (∀ {m n : Nat} (i : Fin (m + 1)) (μ : ComPlusOp (m + 1)) (ν : ComPlusOp n),
        comPlusOp.comp i μ ν = comPlusComp i μ ν) ∧
      ¬ IsTrivialSlotMonoid comPlusOp ∧
      ¬ (∀ {X Y : Type} (sX : OAlgStruct setCocart comPlusOp X)
          (sY : OAlgStruct setCocart comPlusOp Y) (f : X → Y),
          IsOAlgHom setCocart comPlusOp sX sY f)) ∧
    (∃ z2Op : SymOperad Z2UnaryOp,
      z2Op.unit = false ∧
      (∀ {m n : Nat} (i : Fin (m + 1)) (μ : Z2UnaryOp (m + 1)) (ν : Z2UnaryOp n),
        z2Op.comp i μ ν = z2UnaryComp i μ ν) ∧
      ¬ IsTrivialSlotMonoid z2Op ∧
      ¬ (∀ {X Y : Type} (sX : OAlgStruct setCocart z2Op X)
          (sY : OAlgStruct setCocart z2Op Y) (f : X → Y),
          IsOAlgHom setCocart z2Op sX sY f)) := by
  sorry

end OMA.S_mo_434950
