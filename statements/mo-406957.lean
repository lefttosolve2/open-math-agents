import Mathlib

/-!
# Is this principle of internalization of external injections inconsistent?

Source: https://mathoverflow.net/questions/406957

Working in bi-sorted first-order logic with sets (lowercase) and classes (uppercase), take all
axioms of ZF written completely in set variables, class Extensionality, the axioms `∀ x ∃ Y, Y = x`
and `∀ X Y, X ∈ Y → ∃ z, z = X`, impredicative class Comprehension
`∀ Z⃗ ∃ X ∀ y (y ∈ X ↔ φ(y, Z⃗))` for every formula `φ` not using `X`, and the Internalization
schema for `n = 1, 2, ...`: for all Tarski-infinite sets `x, y`, there is a class injection
`J : x ↣ y` such that `J_n``s ∈ V` for every set `s`, where `J_0``u = J(u)` and
`J_{k+1}``s = {J_k``v | v ∈ s}`.

We encode this bi-sorted first-order theory in the standard equivalent 1-sorted language
`classLang` with a unary predicate `isSet` (the set sort) and a binary predicate `mem` (`∈`).
The question asks whether this theory is inconsistent (`¬ internalizationTheory.IsSatisfiable`);
by Gödel's completeness theorem, unsatisfiability is equivalent to syntactic inconsistency.
-/

namespace OMA.S_mo_406957

open FirstOrder Language

/-- Relation symbols of the pure set-theoretic language `{∈}`. -/
inductive SetRel : ℕ → Type
  | mem : SetRel 2

/-- The pure first-order language of ZF set theory `{∈}`. -/
def setLang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations := SetRel

/-- Relation symbols of the bi-sorted set/class language (`isSet` and `∈`). -/
inductive ClassRel : ℕ → Type
  | isSet : ClassRel 1
  | mem : ClassRel 2

/-- The first-order language for the bi-sorted set/class theory. -/
def classLang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations := ClassRel

/-- Bound variable `i : Fin n` in `setLang`. -/
def sBd {n : ℕ} (i : Fin n) : setLang.Term (Empty ⊕ Fin n) :=
  Term.var (Sum.inr i)

/-- Bound variable `i : Fin n` in `classLang`. -/
def cBd {n : ℕ} (i : Fin n) : classLang.Term (Empty ⊕ Fin n) :=
  Term.var (Sum.inr i)

/-- Atomic membership formula `t₁ ∈ t₂` in `setLang`. -/
def sMem {n : ℕ} (t₁ t₂ : setLang.Term (Empty ⊕ Fin n)) :
    setLang.BoundedFormula Empty n :=
  Relations.boundedFormula SetRel.mem ![t₁, t₂]

/-- Atomic predicate `isSet(t)` in `classLang`. -/
def cIsSet {n : ℕ} (t : classLang.Term (Empty ⊕ Fin n)) :
    classLang.BoundedFormula Empty n :=
  Relations.boundedFormula ClassRel.isSet ![t]

/-- Atomic membership formula `t₁ ∈ t₂` in `classLang`. -/
def cMem {n : ℕ} (t₁ t₂ : classLang.Term (Empty ⊕ Fin n)) :
    classLang.BoundedFormula Empty n :=
  Relations.boundedFormula ClassRel.mem ![t₁, t₂]

/-- Universal quantifier restricted to sets: `∀ x, isSet(x) → φ`. -/
def allSet {n : ℕ} (φ : classLang.BoundedFormula Empty (n + 1)) :
    classLang.BoundedFormula Empty n :=
  ∀' (cIsSet (cBd (Fin.last n)) ⟹ φ)

/-- Existential quantifier restricted to sets: `∃ x, isSet(x) ∧ φ`. -/
def exSet {n : ℕ} (φ : classLang.BoundedFormula Empty (n + 1)) :
    classLang.BoundedFormula Empty n :=
  ∃' (cIsSet (cBd (Fin.last n)) ⊓ φ)

/-- Extend a bound-variable reindexing across one binder. -/
def shiftMap {n m : ℕ} (σ : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.snoc (fun i => Fin.castSucc (σ i)) (Fin.last m)

/-- Reindex bound variables in a `setLang` term. -/
def mapSetTerm {n m : ℕ} (σ : Fin n → Fin m) :
    setLang.Term (Empty ⊕ Fin n) → setLang.Term (Empty ⊕ Fin m)
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr i) => .var (Sum.inr (σ i))
  | .func f _ => Empty.elim f

/-- Reindex bound variables in a `setLang` bounded formula. -/
def mapBdSet {n m : ℕ} (σ : Fin n → Fin m) :
    setLang.BoundedFormula Empty n → setLang.BoundedFormula Empty m
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal (mapSetTerm σ t₁) (mapSetTerm σ t₂)
  | .rel r ts => .rel r (fun i => mapSetTerm σ (ts i))
  | .imp φ ψ => (mapBdSet σ φ) ⟹ (mapBdSet σ ψ)
  | .all φ => ∀' (mapBdSet (shiftMap σ) φ)

/-- Reindex bound variables in a `classLang` term. -/
def mapClsTerm {n m : ℕ} (σ : Fin n → Fin m) :
    classLang.Term (Empty ⊕ Fin n) → classLang.Term (Empty ⊕ Fin m)
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr i) => .var (Sum.inr (σ i))
  | .func f _ => Empty.elim f

/-- Reindex bound variables in a `classLang` bounded formula. -/
def mapBdCls {n m : ℕ} (σ : Fin n → Fin m) :
    classLang.BoundedFormula Empty n → classLang.BoundedFormula Empty m
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal (mapClsTerm σ t₁) (mapClsTerm σ t₂)
  | .rel r ts => .rel r (fun i => mapClsTerm σ (ts i))
  | .imp φ ψ => (mapBdCls σ φ) ⟹ (mapBdCls σ ψ)
  | .all φ => ∀' (mapBdCls (shiftMap σ) φ)

/-- Lift a `setLang` term to `classLang`. -/
def liftSetTerm {n : ℕ} : setLang.Term (Empty ⊕ Fin n) → classLang.Term (Empty ⊕ Fin n)
  | .var v => .var v
  | .func f _ => Empty.elim f

/-- Relativize a pure set-theoretic formula (all variables lowercase/sets) into `classLang`. -/
def relativizeSet : {n : ℕ} → setLang.BoundedFormula Empty n →
    classLang.BoundedFormula Empty n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (liftSetTerm t₁) (liftSetTerm t₂)
  | _, .rel SetRel.mem ts => cMem (liftSetTerm (ts 0)) (liftSetTerm (ts 1))
  | _, .imp φ ψ => (relativizeSet φ) ⟹ (relativizeSet ψ)
  | _, .all φ => allSet (relativizeSet φ)

/-- Close a `setLang` bounded formula with `k` universal quantifiers. -/
def closeAllSet : (k : ℕ) → setLang.BoundedFormula Empty k → setLang.Sentence
  | 0, φ => φ
  | k + 1, φ => closeAllSet k (∀' φ)

/-- Close a `classLang` bounded formula with `k` universal class quantifiers. -/
def closeAllCls : (k : ℕ) → classLang.BoundedFormula Empty k → classLang.Sentence
  | 0, φ => φ
  | k + 1, φ => closeAllCls k (∀' φ)

/-- ZF Extensionality (for sets). -/
def zfExt : setLang.Sentence :=
  ∀' ∀' ((∀' (sMem (sBd 2) (sBd 0) ⇔ sMem (sBd 2) (sBd 1))) ⟹ (sBd 0 =' sBd 1))

/-- ZF Empty Set axiom. -/
def zfEmpty : setLang.Sentence :=
  ∃' (∀' (∼(sMem (sBd 1) (sBd 0))))

/-- ZF Pairing axiom. -/
def zfPairing : setLang.Sentence :=
  ∀' ∀' (∃' (∀' (sMem (sBd 3) (sBd 2) ⇔ (sBd 3 =' sBd 0 ⊔ sBd 3 =' sBd 1))))

/-- ZF Union axiom. -/
def zfUnion : setLang.Sentence :=
  ∀' (∃' (∀' (sMem (sBd 2) (sBd 1) ⇔ ∃' (sMem (sBd 3) (sBd 0) ⊓ sMem (sBd 2) (sBd 3)))))

/-- ZF Power Set axiom. -/
def zfPowerSet : setLang.Sentence :=
  ∀' (∃' (∀' (sMem (sBd 2) (sBd 1) ⇔ ∀' (sMem (sBd 3) (sBd 2) ⟹ sMem (sBd 3) (sBd 0)))))

/-- ZF Infinity axiom. -/
def zfInfinity : setLang.Sentence :=
  ∃' ((∃' (sMem (sBd 1) (sBd 0) ⊓ ∀' (∼(sMem (sBd 2) (sBd 1))))) ⊓
    ∀' (sMem (sBd 1) (sBd 0) ⟹
      ∃' (sMem (sBd 2) (sBd 0) ⊓
        ∀' (sMem (sBd 3) (sBd 2) ⇔ (sMem (sBd 3) (sBd 1) ⊔ sBd 3 =' sBd 1)))))

/-- ZF Foundation (Regularity) axiom. -/
def zfFoundation : setLang.Sentence :=
  ∀' ((∃' (sMem (sBd 1) (sBd 0))) ⟹
    ∃' (sMem (sBd 1) (sBd 0) ⊓ ∀' (∼(sMem (sBd 2) (sBd 1) ⊓ sMem (sBd 2) (sBd 0)))))

/-- ZF Separation axiom instance for formula `φ(p₀, ..., p_{k-1}, y)`. -/
def zfSeparation (k : ℕ) (φ : setLang.BoundedFormula Empty (k + 1)) : setLang.Sentence :=
  closeAllSet k <|
    ∀' (∃' (∀' (sMem (sBd (Fin.last (k + 2))) (sBd (Fin.castSucc (Fin.last (k + 1)))) ⇔
      (sMem (sBd (Fin.last (k + 2))) (sBd (Fin.castSucc (Fin.castSucc (Fin.last k)))) ⊓
        mapBdSet (Fin.snoc (fun i : Fin k => Fin.castAdd 3 i) (Fin.last (k + 2))) φ))))

/-- ZF Replacement axiom instance for formula `φ(p₀, ..., p_{k-1}, u, v)`. -/
def zfReplacement (k : ℕ) (φ : setLang.BoundedFormula Empty (k + 2)) : setLang.Sentence :=
  let pMap3 : Fin k → Fin (k + 3) := fun i => Fin.castAdd 3 i
  let pMap4 : Fin k → Fin (k + 4) := fun i => Fin.castAdd 4 i
  let xVar4 : Fin (k + 4) := Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last k)))
  let uVar3 : Fin (k + 3) := Fin.castSucc (Fin.last (k + 1))
  let uVar4 : Fin (k + 4) := Fin.castSucc (Fin.castSucc (Fin.last (k + 1)))
  let vVar4 : Fin (k + 4) := Fin.castSucc (Fin.last (k + 2))
  let wVar4 : Fin (k + 4) := Fin.last (k + 3)
  let φ_uv3 : setLang.BoundedFormula Empty (k + 3) :=
    mapBdSet (Fin.snoc (Fin.snoc pMap3 uVar3) (Fin.last (k + 2))) φ
  let φ_uw4 : setLang.BoundedFormula Empty (k + 4) :=
    mapBdSet (Fin.snoc (Fin.snoc pMap4 uVar4) wVar4) φ
  let φ_wv4 : setLang.BoundedFormula Empty (k + 4) :=
    mapBdSet (Fin.snoc (Fin.snoc pMap4 wVar4) vVar4) φ
  let isFun : setLang.BoundedFormula Empty (k + 1) :=
    ∀' (sMem (sBd (Fin.last (k + 1))) (sBd (Fin.castSucc (Fin.last k))) ⟹
      ∃' (φ_uv3 ⊓ ∀' (φ_uw4 ⟹ sBd wVar4 =' sBd vVar4)))
  let hasRange : setLang.BoundedFormula Empty (k + 1) :=
    ∃' (∀' (sMem (sBd (Fin.last (k + 2))) (sBd (Fin.castSucc (Fin.last (k + 1)))) ⇔
      ∃' (sMem (sBd wVar4) (sBd xVar4) ⊓ φ_wv4)))
  closeAllSet k (∀' (isFun ⟹ hasRange))

/-- The full first-order theory `ZF` in `setLang`. -/
def zfTheory : setLang.Theory :=
  {zfExt, zfEmpty, zfPairing, zfUnion, zfPowerSet, zfInfinity, zfFoundation} ∪
    {σ | ∃ (k : ℕ) (φ : setLang.BoundedFormula Empty (k + 1)), σ = zfSeparation k φ} ∪
    {σ | ∃ (k : ℕ) (φ : setLang.BoundedFormula Empty (k + 2)), σ = zfReplacement k φ}

/-- Class Extensionality: `∀ X Y, (∀ z, z ∈ X ↔ z ∈ Y) → X = Y`. -/
def axClassExt : classLang.Sentence :=
  ∀' ∀' ((∀' (cMem (cBd 2) (cBd 0) ⇔ cMem (cBd 2) (cBd 1))) ⟹ (cBd 0 =' cBd 1))

/-- Every set is a class: `∀ x (isSet x → ∃ Y, Y = x)`. -/
def axSetIsClass : classLang.Sentence :=
  allSet (∃' (cBd 1 =' cBd 0))

/-- Every element of a class is a set: `∀ X Y, X ∈ Y → isSet X`. -/
def axElemIsSet : classLang.Sentence :=
  ∀' ∀' (cMem (cBd 0) (cBd 1) ⟹ cIsSet (cBd 0))

/-- Impredicative Class Comprehension for formula `φ(Z₀, ..., Z_{k-1}, y)` (not using `X`). -/
def axClassComp (k : ℕ) (φ : classLang.BoundedFormula Empty (k + 1)) : classLang.Sentence :=
  closeAllCls k <|
    ∃' (allSet (cMem (cBd (Fin.last (k + 1))) (cBd (Fin.castSucc (Fin.last k))) ⇔
      mapBdCls (Fin.snoc (fun i : Fin k => Fin.castAdd 2 i) (Fin.last (k + 1))) φ))

/-- `fIsEmpty(e)`: `isSet(e) ∧ ∀ z, ¬ z ∈ e` (1 free var: `0 = e`). -/
def fIsEmpty : classLang.BoundedFormula Empty 1 :=
  cIsSet (cBd 0) ⊓ ∀' (∼(cMem (cBd 1) (cBd 0)))

/-- `fIsSucc(w, s)`: `isSet(s) ∧ ∀ z, z ∈ s ↔ z ∈ w ∨ z = w` (2 free vars: `0 = w, 1 = s`). -/
def fIsSucc : classLang.BoundedFormula Empty 2 :=
  cIsSet (cBd 1) ⊓ ∀' (cMem (cBd 2) (cBd 1) ⇔ (cMem (cBd 2) (cBd 0) ⊔ cBd 2 =' cBd 0))

/-- `fIsInductive(I)`: `I` is a set containing `∅` and closed under `w ↦ w ∪ {w}`. -/
def fIsInductive : classLang.BoundedFormula Empty 1 :=
  cIsSet (cBd 0) ⊓
    exSet (cMem (cBd 1) (cBd 0) ⊓ mapBdCls ![1] fIsEmpty) ⊓
    allSet (cMem (cBd 1) (cBd 0) ⟹ exSet (cMem (cBd 2) (cBd 0) ⊓ mapBdCls ![1, 2] fIsSucc))

/-- `fIsOmega(ω)`: `ω` is the least inductive set `ω₀` (1 free var: `0 = ω`). -/
def fIsOmega : classLang.BoundedFormula Empty 1 :=
  fIsInductive ⊓
    allSet (mapBdCls ![1] fIsInductive ⟹ ∀' (cMem (cBd 2) (cBd 0) ⟹ cMem (cBd 2) (cBd 1)))

/-- `fIsPair(p, a, b)`: `p = {{a}, {a, b}}` is the Kuratowski pair of sets `a, b`
(3 free vars: `0 = p, 1 = a, 2 = b`). -/
def fIsPair : classLang.BoundedFormula Empty 3 :=
  cIsSet (cBd 0) ⊓ cIsSet (cBd 1) ⊓ cIsSet (cBd 2) ⊓
    exSet ((∀' (cMem (cBd 4) (cBd 3) ⇔ cBd 4 =' cBd 1)) ⊓
      exSet ((∀' (cMem (cBd 5) (cBd 4) ⇔ (cBd 5 =' cBd 1 ⊔ cBd 5 =' cBd 2))) ⊓
        (∀' (cMem (cBd 5) (cBd 0) ⇔ (cBd 5 =' cBd 3 ⊔ cBd 5 =' cBd 4)))))

/-- `fMemPair(F, a, b)`: `(a, b) ∈ F` (3 free vars: `0 = F, 1 = a, 2 = b`). -/
def fMemPair : classLang.BoundedFormula Empty 3 :=
  exSet (cMem (cBd 3) (cBd 0) ⊓ mapBdCls ![3, 1, 2] fIsPair)

/-- `fIsInjection(F, x, y)`: `F` is a (class) injection `x ↣ y`
(3 free vars: `0 = F, 1 = x, 2 = y`). -/
def fIsInjection : classLang.BoundedFormula Empty 3 :=
  (∀' (cMem (cBd 3) (cBd 0) ⟹
    exSet (cMem (cBd 4) (cBd 1) ⊓
      exSet (cMem (cBd 5) (cBd 2) ⊓ mapBdCls ![3, 4, 5] fIsPair)))) ⊓
  (allSet (cMem (cBd 3) (cBd 1) ⟹
    exSet (cMem (cBd 4) (cBd 2) ⊓ mapBdCls ![0, 3, 4] fMemPair ⊓
      allSet (mapBdCls ![0, 3, 5] fMemPair ⟹ cBd 5 =' cBd 4)))) ⊓
  (allSet (allSet (allSet
    (mapBdCls ![0, 3, 5] fMemPair ⟹ mapBdCls ![0, 4, 5] fMemPair ⟹ cBd 3 =' cBd 4))))

/-- `fIsInfinite(x)`: `x` is a Tarski-infinite set, i.e., there is no `α ∈ ω₀` and set
injection `f : x ↣ α` (1 free var: `0 = x`). -/
def fIsInfinite : classLang.BoundedFormula Empty 1 :=
  cIsSet (cBd 0) ⊓
    allSet (mapBdCls ![1] fIsOmega ⟹
      ∼(exSet (cMem (cBd 2) (cBd 1) ⊓ exSet (mapBdCls ![3, 0, 2] fIsInjection))))

/-- Recursive relation `t = J_n``s` (3 free vars: `0 = J, 1 = s, 2 = t`):
`n = 0` means `(s, t) ∈ J`, and `n + 1` means `∀ u, u ∈ t ↔ isSet u ∧ ∃ v ∈ s, u = J_n``v`. -/
def fIsImageN : ℕ → classLang.BoundedFormula Empty 3
  | 0 => fMemPair
  | n + 1 =>
      ∀' (cMem (cBd 3) (cBd 2) ⇔
        (cIsSet (cBd 3) ⊓ exSet (cMem (cBd 4) (cBd 1) ⊓ mapBdCls ![0, 4, 3] (fIsImageN n))))

/-- `∀ s (isSet s → ∃ t (isSet t ∧ t = J_k``s))` (1 free var: `0 = J`). -/
def fAllSetsHaveImageN (k : ℕ) : classLang.BoundedFormula Empty 1 :=
  allSet (exSet (mapBdCls ![0, 1, 2] (fIsImageN k)))

/-- Conjunction asserting `∀ s, J_k``s ∈ V` for all `1 ≤ k ≤ n + 1` (1 free var: `0 = J`). -/
def fAllImagesUpTo : ℕ → classLang.BoundedFormula Empty 1
  | 0 => fAllSetsHaveImageN 1
  | n + 1 => fAllImagesUpTo n ⊓ fAllSetsHaveImageN (n + 2)

/-- Internalization schema instance for level `n + 1` (`n = 0, 1, 2, ...`):
for all infinite sets `x, y`, there is a class injection `J : x ↣ y` such that
`J_k``s ∈ V` for every set `s` and every `1 ≤ k ≤ n + 1`. -/
def axInternalize (n : ℕ) : classLang.Sentence :=
  allSet (allSet
    (mapBdCls ![0] fIsInfinite ⟹ mapBdCls ![1] fIsInfinite ⟹
      ∃' (mapBdCls ![2, 0, 1] fIsInjection ⊓ mapBdCls ![2] (fAllImagesUpTo n))))

/-- The complete bi-sorted set/class theory of MathOverflow 406957 with the Internalization
schema for all `n = 1, 2, ...`. -/
def internalizationTheory : classLang.Theory :=
  (relativizeSet '' zfTheory) ∪
    {axClassExt, axSetIsClass, axElemIsSet} ∪
    {σ | ∃ (k : ℕ) (φ : classLang.BoundedFormula Empty (k + 1)), σ = axClassComp k φ} ∪
    {σ | ∃ n : ℕ, σ = axInternalize n}

/-- MathOverflow 406957 asks whether this theory is inconsistent (equivalently, unsatisfiable). -/
theorem main : ¬ internalizationTheory.IsSatisfiable := by
  sorry

end OMA.S_mo_406957
