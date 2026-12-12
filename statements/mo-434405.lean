import Mathlib.ModelTheory.Semantics

/-!
# Can one define in ZFC a directed system of embeddings on the class of all linear orders
# realizing the surreal line as the direct limit?

Source: https://mathoverflow.net/questions/434405

We formalize first-order `ZFC` in the language `LSet = {∈}` (Extensionality, Empty Set, Pairing,
Union, Power Set, Infinity, Regularity, full parameterized Separation and Replacement schemas, and
the Axiom of Choice), set-sized linear orders `ℓ = (X, R)`, order-embeddings, and the surreal
number line `⟨No, ≤⟩` in its canonical Conway-Gonshor sign-expansion representation (functions
from von Neumann ordinals into `2 = {0, 1}` ordered lexicographically with `0 < undefined < 1`).

The main question asks whether one can define in `ZFC` alone (allowing any finite tuple of set
parameters) a directed order `⊴` on the class of all set-sized linear orders and a commutative
directed system of order-embeddings `π_{ℓ₁, ℓ₂} : ℓ₁ → ℓ₂` (`ℓ₁ ⊴ ℓ₂`) whose direct limit is
definably order-isomorphic to the surreal line `⟨No, ≤⟩`.
-/

namespace OMA.S_mo_434405

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

/-- The first-order language of set theory with a single binary membership relation `∈`. -/
def LSet : Language where
  Functions _ := Empty
  Relations
    | 2 => Unit
    | _ => Empty

/-- Atomic membership formula `t₁ ∈ t₂` in `LSet`. -/
def memF {n : ℕ} (t₁ t₂ : LSet.Term (Empty ⊕ Fin n)) : LSet.BoundedFormula Empty n :=
  Relations.boundedFormula₂ () t₁ t₂

/-- Bound de Bruijn variable `i : Fin n` as an `LSet`-term. -/
def bv {n : ℕ} (i : Fin n) : LSet.Term (Empty ⊕ Fin n) :=
  Term.var (Sum.inr i)

/-- Reindex bound variables of an `LSet`-formula along `g : Fin m → Fin n`. -/
def reindex : {m n : ℕ} → (Fin m → Fin n) →
    LSet.BoundedFormula Empty m → LSet.BoundedFormula Empty n
  | _, _, _, .falsum => .falsum
  | _, _, g, .equal t₁ t₂ =>
    .equal (Term.relabel (Sum.map id g) t₁) (Term.relabel (Sum.map id g) t₂)
  | _, _, g, .rel R ts => .rel R (fun i => Term.relabel (Sum.map id g) (ts i))
  | _, _, g, .imp φ₁ φ₂ => .imp (reindex g φ₁) (reindex g φ₂)
  | _, _, g, .all φ =>
    .all (reindex (Fin.lastCases (Fin.last _) (fun i => (g i).castSucc)) φ)

/-- Prefix `k` universal quantifiers to a `BoundedFormula Empty k`, yielding a sentence. -/
def foralls : (k : ℕ) → LSet.BoundedFormula Empty k → LSet.Sentence
  | 0, φ => φ
  | k + 1, φ => foralls k (∀' φ)

/-- Prefix `k` existential quantifiers to a `BoundedFormula Empty k`, yielding a sentence. -/
def existss : (k : ℕ) → LSet.BoundedFormula Empty k → LSet.Sentence
  | 0, φ => φ
  | k + 1, φ => existss k (∃' φ)

/-- Local variable `i : Fin m` after `k` parameter variables. -/
def lv {k m : ℕ} (i : Fin m) : Fin (k + m) :=
  Fin.natAdd k i

/-- Apply a `(k + r)`-variable formula to the `k` leading parameters and local `args`. -/
def ap {k r m : ℕ} (ψ : LSet.BoundedFormula Empty (k + r)) (args : Fin r → Fin (k + m)) :
    LSet.BoundedFormula Empty (k + m) :=
  reindex (Fin.addCases (Fin.castAdd m) args) ψ

/-- Bind `d` universal quantifiers, sending `BoundedFormula Empty (k + (m + d))` to `k + m`. -/
def allN : (d : ℕ) → {k m : ℕ} →
    LSet.BoundedFormula Empty (k + (m + d)) → LSet.BoundedFormula Empty (k + m)
  | 0, _, _, φ => φ
  | d + 1, _, _, φ => allN d (∀' φ)

/-- Bind `d` existential quantifiers, sending `BoundedFormula Empty (k + (m + d))` to `k + m`. -/
def exN : (d : ℕ) → {k m : ℕ} →
    LSet.BoundedFormula Empty (k + (m + d)) → LSet.BoundedFormula Empty (k + m)
  | 0, _, _, φ => φ
  | d + 1, _, _, φ => exN d (∃' φ)

/-! ## First-order axioms of ZFC -/

/-- Axiom of Extensionality: `∀ x y, (∀ z, z ∈ x ↔ z ∈ y) → x = y`. -/
def axExtensionality : LSet.Sentence :=
  ∀' ∀' ((∀' (memF &2 &0 ⇔ memF &2 &1)) ⟹ Term.bdEqual &0 &1)

/-- Axiom of Empty Set: `∃ e, ∀ z, ¬ (z ∈ e)`. -/
def axEmpty : LSet.Sentence :=
  ∃' ∀' (∼(memF &1 &0))

/-- Axiom of Pairing: `∀ a b, ∃ p, ∀ z, z ∈ p ↔ z = a ∨ z = b`. -/
def axPairing : LSet.Sentence :=
  ∀' ∀' ∃' ∀' (memF &3 &2 ⇔ (Term.bdEqual &3 &0 ⊔ Term.bdEqual &3 &1))

/-- Axiom of Union: `∀ x, ∃ u, ∀ z, z ∈ u ↔ ∃ y, y ∈ x ∧ z ∈ y`. -/
def axUnion : LSet.Sentence :=
  ∀' ∃' ∀' (memF &2 &1 ⇔ ∃' (memF &3 &0 ⊓ memF &2 &3))

/-- Axiom of Power Set: `∀ x, ∃ p, ∀ y, y ∈ p ↔ ∀ z, z ∈ y → z ∈ x`. -/
def axPower : LSet.Sentence :=
  ∀' ∃' ∀' (memF &2 &1 ⇔ ∀' (memF &3 &2 ⟹ memF &3 &0))

/-- Axiom of Infinity: `∃ w, (∃ e ∈ w, ∀ z, z ∉ e) ∧ ∀ x ∈ w, ∃ s ∈ w, s = x ∪ {x}`. -/
def axInfinity : LSet.Sentence :=
  ∃' ((∃' (memF &1 &0 ⊓ ∀' (∼(memF &2 &1)))) ⊓
    ∀' (memF &1 &0 ⟹ ∃' (memF &2 &0 ⊓ ∀' (memF &3 &2 ⇔ (memF &3 &1 ⊔ Term.bdEqual &3 &1)))))

/-- Axiom of Regularity (Foundation): `∀ x, (∃ y, y ∈ x) → ∃ y ∈ x, ∀ z ∈ y, z ∉ x`. -/
def axRegularity : LSet.Sentence :=
  ∀' ((∃' (memF &1 &0)) ⟹ ∃' (memF &1 &0 ⊓ ∀' (memF &2 &1 ⟹ ∼(memF &2 &0))))

/-- Axiom Schema of Separation for `ψ(p₀, …, p_{k-1}, z)`. -/
def axSeparation (k : ℕ) (ψ : LSet.BoundedFormula Empty (k + 1)) : LSet.Sentence :=
  foralls (k + 0) <| allN 1 <| exN 1 <| allN 1 <|
    (memF (bv (lv 2)) (bv (lv 1)) ⇔
      (memF (bv (lv 2)) (bv (lv 0)) ⊓ ap ψ ![lv 2]))

/-- Axiom Schema of Replacement for `ψ(p₀, …, p_{k-1}, u, v)`. -/
def axReplacement (k : ℕ) (ψ : LSet.BoundedFormula Empty (k + 2)) : LSet.Sentence :=
  foralls (k + 0) <| allN 1 <|
    ((allN 1 (memF (bv (lv 1)) (bv (lv 0)) ⟹
        allN 2 (ap ψ ![lv 1, lv 2] ⟹
          ap ψ ![lv 1, lv 3] ⟹
          Term.bdEqual (bv (lv 2)) (bv (lv 3))))) ⟹
      (exN 1 <| allN 1 (memF (bv (lv 2)) (bv (lv 1)) ⇔
        exN 1 (memF (bv (lv 3)) (bv (lv 0)) ⊓ ap ψ ![lv 3, lv 2]))))

/-- Axiom of Choice: every family of pairwise-disjoint nonempty sets admits a choice set meeting
each member of the family in a unique element. -/
def axChoice : LSet.Sentence :=
  ∀' ((∀' (memF &1 &0 ⟹
        (∃' (memF &2 &1)) ⊓
          ∀' (memF &2 &0 ⟹ (∃' (memF &3 &1 ⊓ memF &3 &2)) ⟹ Term.bdEqual &1 &2))) ⟹
      ∃' ∀' (memF &2 &0 ⟹
        ∃' ((memF &3 &2 ⊓ memF &3 &1) ⊓
          ∀' ((memF &4 &2 ⊓ memF &4 &1) ⟹ Term.bdEqual &4 &3))))

/-- The complete first-order theory `ZFC` in `LSet`. -/
def ZFC : LSet.Theory :=
  {axExtensionality, axEmpty, axPairing, axUnion, axPower, axInfinity, axRegularity, axChoice} ∪
    {σ | ∃ (k : ℕ) (ψ : LSet.BoundedFormula Empty (k + 1)), σ = axSeparation k ψ} ∪
    {σ | ∃ (k : ℕ) (ψ : LSet.BoundedFormula Empty (k + 2)), σ = axReplacement k ψ}

/-! ## Linear orders, order-embeddings, directed systems, and the surreal line `⟨No, ≤⟩` -/

/-- `s = {a, b}` (with bound variables `0 = s, 1 = a, 2 = b`). -/
def fUPair : LSet.BoundedFormula Empty 3 :=
  ∀' (memF &3 &0 ⇔ (Term.bdEqual &3 &1 ⊔ Term.bdEqual &3 &2))

/-- Instantiate a closed helper formula `θ` of arity `r` at bound variables `args`. -/
def call {r n : ℕ} (θ : LSet.BoundedFormula Empty r) (args : Fin r → Fin n) :
    LSet.BoundedFormula Empty n :=
  reindex args θ

/-- Kuratowski ordered pair `p = {{a}, {a, b}}` (`0 = p, 1 = a, 2 = b`). -/
def fOPair : LSet.BoundedFormula Empty 3 :=
  ∃' ∃' (call fUPair ![3, 1, 1] ⊓ call fUPair ![4, 1, 2] ⊓ call fUPair ![0, 3, 4])

/-- `(a, b) ∈ r` (`0 = r, 1 = a, 2 = b`). -/
def fMemRel : LSet.BoundedFormula Empty 3 :=
  ∃' (call fOPair ![3, 1, 2] ⊓ memF &3 &0)

/-- `(X, R)` is a (reflexive, antisymmetric, transitive, total) linear order (`0 = X, 1 = R`). -/
def fIsLinOrdPair : LSet.BoundedFormula Empty 2 :=
  (∀' (memF &2 &1 ⟹ ∃' (memF &3 &0 ⊓ ∃' (memF &4 &0 ⊓ call fOPair ![2, 3, 4])))) ⊓
    (∀' (memF &2 &0 ⟹ call fMemRel ![1, 2, 2])) ⊓
    (∀' (memF &2 &0 ⟹ ∀' (memF &3 &0 ⟹
      call fMemRel ![1, 2, 3] ⟹ call fMemRel ![1, 3, 2] ⟹ Term.bdEqual &2 &3))) ⊓
    (∀' (memF &2 &0 ⟹ ∀' (memF &3 &0 ⟹ ∀' (memF &4 &0 ⟹
      call fMemRel ![1, 2, 3] ⟹ call fMemRel ![1, 3, 4] ⟹ call fMemRel ![1, 2, 4])))) ⊓
    (∀' (memF &2 &0 ⟹ ∀' (memF &3 &0 ⟹
      call fMemRel ![1, 2, 3] ⊔ call fMemRel ![1, 3, 2])))

/-- `ℓ` is a set-sized linear order `(X, R)` (`0 = ℓ`). -/
def fIsLinOrd : LSet.BoundedFormula Empty 1 :=
  ∃' ∃' (call fOPair ![0, 1, 2] ⊓ call fIsLinOrdPair ![1, 2])

/-- `f` is a function `A → B` (`0 = f, 1 = A, 2 = B`). -/
def fIsFunc : LSet.BoundedFormula Empty 3 :=
  (∀' (memF &3 &0 ⟹ ∃' (memF &4 &1 ⊓ ∃' (memF &5 &2 ⊓ call fOPair ![3, 4, 5])))) ⊓
    (∀' (memF &3 &1 ⟹ ∃' (memF &4 &2 ⊓ call fMemRel ![0, 3, 4] ⊓
      ∀' (call fMemRel ![0, 3, 5] ⟹ Term.bdEqual &5 &4))))

/-- `f : ℓ₁ ↪ ℓ₂` is an order-embedding between linear orders (`0 = ℓ₁, 1 = ℓ₂, 2 = f`). -/
def fIsOrderEmb : LSet.BoundedFormula Empty 3 :=
  ∃' ∃' ∃' ∃'
    (call fOPair ![0, 3, 4] ⊓ call fOPair ![1, 5, 6] ⊓ call fIsFunc ![2, 3, 5] ⊓
      ∀' (memF &7 &3 ⟹ ∀' (memF &8 &3 ⟹
        (call fMemRel ![4, 7, 8] ⇔
          ∃' ∃' (call fMemRel ![2, 7, 9] ⊓ call fMemRel ![2, 8, 10] ⊓
            call fMemRel ![6, 9, 10])))))

/-- `f` is the identity embedding on `ℓ = (X, R)` (`0 = ℓ, 1 = f`). -/
def fIsIdEmb : LSet.BoundedFormula Empty 2 :=
  ∃' ∃' (call fOPair ![0, 2, 3] ⊓
    ∀' (memF &4 &1 ⇔ ∃' (memF &5 &2 ⊓ call fOPair ![4, 5, 5])))

/-- `h = g ∘ f` as relational composition of functions (`0 = f, 1 = g, 2 = h`). -/
def fIsComp : LSet.BoundedFormula Empty 3 :=
  ∀' (memF &3 &2 ⇔ ∃' ∃' (call fOPair ![3, 4, 5] ⊓
    ∃' (call fMemRel ![0, 4, 6] ⊓ call fMemRel ![1, 6, 5])))

/-- `x` is a transitive set (`0 = x`). -/
def fIsTrans : LSet.BoundedFormula Empty 1 :=
  ∀' (memF &1 &0 ⟹ ∀' (memF &2 &1 ⟹ memF &2 &0))

/-- `α` is a von Neumann ordinal (`0 = α`). -/
def fIsOrd : LSet.BoundedFormula Empty 1 :=
  call fIsTrans ![0] ⊓ ∀' (memF &1 &0 ⟹ call fIsTrans ![1])

/-- `z = ∅` (`0 = z`). -/
def fIsZero : LSet.BoundedFormula Empty 1 :=
  ∀' (∼(memF &1 &0))

/-- `o = {∅}` (`0 = o`). -/
def fIsOne : LSet.BoundedFormula Empty 1 :=
  ∀' (memF &1 &0 ⇔ call fIsZero ![1])

/-- `b ∈ {0, 1}` representing the surreal signs `{- , +}` (`0 = b`). -/
def fIsSign : LSet.BoundedFormula Empty 1 :=
  call fIsZero ![0] ⊔ call fIsOne ![0]

/-- `s ∈ No` in Conway-Gonshor sign-expansion form: a function `α → {0, 1}` whose domain `α` is a
von Neumann ordinal (`0 = s`). -/
def fIsSurreal : LSet.BoundedFormula Empty 1 :=
  ∃' (call fIsOrd ![1] ⊓
    (∀' (memF &2 &0 ⟹ ∃' (memF &3 &1 ⊓ ∃' (call fIsSign ![4] ⊓ call fOPair ![2, 3, 4])))) ⊓
    (∀' (memF &2 &1 ⟹ ∃' (call fIsSign ![3] ⊓ call fMemRel ![0, 2, 3] ⊓
      ∀' (call fMemRel ![0, 2, 4] ⟹ Term.bdEqual &4 &3)))))

/-- Strict Conway-Gonshor lexicographic order `s₁ < s₂` on `No` (`0 = s₁, 1 = s₂`):
at the first ordinal `ξ` where `s₁` and `s₂` differ, `0 < undefined < 1`. -/
def fSurrealLt : LSet.BoundedFormula Empty 2 :=
  ∃' (call fIsOrd ![2] ⊓
    (∀' (memF &3 &2 ⟹ ∀' (call fMemRel ![0, 3, 4] ⇔ call fMemRel ![1, 3, 4]))) ⊓
    (((∃' (call fIsZero ![3] ⊓ call fMemRel ![0, 2, 3])) ⊓
        (∃' (call fIsOne ![3] ⊓ call fMemRel ![1, 2, 3]))) ⊔
      ((∼(∃' (call fMemRel ![0, 2, 3])) ⊓
        (∃' (call fIsOne ![3] ⊓ call fMemRel ![1, 2, 3]))) ⊔
      ((∃' (call fIsZero ![3] ⊓ call fMemRel ![0, 2, 3])) ⊓
        (∼(∃' (call fMemRel ![1, 2, 3]))))))
)
/-- Weak surreal order `s₁ ≤ s₂` on `No` (`0 = s₁, 1 = s₂`). -/
def fSurrealLe : LSet.BoundedFormula Empty 2 :=
  Term.bdEqual &0 &1 ⊔ call fSurrealLt ![0, 1]

/-- Induced order `(ℓ₁, x₁) ≤ (ℓ₂, x₂)` in the direct limit of `(𝓛, φ_le, φ_sys)`
(context `k + 4` with local variables `0 = ℓ₁, 1 = x₁, 2 = ℓ₂, 3 = x₂`). -/
def fDirLimLe (k : ℕ)
    (φ_le : LSet.BoundedFormula Empty (k + 2))
    (φ_sys : LSet.BoundedFormula Empty (k + 3)) :
    LSet.BoundedFormula Empty (k + 4) :=
  exN 3 <|
    (call fOPair ![lv 4, lv 5, lv 6] ⊓
      call fIsLinOrdPair ![lv 5, lv 6] ⊓
      ap φ_le ![lv 0, lv 4] ⊓
      ap φ_le ![lv 2, lv 4] ⊓
      (exN 4
        (ap φ_sys ![lv 0, lv 4, lv 7] ⊓
          ap φ_sys ![lv 2, lv 4, lv 8] ⊓
          call fMemRel ![lv 7, lv 1, lv 9] ⊓
          call fMemRel ![lv 8, lv 3, lv 10] ⊓
          call fMemRel ![lv 6, lv 9, lv 10])))

/-- `definesSurrealDirectLimit k φ_le φ_sys φ_iso` asserts that for some `k`-tuple of set
parameters `p`, `φ_le(p, ·, ·)` defines a directed partial order on the class of all set-sized
linear orders, `φ_sys(p, ℓ₁, ℓ₂, ·)` defines a commutative directed system of order-embeddings
`ℓ₁ ↪ ℓ₂`, and `φ_iso(p, ·, ·, ·)` defines an order-isomorphism from the direct limit of this
system onto the surreal line `⟨No, ≤⟩`. -/
def definesSurrealDirectLimit (k : ℕ)
    (φ_le : LSet.BoundedFormula Empty (k + 2))
    (φ_sys : LSet.BoundedFormula Empty (k + 3))
    (φ_iso : LSet.BoundedFormula Empty (k + 3)) : LSet.Sentence :=
  existss (k + 0) <|
    (allN 1 (call fIsLinOrd ![lv 0] ⟹ ap φ_le ![lv 0, lv 0])) ⊓
    (allN 2 (call fIsLinOrd ![lv 0] ⟹ call fIsLinOrd ![lv 1] ⟹
      ap φ_le ![lv 0, lv 1] ⟹ ap φ_le ![lv 1, lv 0] ⟹
      Term.bdEqual (bv (lv 0)) (bv (lv 1)))) ⊓
    (allN 3 (call fIsLinOrd ![lv 0] ⟹ call fIsLinOrd ![lv 1] ⟹
      call fIsLinOrd ![lv 2] ⟹ ap φ_le ![lv 0, lv 1] ⟹
      ap φ_le ![lv 1, lv 2] ⟹ ap φ_le ![lv 0, lv 2])) ⊓
    (allN 2 (call fIsLinOrd ![lv 0] ⟹ call fIsLinOrd ![lv 1] ⟹
      exN 1 (call fIsLinOrd ![lv 2] ⊓ ap φ_le ![lv 0, lv 2] ⊓
        ap φ_le ![lv 1, lv 2]))) ⊓
    (allN 2 (call fIsLinOrd ![lv 0] ⟹ call fIsLinOrd ![lv 1] ⟹
      ap φ_le ![lv 0, lv 1] ⟹
      exN 1 (call fIsOrderEmb ![lv 0, lv 1, lv 2] ⊓
        ap φ_sys ![lv 0, lv 1, lv 2] ⊓
        allN 1 (ap φ_sys ![lv 0, lv 1, lv 3] ⟹
          Term.bdEqual (bv (lv 3)) (bv (lv 2)))))) ⊓
    (allN 1 (call fIsLinOrd ![lv 0] ⟹ allN 1 (call fIsIdEmb ![lv 0, lv 1] ⟹
      ap φ_sys ![lv 0, lv 0, lv 1]))) ⊓
    (allN 3 (call fIsLinOrd ![lv 0] ⟹ call fIsLinOrd ![lv 1] ⟹
      call fIsLinOrd ![lv 2] ⟹ ap φ_le ![lv 0, lv 1] ⟹
      ap φ_le ![lv 1, lv 2] ⟹
      allN 3 (ap φ_sys ![lv 0, lv 1, lv 3] ⟹
        ap φ_sys ![lv 1, lv 2, lv 4] ⟹
        call fIsComp ![lv 3, lv 4, lv 5] ⟹
        ap φ_sys ![lv 0, lv 2, lv 5]))) ⊓
    (allN 3 (call fOPair ![lv 0, lv 1, lv 2] ⟹
      call fIsLinOrdPair ![lv 1, lv 2] ⟹
      allN 1 (memF (bv (lv 3)) (bv (lv 1)) ⟹
        exN 1 (call fIsSurreal ![lv 4] ⊓ ap φ_iso ![lv 0, lv 3, lv 4] ⊓
          allN 1 (ap φ_iso ![lv 0, lv 3, lv 5] ⟹
            Term.bdEqual (bv (lv 5)) (bv (lv 4))))))) ⊓
    (allN 6 <|
      (call fOPair ![lv 0, lv 1, lv 2] ⟹
        call fIsLinOrdPair ![lv 1, lv 2] ⟹
        call fOPair ![lv 3, lv 4, lv 5] ⟹
        call fIsLinOrdPair ![lv 4, lv 5] ⟹
        allN 1 (memF (bv (lv 6)) (bv (lv 1)) ⟹
          allN 1 (memF (bv (lv 7)) (bv (lv 4)) ⟹
            allN 2 (ap φ_iso ![lv 0, lv 6, lv 8] ⟹
              ap φ_iso ![lv 3, lv 7, lv 9] ⟹
              (ap (fDirLimLe k φ_le φ_sys) ![lv 0, lv 6, lv 3, lv 7] ⇔
                call fSurrealLe ![lv 8, lv 9])))))) ⊓
    (allN 1 (call fIsSurreal ![lv 0] ⟹
      exN 3 (call fOPair ![lv 1, lv 2, lv 3] ⊓
        call fIsLinOrdPair ![lv 2, lv 3] ⊓
        exN 1 (memF (bv (lv 4)) (bv (lv 2)) ⊓
          ap φ_iso ![lv 1, lv 4, lv 0]))))

/-- Main Question of MO 434405: in `ZFC`, can one define (possibly with set parameters) a directed
order on the class of all linear orders and a commutative directed system of order-embeddings
whose direct limit is definably order-isomorphic to the surreal line `⟨No, ≤⟩`? -/
theorem main :
    ∃ (k : ℕ)
      (φ_le : LSet.BoundedFormula Empty (k + 2))
      (φ_sys : LSet.BoundedFormula Empty (k + 3))
      (φ_iso : LSet.BoundedFormula Empty (k + 3)),
      ∀ (M : Type) [LSet.Structure M] [Nonempty M],
        M ⊨ ZFC → M ⊨ definesSurrealDirectLimit k φ_le φ_sys φ_iso := by
  sorry

end OMA.S_mo_434405
