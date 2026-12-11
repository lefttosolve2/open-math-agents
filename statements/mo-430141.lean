import Mathlib

/-!
# Ackermann set theory without extensionality?

Source: https://mathoverflow.net/questions/430141

We formalize Ackermann set theory (Ackermann 1956) in the first-order relational language
`{∈, M}` (binary membership relation `∈` and unary set-predicate `M`), with axioms:
1. Class comprehension (for arbitrary `{∈, M}`-formulas with parameters),
2. Extensionality,
3. Completeness/hereditariness of `M` (elements and subclasses of sets are sets),
4. Ackermann's reflection schema (for pure `{∈}`-formulas with set parameters).

We ask whether Ackermann set theory is (relatively) interpreted by Ackermann set theory
without the axiom of extensionality, via a 1-dimensional parameter-free first-order
interpretation with definable domain, equivalence relation interpreting equality, and
congruent interpretations of `M` and `∈`.
-/

namespace OMA.S_mo_430141

open FirstOrder FirstOrder.Language

/-- The single binary membership relation symbol of the pure set-theoretic language `{∈}`. -/
inductive MemRel : ℕ → Type
  | mem : MemRel 2

/-- The pure first-order language `{∈}` (without the set predicate `M`). -/
def memLang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations := MemRel

/-- The relation symbols of Ackermann's language `{∈, M}`. -/
inductive AckRel : ℕ → Type
  | isSet : AckRel 1
  | mem : AckRel 2

/-- The first-order language `{∈, M}` of Ackermann set theory. -/
def ackLang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations := AckRel

/-- The canonical inclusion of the pure membership language `{∈}` into `{∈, M}`. -/
def memToAck : memLang →ᴸ ackLang where
  onFunction _ f := Empty.elim f
  onRelation
    | _, .mem => .mem

/-- Atomic formula `M(t)` ("`t` is a set") in `ackLang`. -/
def isSetRel {α : Type*} {n : ℕ} (t : ackLang.Term (α ⊕ Fin n)) :
    ackLang.BoundedFormula α n :=
  Relations.boundedFormula₁ AckRel.isSet t

/-- Atomic formula `t₁ ∈ t₂` in `ackLang`. -/
def memRel {α : Type*} {n : ℕ} (t₁ t₂ : ackLang.Term (α ⊕ Fin n)) :
    ackLang.BoundedFormula α n :=
  Relations.boundedFormula₂ AckRel.mem t₁ t₂

/-- Conjunction stating that all `n` bound variables `&0, ..., &(n-1)` satisfy `M`. -/
def allParamsSet : (n : ℕ) → ackLang.BoundedFormula Empty n
  | 0 => ⊤
  | n + 1 =>
    (allParamsSet n).castLE (Nat.le_succ n) ⊓ isSetRel (&(Fin.last n))

/-- Ackermann's Class Comprehension axiom for a formula `φ(p₀, ..., pₙ₋₁, x)` in `{∈, M}`:
`∀ p₀ ... pₙ₋₁, ∃ y, ∀ x, x ∈ y ↔ M(x) ∧ φ(p₀, ..., pₙ₋₁, x)`. -/
def classCompAxiom {n : ℕ} (φ : ackLang.BoundedFormula Empty (n + 1)) :
    ackLang.Sentence :=
  BoundedFormula.alls (n := n)
    (BoundedFormula.ex
      (BoundedFormula.all
        (BoundedFormula.iff
          (memRel (&(Fin.last (n + 1))) (&(Fin.castSucc (Fin.last n))))
          (isSetRel (&(Fin.last (n + 1))) ⊓ φ.liftAt 1 n))))

/-- The Axiom of Extensionality: `∀ x y, (∀ z, z ∈ x ↔ z ∈ y) → x = y`. -/
def extensionalityAxiom : ackLang.Sentence :=
  BoundedFormula.all
    (BoundedFormula.all
      (BoundedFormula.imp
        (BoundedFormula.all
          (BoundedFormula.iff (memRel (&(2 : Fin 3)) (&(0 : Fin 3)))
            (memRel (&(2 : Fin 3)) (&(1 : Fin 3)))))
        (BoundedFormula.equal (&(0 : Fin 2)) (&(1 : Fin 2)))))

/-- Completeness (hereditariness) of the set predicate `M`:
`∀ x y, M(x) ∧ (y ∈ x ∨ ∀ z, z ∈ y → z ∈ x) → M(y)`. -/
def completenessAxiom : ackLang.Sentence :=
  BoundedFormula.all
    (BoundedFormula.all
      (BoundedFormula.imp
        (isSetRel (&(0 : Fin 2)) ⊓
          (memRel (&(1 : Fin 2)) (&(0 : Fin 2)) ⊔
            BoundedFormula.all
              (BoundedFormula.imp (memRel (&(2 : Fin 3)) (&(1 : Fin 3)))
                (memRel (&(2 : Fin 3)) (&(0 : Fin 3))))))
        (isSetRel (&(1 : Fin 2)))))

/-- Ackermann's Reflection Schema for a pure `{∈}`-formula `φ(p₀, ..., pₙ₋₁, x)`:
`∀ p₀ ... pₙ₋₁, (⋀ᵢ M(pᵢ)) ∧ (∀ x, φ(p̄, x) → M(x)) → ∃ y, M(y) ∧ ∀ x, x ∈ y ↔ φ(p̄, x)`. -/
def ackermannSchemaAxiom {n : ℕ} (φ : memLang.BoundedFormula Empty (n + 1)) :
    ackLang.Sentence :=
  let ψ : ackLang.BoundedFormula Empty (n + 1) := memToAck.onBoundedFormula φ
  BoundedFormula.alls (n := n)
    (BoundedFormula.imp
      (allParamsSet n ⊓
        BoundedFormula.all (BoundedFormula.imp ψ (isSetRel (&(Fin.last n)))))
      (BoundedFormula.ex
        (isSetRel (&(Fin.last n)) ⊓
          BoundedFormula.all
            (BoundedFormula.iff
              (memRel (&(Fin.last (n + 1))) (&(Fin.castSucc (Fin.last n))))
              (ψ.liftAt 1 n)))))

/-- Ackermann set theory without the axiom of extensionality (`A - Ext`). -/
def ackermannWithoutExt : ackLang.Theory :=
  {completenessAxiom} ∪
    (⋃ (n : ℕ), Set.range (classCompAxiom (n := n))) ∪
    (⋃ (n : ℕ), Set.range (ackermannSchemaAxiom (n := n)))

/-- Ackermann set theory (`A`). -/
def ackermannTheory : ackLang.Theory :=
  insert extensionalityAxiom ackermannWithoutExt

/-- Extract the variable from a term in the purely relational language `ackLang`. -/
def termVar {α : Type*} : ackLang.Term α → α
  | .var a => a
  | .func f _ => Empty.elim f

/-- A 1-dimensional parameter-free first-order interpretation of `ackLang` in `ackLang`. -/
structure AckInterpretation where
  /-- Definable domain formula `δ(x)`. -/
  domain : ackLang.Formula (Fin 1)
  /-- Definable equivalence relation `E(x, y)` interpreting equality `x = y`. -/
  eqRel : ackLang.Formula (Fin 2)
  /-- Definable formula `M^I(x)` interpreting the set predicate `M(x)`. -/
  isSetFormula : ackLang.Formula (Fin 1)
  /-- Definable formula `x ∈^I y` interpreting membership `x ∈ y`. -/
  memFormula : ackLang.Formula (Fin 2)

/-- Syntactic translation of an `ackLang`-formula along `I`. -/
def AckInterpretation.translate (I : AckInterpretation) {α : Type*} :
    ∀ {n : ℕ}, ackLang.BoundedFormula α n → ackLang.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => BoundedFormula.relabel ![termVar t₁, termVar t₂] I.eqRel
  | _, .rel .isSet ts => BoundedFormula.relabel ![termVar (ts 0)] I.isSetFormula
  | _, .rel .mem ts => BoundedFormula.relabel ![termVar (ts 0), termVar (ts 1)] I.memFormula
  | _, .imp φ₁ φ₂ => (I.translate φ₁).imp (I.translate φ₂)
  | n, .all φ =>
    BoundedFormula.all
      (BoundedFormula.imp
        (BoundedFormula.relabel ![Sum.inr (Fin.last n)] I.domain)
        (I.translate φ))

/-- Sentence asserting that the interpreted domain `δ` is nonempty: `∃ x, δ(x)`. -/
def AckInterpretation.domainNonemptySentence (I : AckInterpretation) : ackLang.Sentence :=
  BoundedFormula.ex (BoundedFormula.relabel ![Sum.inr (0 : Fin 1)] I.domain)

/-- Sentence asserting reflexivity of `E` on `δ`. -/
def AckInterpretation.eqReflSentence (I : AckInterpretation) : ackLang.Sentence :=
  BoundedFormula.all
    (BoundedFormula.imp
      (BoundedFormula.relabel ![Sum.inr (0 : Fin 1)] I.domain)
      (BoundedFormula.relabel ![Sum.inr (0 : Fin 1), Sum.inr (0 : Fin 1)] I.eqRel))

/-- Sentence asserting symmetry of `E` on `δ`. -/
def AckInterpretation.eqSymmSentence (I : AckInterpretation) : ackLang.Sentence :=
  BoundedFormula.alls (n := 2)
    (BoundedFormula.imp
      (BoundedFormula.relabel ![Sum.inr (0 : Fin 2)] I.domain ⊓
        BoundedFormula.relabel ![Sum.inr (1 : Fin 2)] I.domain ⊓
        BoundedFormula.relabel ![Sum.inr (0 : Fin 2), Sum.inr (1 : Fin 2)] I.eqRel)
      (BoundedFormula.relabel ![Sum.inr (1 : Fin 2), Sum.inr (0 : Fin 2)] I.eqRel))

/-- Sentence asserting transitivity of `E` on `δ`. -/
def AckInterpretation.eqTransSentence (I : AckInterpretation) : ackLang.Sentence :=
  BoundedFormula.alls (n := 3)
    (BoundedFormula.imp
      (BoundedFormula.relabel ![Sum.inr (0 : Fin 3)] I.domain ⊓
        BoundedFormula.relabel ![Sum.inr (1 : Fin 3)] I.domain ⊓
        BoundedFormula.relabel ![Sum.inr (2 : Fin 3)] I.domain ⊓
        BoundedFormula.relabel ![Sum.inr (0 : Fin 3), Sum.inr (1 : Fin 3)] I.eqRel ⊓
        BoundedFormula.relabel ![Sum.inr (1 : Fin 3), Sum.inr (2 : Fin 3)] I.eqRel)
      (BoundedFormula.relabel ![Sum.inr (0 : Fin 3), Sum.inr (2 : Fin 3)] I.eqRel))

/-- Sentence asserting that `M^I` is a congruence for `E` on `δ`. -/
def AckInterpretation.isSetCongrSentence (I : AckInterpretation) : ackLang.Sentence :=
  BoundedFormula.alls (n := 2)
    (BoundedFormula.imp
      (BoundedFormula.relabel ![Sum.inr (0 : Fin 2)] I.domain ⊓
        BoundedFormula.relabel ![Sum.inr (1 : Fin 2)] I.domain ⊓
        BoundedFormula.relabel ![Sum.inr (0 : Fin 2), Sum.inr (1 : Fin 2)] I.eqRel ⊓
        BoundedFormula.relabel ![Sum.inr (0 : Fin 2)] I.isSetFormula)
      (BoundedFormula.relabel ![Sum.inr (1 : Fin 2)] I.isSetFormula))

/-- Sentence asserting that `∈^I` is a congruence for `E` on `δ`. -/
def AckInterpretation.memCongrSentence (I : AckInterpretation) : ackLang.Sentence :=
  BoundedFormula.alls (n := 4)
    (BoundedFormula.imp
      (BoundedFormula.relabel ![Sum.inr (0 : Fin 4)] I.domain ⊓
        BoundedFormula.relabel ![Sum.inr (1 : Fin 4)] I.domain ⊓
        BoundedFormula.relabel ![Sum.inr (2 : Fin 4)] I.domain ⊓
        BoundedFormula.relabel ![Sum.inr (3 : Fin 4)] I.domain ⊓
        BoundedFormula.relabel ![Sum.inr (0 : Fin 4), Sum.inr (1 : Fin 4)] I.eqRel ⊓
        BoundedFormula.relabel ![Sum.inr (2 : Fin 4), Sum.inr (3 : Fin 4)] I.eqRel ⊓
        BoundedFormula.relabel ![Sum.inr (0 : Fin 4), Sum.inr (2 : Fin 4)] I.memFormula)
      (BoundedFormula.relabel ![Sum.inr (1 : Fin 4), Sum.inr (3 : Fin 4)] I.memFormula))

/-- `I` is a valid interpretation of `T₁` in `T₂`: `T₂` entails domain nonemptiness,
equivalence-relation and congruence axioms for `I`, and the translation of every theorem of
`T₁`. -/
def AckInterpretation.IsInterpretation
    (I : AckInterpretation) (T₂ T₁ : ackLang.Theory) : Prop :=
  (T₂ ⊨ᵇ I.domainNonemptySentence) ∧
  (T₂ ⊨ᵇ I.eqReflSentence) ∧
  (T₂ ⊨ᵇ I.eqSymmSentence) ∧
  (T₂ ⊨ᵇ I.eqTransSentence) ∧
  (T₂ ⊨ᵇ I.isSetCongrSentence) ∧
  (T₂ ⊨ᵇ I.memCongrSentence) ∧
  (∀ σ : ackLang.Sentence, (T₁ ⊨ᵇ σ) → (T₂ ⊨ᵇ I.translate σ))

/-- Theory `T₁` is interpreted by theory `T₂`. -/
def Interprets (T₂ T₁ : ackLang.Theory) : Prop :=
  ∃ I : AckInterpretation, I.IsInterpretation T₂ T₁

/-- Ackermann set theory is interpreted by Ackermann set theory without extensionality. -/
theorem main : Interprets ackermannWithoutExt ackermannTheory := by
  sorry

end OMA.S_mo_430141
