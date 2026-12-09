import Mathlib.Data.Fin.Basic

/-!
# Can SOL characterize its own equivalence notion, without "scaffolding," for graphs?

Source: https://mathoverflow.net/questions/416067

For a logic `ℒ`, MathOverflow 416067 defines the property `(*)_ℒ`: there is no `ℒ`-sentence `φ`
such that for all graphs `A, B`, `A ≡_ℒ B ↔ A ⊕ B ⊨_ℒ φ`, where a graph is a structure in the
language of a single binary relation symbol and `A ⊕ B` is the disjoint union of `A` and `B`
together with unary predicates `X, Y` naming the `A`-part and the `B`-part respectively.

The question asks whether `¬(*)_SOL` is consistent with `ZFC`, i.e., whether there can exist a
second-order sentence `θ` (under full standard semantics, with first-order quantification and
quantification over `k`-ary relations and `k`-ary functions for all `k : ℕ`) such that for all
nonempty graphs `A, B`, `A ≡_SOL B ↔ A ⊕ B ⊨_SOL θ`.

We formalize full polyadic second-order logic `SOL` with standard semantics over purely relational
signatures (`RelSig`), `Graph` (a single binary relation symbol), and `disjointUnion A B` (the
disjoint union with unary predicates `inLeft` and `inRight`). Following standard model theory,
structures are assumed nonempty; a disproof `¬ main` in Lean 4 using only standard axioms
establishes `(*)_SOL` directly in `ZFC`, refuting consistency of `¬(*)_SOL` with `ZFC`.
-/

namespace OMA.S_mo_416067

/-- A purely relational signature specifying a type of relation symbols and their finite arities. -/
structure RelSig : Type 1 where
  /-- The type of relation symbols. -/
  Sym : Type
  /-- The arity of each relation symbol. -/
  arity : Sym → ℕ

/-- Terms of full polyadic second-order logic (over a relational signature), built from individual
variables and `k`-ary function variables of arbitrary arity `k : ℕ`. -/
inductive Term : Type
  /-- A first-order individual variable indexed by `ℕ`. -/
  | var (idx : ℕ) : Term
  /-- Application of a `k`-ary second-order function variable indexed by `idx` to `k` terms. -/
  | fapp (k idx : ℕ) (args : Fin k → Term) : Term

/-- Formulas of full polyadic second-order logic over a relational signature `S`. -/
inductive Formula (S : RelSig) : Type
  /-- Equality between two terms. -/
  | eq (t₁ t₂ : Term) : Formula S
  /-- Application of a non-logical relation symbol of `S`. -/
  | rel (s : S.Sym) (args : Fin (S.arity s) → Term) : Formula S
  /-- Application of a `k`-ary second-order relation variable indexed by `idx`. -/
  | rvar (k idx : ℕ) (args : Fin k → Term) : Formula S
  /-- Falsity (`⊥`). -/
  | bot : Formula S
  /-- Implication (`→`). -/
  | imp (φ ψ : Formula S) : Formula S
  /-- First-order existential quantification (`∃ x_idx, φ`). -/
  | exFO (idx : ℕ) (φ : Formula S) : Formula S
  /-- Second-order existential quantification over `k`-ary relations (`∃ R^k_idx, φ`). -/
  | exRel (k idx : ℕ) (φ : Formula S) : Formula S
  /-- Second-order existential quantification over `k`-ary functions (`∃ f^k_idx, φ`). -/
  | exFun (k idx : ℕ) (φ : Formula S) : Formula S

/-- Predicate indicating that individual variable `i` occurs free in a term. -/
def Term.hasFreeFO (i : ℕ) : Term → Prop
  | .var j => i = j
  | .fapp _ _ args => ∃ m, (args m).hasFreeFO i

/-- Predicate indicating that `k`-ary function variable `i` occurs free in a term. -/
def Term.hasFreeFun (k i : ℕ) : Term → Prop
  | .var _ => False
  | .fapp k' j args => (k = k' ∧ i = j) ∨ ∃ m, (args m).hasFreeFun k i

/-- Predicate indicating that individual variable `i` occurs free in a formula. -/
def Formula.hasFreeFO {S : RelSig} (i : ℕ) : Formula S → Prop
  | .eq t₁ t₂ => t₁.hasFreeFO i ∨ t₂.hasFreeFO i
  | .rel _ args => ∃ m, (args m).hasFreeFO i
  | .rvar _ _ args => ∃ m, (args m).hasFreeFO i
  | .bot => False
  | .imp φ ψ => φ.hasFreeFO i ∨ ψ.hasFreeFO i
  | .exFO j φ => i ≠ j ∧ φ.hasFreeFO i
  | .exRel _ _ φ => φ.hasFreeFO i
  | .exFun _ _ φ => φ.hasFreeFO i

/-- Predicate indicating that `k`-ary relation variable `i` occurs free in a formula. -/
def Formula.hasFreeRel {S : RelSig} (k i : ℕ) : Formula S → Prop
  | .eq _ _ => False
  | .rel _ _ => False
  | .rvar k' j _ => k = k' ∧ i = j
  | .bot => False
  | .imp φ ψ => φ.hasFreeRel k i ∨ ψ.hasFreeRel k i
  | .exFO _ φ => φ.hasFreeRel k i
  | .exRel k' j φ => ¬ (k = k' ∧ i = j) ∧ φ.hasFreeRel k i
  | .exFun _ _ φ => φ.hasFreeRel k i

/-- Predicate indicating that `k`-ary function variable `i` occurs free in a formula. -/
def Formula.hasFreeFun {S : RelSig} (k i : ℕ) : Formula S → Prop
  | .eq t₁ t₂ => t₁.hasFreeFun k i ∨ t₂.hasFreeFun k i
  | .rel _ args => ∃ m, (args m).hasFreeFun k i
  | .rvar _ _ args => ∃ m, (args m).hasFreeFun k i
  | .bot => False
  | .imp φ ψ => φ.hasFreeFun k i ∨ ψ.hasFreeFun k i
  | .exFO _ φ => φ.hasFreeFun k i
  | .exRel _ _ φ => φ.hasFreeFun k i
  | .exFun k' j φ => ¬ (k = k' ∧ i = j) ∧ φ.hasFreeFun k i

/-- A formula is a sentence if it has no free first-order, relation, or function variables. -/
def Formula.IsSentence {S : RelSig} (φ : Formula S) : Prop :=
  (∀ i, ¬ φ.hasFreeFO i) ∧ (∀ k i, ¬ φ.hasFreeRel k i) ∧ (∀ k i, ¬ φ.hasFreeFun k i)

/-- The type of second-order sentences over a relational signature `S`. -/
abbrev Sentence (S : RelSig) : Type := { φ : Formula S // φ.IsSentence }

/-- A first-order/second-order structure interpreting a relational signature `S`. -/
structure RelStruct (S : RelSig) : Type 1 where
  /-- The underlying domain of the structure. -/
  Carrier : Type
  /-- Interpretation of each relation symbol of `S`. -/
  interp : (s : S.Sym) → (Fin (S.arity s) → Carrier) → Prop

/-- A full standard variable assignment on a domain `M`. -/
structure Assignment (M : Type) : Type where
  /-- Assignment of individual variables. -/
  fo : ℕ → M
  /-- Assignment of `k`-ary relation variables (ranging over all `k`-ary relations on `M`). -/
  rel : (k : ℕ) → ℕ → (Fin k → M) → Prop
  /-- Assignment of `k`-ary function variables (ranging over all `k`-ary functions on `M`). -/
  fn : (k : ℕ) → ℕ → (Fin k → M) → M

/-- Update the individual variable `idx` in an assignment `ρ`. -/
def updateFO {M : Type} (ρ : Assignment M) (idx : ℕ) (a : M) : Assignment M where
  fo j := if j = idx then a else ρ.fo j
  rel := ρ.rel
  fn := ρ.fn

/-- Update the `k`-ary relation variable `idx` in an assignment `ρ`. -/
def updateRel {M : Type} (ρ : Assignment M) (k idx : ℕ)
    (R : (Fin k → M) → Prop) : Assignment M where
  fo := ρ.fo
  rel k' j v :=
    if h : k' = k then
      if j = idx then R (fun i => v (Fin.cast h.symm i)) else ρ.rel k' j v
    else ρ.rel k' j v
  fn := ρ.fn

/-- Update the `k`-ary function variable `idx` in an assignment `ρ`. -/
def updateFun {M : Type} (ρ : Assignment M) (k idx : ℕ)
    (f : (Fin k → M) → M) : Assignment M where
  fo := ρ.fo
  rel := ρ.rel
  fn k' j v :=
    if h : k' = k then
      if j = idx then f (fun i => v (Fin.cast h.symm i)) else ρ.fn k' j v
    else ρ.fn k' j v

/-- Evaluate a term in domain `M` under variable assignment `ρ`. -/
def Term.eval {M : Type} (ρ : Assignment M) : Term → M
  | .var i => ρ.fo i
  | .fapp k idx args => ρ.fn k idx (fun m => (args m).eval ρ)

/-- Standard full second-order satisfaction of a formula under assignment `ρ`. -/
def Formula.eval {S : RelSig} (M : RelStruct S) : Assignment M.Carrier → Formula S → Prop
  | ρ, .eq t₁ t₂ => t₁.eval ρ = t₂.eval ρ
  | ρ, .rel s args => M.interp s (fun m => (args m).eval ρ)
  | ρ, .rvar k idx args => ρ.rel k idx (fun m => (args m).eval ρ)
  | _, .bot => False
  | ρ, .imp φ ψ => φ.eval M ρ → ψ.eval M ρ
  | ρ, .exFO idx φ => ∃ a : M.Carrier, φ.eval M (updateFO ρ idx a)
  | ρ, .exRel k idx φ => ∃ R : (Fin k → M.Carrier) → Prop, φ.eval M (updateRel ρ k idx R)
  | ρ, .exFun k idx φ => ∃ f : (Fin k → M.Carrier) → M.Carrier, φ.eval M (updateFun ρ k idx f)

/-- A structure satisfies a sentence if the sentence evaluates to `True` under every assignment. -/
def Satisfies {S : RelSig} (M : RelStruct S) (φ : Sentence S) : Prop :=
  ∀ ρ : Assignment M.Carrier, φ.1.eval M ρ

/-- Two structures are `SOL`-equivalent if they satisfy the same second-order sentences. -/
def SolEquiv {S : RelSig} (M N : RelStruct S) : Prop :=
  ∀ φ : Sentence S, Satisfies M φ ↔ Satisfies N φ

/-- The signature of graphs (a single binary relation symbol). -/
abbrev graphSig : RelSig where
  Sym := Unit
  arity _ := 2

/-- Relation symbols for the tagged disjoint union `A ⊕ B` of two graphs. -/
inductive SumSym : Type
  /-- The binary edge relation symbol. -/
  | edge
  /-- Unary predicate naming the `A`-part. -/
  | inLeft
  /-- Unary predicate naming the `B`-part. -/
  | inRight

/-- The signature `{E, X, Y}` of the tagged disjoint union `A ⊕ B`. -/
abbrev sumSig : RelSig where
  Sym := SumSym
  arity
    | .edge => 2
    | .inLeft => 1
    | .inRight => 1

/-- A graph: a set equipped with a single binary relation. -/
structure Graph : Type 1 where
  /-- The vertex type. -/
  Carrier : Type
  /-- The binary relation symbol interpretation. -/
  edge : Carrier → Carrier → Prop

/-- View a `Graph` as a `RelStruct graphSig`. -/
abbrev Graph.toStruct (A : Graph) : RelStruct graphSig where
  Carrier := A.Carrier
  interp _ v := A.edge (v (0 : Fin 2)) (v (1 : Fin 2))

/-- The disjoint-union binary relation on `α ⊕ β` (no cross-edges). -/
def sumEdge {α β : Type} (rA : α → α → Prop) (rB : β → β → Prop) :
    α ⊕ β → α ⊕ β → Prop
  | Sum.inl a₁, Sum.inl a₂ => rA a₁ a₂
  | Sum.inr b₁, Sum.inr b₂ => rB b₁ b₂
  | _, _ => False

/-- The unary predicate naming the left summand of `α ⊕ β`. -/
def isLeft {α β : Type} : α ⊕ β → Prop
  | Sum.inl _ => True
  | Sum.inr _ => False

/-- The unary predicate naming the right summand of `α ⊕ β`. -/
def isRight {α β : Type} : α ⊕ β → Prop
  | Sum.inl _ => False
  | Sum.inr _ => True

/-- The tagged disjoint union `A ⊕ B` of two graphs, with unary predicates `inLeft` and `inRight`
naming the `A`-part and `B`-part respectively. -/
abbrev disjointUnion (A B : Graph) : RelStruct sumSig where
  Carrier := A.Carrier ⊕ B.Carrier
  interp
    | .edge, v => sumEdge A.edge B.edge (v (0 : Fin 2)) (v (1 : Fin 2))
    | .inLeft, v => isLeft (v (0 : Fin 1))
    | .inRight, v => isRight (v (0 : Fin 1))

/-- Negation of `(*)_SOL`: there exists a second-order sentence `θ` in the signature `{E, X, Y}`
that characterizes `SOL`-equivalence of all nonempty graphs via their tagged disjoint union
`A ⊕ B`. -/
theorem main :
    ∃ θ : Sentence sumSig,
      ∀ (A B : Graph), Nonempty A.Carrier → Nonempty B.Carrier →
        (SolEquiv A.toStruct B.toStruct ↔ Satisfies (disjointUnion A B) θ) := by
  sorry

end OMA.S_mo_416067
