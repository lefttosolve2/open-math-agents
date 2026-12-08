import Mathlib.Computability.Partrec

/-!
# Turing degree of finding independent formulas

Source: https://mathoverflow.net/questions/239464

By Isaacson's characterization of true arithmetic and Tarski's undefinability of truth, every
omega-consistent extension `T` of Robinson's arithmetic `Q` whose set of Goedel numbers of axioms
is defined by a `Sigma_n` formula is incomplete. Even restricted to `Sigma_4` formulas, no
computable partial function `f` sends the Goedel number of every such formula `sigma(x)` to the
Goedel number of a sentence independent of the theory `T` defined by `sigma`. Using oracle
`0^(4)` one can enumerate the graph of such a partial function `f`, so the graph is `0^(4)`-r.e.
and has Turing degree at most `0^(5)`.

Payam Seraji asks whether the Turing degree of the graph of such a partial function `f` must be
`0^(5)`, or whether it can be strictly less than `0^(5)`.
-/

namespace OMA.S_mo_239464

/-- Terms of first-order arithmetic in the signature `{0, S, +, *}`. -/
inductive Term : Type
  | var : ℕ → Term
  | zero : Term
  | succ : Term → Term
  | add : Term → Term → Term
  | mul : Term → Term → Term

/-- Formulas of first-order arithmetic with equality, `⊥`, implication, and `∀`. -/
inductive Formula : Type
  | eq : Term → Term → Formula
  | bot : Formula
  | imp : Formula → Formula → Formula
  | all : ℕ → Formula → Formula

/-- Negation `¬ φ`, defined as `φ → ⊥`. -/
def Formula.neg (φ : Formula) : Formula :=
  Formula.imp φ Formula.bot

/-- Disjunction `φ ∨ ψ`, defined as `(¬ φ) → ψ`. -/
def Formula.or (φ ψ : Formula) : Formula :=
  Formula.imp φ.neg ψ

/-- Conjunction `φ ∧ ψ`, defined as `¬ (φ → ¬ ψ)`. -/
def Formula.and (φ ψ : Formula) : Formula :=
  (Formula.imp φ ψ.neg).neg

/-- Existential quantification `∃ v, φ`, defined as `¬ ∀ v, ¬ φ`. -/
def Formula.ex (v : ℕ) (φ : Formula) : Formula :=
  (Formula.all v φ.neg).neg

/-- Strict inequality `s < t` expressed as `∃ w, S(s) + w = t`. -/
def termLt (s t : Term) (w : ℕ) : Formula :=
  Formula.ex w (Formula.eq (Term.add (Term.succ s) (Term.var w)) t)

/-- Bounded universal quantification `∀ v < t, φ`. -/
def Formula.bddAll (v : ℕ) (t : Term) (w : ℕ) (φ : Formula) : Formula :=
  Formula.all v (Formula.imp (termLt (Term.var v) t w) φ)

/-- Bounded existential quantification `∃ v < t, φ`. -/
def Formula.bddEx (v : ℕ) (t : Term) (w : ℕ) (φ : Formula) : Formula :=
  Formula.ex v (Formula.and (termLt (Term.var v) t w) φ)

/-- The numeral term `S^n(0)` representing `n : ℕ`. -/
def numeral : ℕ → Term
  | 0 => Term.zero
  | n + 1 => Term.succ (numeral n)

/-- Whether variable `v` occurs in term `t`. -/
def Term.hasVar (v : ℕ) : Term → Bool
  | Term.var u => u == v
  | Term.zero => false
  | Term.succ t => t.hasVar v
  | Term.add t₁ t₂ => t₁.hasVar v || t₂.hasVar v
  | Term.mul t₁ t₂ => t₁.hasVar v || t₂.hasVar v

/-- Whether variable `v` occurs free in formula `φ`. -/
def Formula.hasFree (v : ℕ) : Formula → Bool
  | Formula.eq t₁ t₂ => t₁.hasVar v || t₂.hasVar v
  | Formula.bot => false
  | Formula.imp φ ψ => φ.hasFree v || ψ.hasFree v
  | Formula.all u φ => !(u == v) && φ.hasFree v

/-- Substitution of term `s` for variable `v` in a term. -/
def Term.subst (v : ℕ) (s : Term) : Term → Term
  | Term.var u => if u = v then s else Term.var u
  | Term.zero => Term.zero
  | Term.succ t => Term.succ (Term.subst v s t)
  | Term.add t₁ t₂ => Term.add (Term.subst v s t₁) (Term.subst v s t₂)
  | Term.mul t₁ t₂ => Term.mul (Term.subst v s t₁) (Term.subst v s t₂)

/-- Substitution of term `s` for free occurrences of variable `v` in a formula. -/
def Formula.subst (v : ℕ) (s : Term) : Formula → Formula
  | Formula.eq t₁ t₂ => Formula.eq (Term.subst v s t₁) (Term.subst v s t₂)
  | Formula.bot => Formula.bot
  | Formula.imp φ ψ => Formula.imp (Formula.subst v s φ) (Formula.subst v s ψ)
  | Formula.all u φ => if u = v then Formula.all u φ else Formula.all u (Formula.subst v s φ)

/-- Whether term `s` is substitutable (free) for variable `v` in formula `φ`. -/
def Term.freeFor (v : ℕ) (s : Term) : Formula → Bool
  | Formula.eq _ _ => true
  | Formula.bot => true
  | Formula.imp φ ψ => Term.freeFor v s φ && Term.freeFor v s ψ
  | Formula.all u φ =>
      if u = v then true
      else if φ.hasFree v then !(s.hasVar u) && Term.freeFor v s φ
      else true

/-- A formula is a sentence if it has no free variables. -/
def IsSentence (φ : Formula) : Prop :=
  ∀ v : ℕ, φ.hasFree v = false

/-- A formula has at most the single free variable `v`. -/
def IsOneVar (v : ℕ) (φ : Formula) : Prop :=
  ∀ u : ℕ, φ.hasFree u = true → u = v

/-- Bounded (`Δ₀`) formulas of first-order arithmetic. -/
inductive IsDelta0 : Formula → Prop
  | eq (t₁ t₂ : Term) : IsDelta0 (Formula.eq t₁ t₂)
  | bot : IsDelta0 Formula.bot
  | imp {φ ψ : Formula} : IsDelta0 φ → IsDelta0 ψ → IsDelta0 (Formula.imp φ ψ)
  | bddAll (v : ℕ) (t : Term) (w : ℕ) {φ : Formula} :
      t.hasVar v = false → w ≠ v → t.hasVar w = false →
      IsDelta0 φ → IsDelta0 (Formula.bddAll v t w φ)
  | bddEx (v : ℕ) (t : Term) (w : ℕ) {φ : Formula} :
      t.hasVar v = false → w ≠ v → t.hasVar w = false →
      IsDelta0 φ → IsDelta0 (Formula.bddEx v t w φ)

mutual
  /-- `Σ_n` formulas in the arithmetical hierarchy. -/
  inductive IsSigma : ℕ → Formula → Prop
    | zero {φ : Formula} : IsDelta0 φ → IsSigma 0 φ
    | ofPi {n : ℕ} {φ : Formula} : IsPi n φ → IsSigma (n + 1) φ
    | and {n : ℕ} {φ ψ : Formula} :
        IsSigma (n + 1) φ → IsSigma (n + 1) ψ → IsSigma (n + 1) (Formula.and φ ψ)
    | or {n : ℕ} {φ ψ : Formula} :
        IsSigma (n + 1) φ → IsSigma (n + 1) ψ → IsSigma (n + 1) (Formula.or φ ψ)
    | bddAll {n : ℕ} (v : ℕ) (t : Term) (w : ℕ) {φ : Formula} :
        t.hasVar v = false → w ≠ v → t.hasVar w = false →
        IsSigma (n + 1) φ → IsSigma (n + 1) (Formula.bddAll v t w φ)
    | bddEx {n : ℕ} (v : ℕ) (t : Term) (w : ℕ) {φ : Formula} :
        t.hasVar v = false → w ≠ v → t.hasVar w = false →
        IsSigma (n + 1) φ → IsSigma (n + 1) (Formula.bddEx v t w φ)
    | ex {n : ℕ} (v : ℕ) {φ : Formula} :
        IsSigma (n + 1) φ → IsSigma (n + 1) (Formula.ex v φ)

  /-- `Π_n` formulas in the arithmetical hierarchy. -/
  inductive IsPi : ℕ → Formula → Prop
    | zero {φ : Formula} : IsDelta0 φ → IsPi 0 φ
    | ofSigma {n : ℕ} {φ : Formula} : IsSigma n φ → IsPi (n + 1) φ
    | and {n : ℕ} {φ ψ : Formula} :
        IsPi (n + 1) φ → IsPi (n + 1) ψ → IsPi (n + 1) (Formula.and φ ψ)
    | or {n : ℕ} {φ ψ : Formula} :
        IsPi (n + 1) φ → IsPi (n + 1) ψ → IsPi (n + 1) (Formula.or φ ψ)
    | bddAll {n : ℕ} (v : ℕ) (t : Term) (w : ℕ) {φ : Formula} :
        t.hasVar v = false → w ≠ v → t.hasVar w = false →
        IsPi (n + 1) φ → IsPi (n + 1) (Formula.bddAll v t w φ)
    | bddEx {n : ℕ} (v : ℕ) (t : Term) (w : ℕ) {φ : Formula} :
        t.hasVar v = false → w ≠ v → t.hasVar w = false →
        IsPi (n + 1) φ → IsPi (n + 1) (Formula.bddEx v t w φ)
    | all {n : ℕ} (v : ℕ) {φ : Formula} :
        IsPi (n + 1) φ → IsPi (n + 1) (Formula.all v φ)
end

/-- Evaluation of an arithmetic term in the standard model `ℕ` under assignment `ρ`. -/
def Term.eval (ρ : ℕ → ℕ) : Term → ℕ
  | Term.var v => ρ v
  | Term.zero => 0
  | Term.succ t => t.eval ρ + 1
  | Term.add t₁ t₂ => t₁.eval ρ + t₂.eval ρ
  | Term.mul t₁ t₂ => t₁.eval ρ * t₂.eval ρ

/-- Satisfaction of an arithmetic formula in the standard model `ℕ` under assignment `ρ`. -/
def StdSat (ρ : ℕ → ℕ) : Formula → Prop
  | Formula.eq t₁ t₂ => t₁.eval ρ = t₂.eval ρ
  | Formula.bot => False
  | Formula.imp φ ψ => StdSat ρ φ → StdSat ρ ψ
  | Formula.all v φ => ∀ n : ℕ, StdSat (Function.update ρ v n) φ

/-- Unquantified logical axiom schemas of classical first-order logic with equality. -/
inductive BaseLogicalAxiom : Formula → Prop
  | propK (φ ψ : Formula) : BaseLogicalAxiom (Formula.imp φ (Formula.imp ψ φ))
  | propS (φ ψ χ : Formula) :
      BaseLogicalAxiom
        (Formula.imp (Formula.imp φ (Formula.imp ψ χ))
          (Formula.imp (Formula.imp φ ψ) (Formula.imp φ χ)))
  | propDN (φ : Formula) : BaseLogicalAxiom (Formula.imp φ.neg.neg φ)
  | allElim (v : ℕ) (t : Term) (φ : Formula) :
      Term.freeFor v t φ = true →
      BaseLogicalAxiom (Formula.imp (Formula.all v φ) (Formula.subst v t φ))
  | allDist (v : ℕ) (φ ψ : Formula) :
      BaseLogicalAxiom
        (Formula.imp (Formula.all v (Formula.imp φ ψ))
          (Formula.imp (Formula.all v φ) (Formula.all v ψ)))
  | allIntro (v : ℕ) (φ : Formula) :
      φ.hasFree v = false → BaseLogicalAxiom (Formula.imp φ (Formula.all v φ))
  | eqRefl (t : Term) : BaseLogicalAxiom (Formula.eq t t)
  | eqSubst (v : ℕ) (s t : Term) (φ : Formula) :
      Term.freeFor v s φ = true → Term.freeFor v t φ = true →
      BaseLogicalAxiom
        (Formula.imp (Formula.eq s t) (Formula.imp (Formula.subst v s φ) (Formula.subst v t φ)))

/-- Logical axioms: all universal generalizations of `BaseLogicalAxiom` (Enderton calculus). -/
inductive LogicalAxiom : Formula → Prop
  | base {φ : Formula} : BaseLogicalAxiom φ → LogicalAxiom φ
  | gen (v : ℕ) {φ : Formula} : LogicalAxiom φ → LogicalAxiom (Formula.all v φ)

/-- First-order provability `T ⊢ φ` from a theory `T : Set Formula`. -/
inductive Proves (T : Set Formula) : Formula → Prop
  | logAx {φ : Formula} : LogicalAxiom φ → Proves T φ
  | hyp {φ : Formula} : φ ∈ T → Proves T φ
  | mp {φ ψ : Formula} : Proves T (Formula.imp φ ψ) → Proves T φ → Proves T ψ

/-- The seven axioms of Robinson's arithmetic `Q`. -/
def RobinsonQ : Set Formula :=
  { Formula.all 0 (Formula.eq (Term.succ (Term.var 0)) Term.zero).neg,
    Formula.all 0 (Formula.all 1
      (Formula.imp (Formula.eq (Term.succ (Term.var 0)) (Term.succ (Term.var 1)))
        (Formula.eq (Term.var 0) (Term.var 1)))),
    Formula.all 0
      (Formula.or (Formula.eq (Term.var 0) Term.zero)
        (Formula.ex 1 (Formula.eq (Term.var 0) (Term.succ (Term.var 1))))),
    Formula.all 0 (Formula.eq (Term.add (Term.var 0) Term.zero) (Term.var 0)),
    Formula.all 0 (Formula.all 1
      (Formula.eq (Term.add (Term.var 0) (Term.succ (Term.var 1)))
        (Term.succ (Term.add (Term.var 0) (Term.var 1))))),
    Formula.all 0 (Formula.eq (Term.mul (Term.var 0) Term.zero) Term.zero),
    Formula.all 0 (Formula.all 1
      (Formula.eq (Term.mul (Term.var 0) (Term.succ (Term.var 1)))
        (Term.add (Term.mul (Term.var 0) (Term.var 1)) (Term.var 0)))) }

/-- Omega-consistency of an arithmetic theory `T`. -/
def OmegaConsistent (T : Set Formula) : Prop :=
  ∀ (v : ℕ) (φ : Formula), IsOneVar v φ →
    Proves T (Formula.ex v φ) →
    ∃ n : ℕ, ¬ Proves T (Formula.subst v (numeral n) φ).neg

/-- A sentence `θ` is independent of a theory `T` if neither `T ⊢ θ` nor `T ⊢ ¬ θ`. -/
def IsIndependent (T : Set Formula) (θ : Formula) : Prop :=
  IsSentence θ ∧ ¬ Proves T θ ∧ ¬ Proves T θ.neg

/-- Canonical effective injective Goedel coding of terms via Cantor pairing. -/
def encodeTerm : Term → ℕ
  | Term.var v => Nat.pair 0 v
  | Term.zero => Nat.pair 1 0
  | Term.succ t => Nat.pair 2 (encodeTerm t)
  | Term.add t₁ t₂ => Nat.pair 3 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))
  | Term.mul t₁ t₂ => Nat.pair 4 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))

/-- Canonical effective injective Goedel coding of formulas via Cantor pairing. -/
def encodeForm : Formula → ℕ
  | Formula.eq t₁ t₂ => Nat.pair 0 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))
  | Formula.bot => Nat.pair 1 0
  | Formula.imp φ ψ => Nat.pair 2 (Nat.pair (encodeForm φ) (encodeForm ψ))
  | Formula.all v φ => Nat.pair 3 (Nat.pair v (encodeForm φ))

/-- The arithmetic theory whose axioms are the formulas with Goedel numbers satisfying `σ(v)`. -/
def definedTheory (v : ℕ) (σ : Formula) : Set Formula :=
  {φ | StdSat (fun _ => 0) (Formula.subst v (numeral (encodeForm φ)) σ)}

/-- Characteristic function of an oracle `A : Set ℕ` as a total partial function `ℕ →. ℕ`. -/
noncomputable def oracleChar (A : Set ℕ) : ℕ →. ℕ :=
  open Classical in fun n => Part.some (if n ∈ A then 1 else 0)

/-- Codes for Kleene partial recursive functions relative to an oracle `A : Set ℕ`. -/
inductive OracleCode : Type
  | zero : OracleCode
  | succ : OracleCode
  | left : OracleCode
  | right : OracleCode
  | oracle : OracleCode
  | pair : OracleCode → OracleCode → OracleCode
  | comp : OracleCode → OracleCode → OracleCode
  | prec : OracleCode → OracleCode → OracleCode
  | rfind : OracleCode → OracleCode

/-- Standard bijective Goedel numbering of oracle partial recursive codes. -/
def encodeOracleCode : OracleCode → ℕ
  | OracleCode.zero => 0
  | OracleCode.succ => 1
  | OracleCode.left => 2
  | OracleCode.right => 3
  | OracleCode.oracle => 4
  | OracleCode.pair cf cg => 4 * Nat.pair (encodeOracleCode cf) (encodeOracleCode cg) + 5
  | OracleCode.comp cf cg => 4 * Nat.pair (encodeOracleCode cf) (encodeOracleCode cg) + 6
  | OracleCode.prec cf cg => 4 * Nat.pair (encodeOracleCode cf) (encodeOracleCode cg) + 7
  | OracleCode.rfind cf => 4 * encodeOracleCode cf + 8

/-- Evaluation `Φ_c^A : ℕ →. ℕ` of an oracle partial recursive code `c` with oracle `A`. -/
noncomputable def evalOracle (A : Set ℕ) : OracleCode → ℕ →. ℕ
  | OracleCode.zero => fun _ => Part.some 0
  | OracleCode.succ => fun n => Part.some (n + 1)
  | OracleCode.left => fun n => Part.some (Nat.unpair n).1
  | OracleCode.right => fun n => Part.some (Nat.unpair n).2
  | OracleCode.oracle => oracleChar A
  | OracleCode.pair cf cg => fun n => Nat.pair <$> evalOracle A cf n <*> evalOracle A cg n
  | OracleCode.comp cf cg => fun n => evalOracle A cg n >>= evalOracle A cf
  | OracleCode.prec cf cg =>
      Nat.unpaired fun a n =>
        n.rec (evalOracle A cf a) fun y IH => do
          let i ← IH
          evalOracle A cg (Nat.pair a (Nat.pair y i))
  | OracleCode.rfind cf =>
      fun a => Nat.rfind fun n => (fun m => m = 0) <$> evalOracle A cf (Nat.pair a n)

/-- Partial recursiveness relative to an oracle `A : Set ℕ`. -/
def PartRecIn (A : Set ℕ) (f : ℕ →. ℕ) : Prop :=
  ∃ c : OracleCode, evalOracle A c = f

/-- Recursive enumerability (`A`-r.e.) of a set `S : Set ℕ` relative to an oracle `A`. -/
def REIn (A S : Set ℕ) : Prop :=
  ∃ f : ℕ →. ℕ, PartRecIn A f ∧ S = {n | (f n).Dom}

/-- Turing reducibility `B ≤_T A` between subsets of `ℕ`. -/
def TuringReducible (B A : Set ℕ) : Prop :=
  PartRecIn A (oracleChar B)

/-- Turing equivalence `B ≡_T A` (equality of Turing degrees). -/
def TuringEquiv (B A : Set ℕ) : Prop :=
  TuringReducible B A ∧ TuringReducible A B

/-- The Turing jump `A' = {e | Φ_e^A(e) ↓}` of an oracle `A : Set ℕ`. -/
def turingJump (A : Set ℕ) : Set ℕ :=
  {e | ∃ c : OracleCode, encodeOracleCode c = e ∧ (evalOracle A c e).Dom}

/-- The `k`-th iterated Turing jump `0^(k)`, with `0^(0) = ∅`. -/
def iterJump : ℕ → Set ℕ
  | 0 => ∅
  | k + 1 => turingJump (iterJump k)

/-- The graph `{(m, n) | f(m) ↓ = n}` of a partial function `f : ℕ →. ℕ`, encoded via pairing. -/
def graphSet (f : ℕ →. ℕ) : Set ℕ :=
  {p | (Nat.unpair p).2 ∈ f (Nat.unpair p).1}

/-- A partial function `f` finds independent sentences for all `Σ_4`-definable `ω`-consistent
extensions of Robinson's arithmetic `Q`. -/
def FindsIndependentForSigma4 (f : ℕ →. ℕ) : Prop :=
  ∀ (v : ℕ) (σ : Formula),
    IsOneVar v σ →
    IsSigma 4 σ →
    RobinsonQ ⊆ definedTheory v σ →
    OmegaConsistent (definedTheory v σ) →
    ∃ θ : Formula,
      encodeForm θ ∈ f (encodeForm σ) ∧
      IsIndependent (definedTheory v σ) θ

/-- Must the graph of every partial function `f` that finds independent sentences for all
`Σ_4`-definable `ω`-consistent extensions of `Q` and is `0^(4)`-r.e. have Turing degree `0^(5)`? -/
theorem main :
    ∀ f : ℕ →. ℕ,
      FindsIndependentForSigma4 f →
      REIn (iterJump 4) (graphSet f) →
      TuringEquiv (graphSet f) (iterJump 5) := by
  sorry

end OMA.S_mo_239464
