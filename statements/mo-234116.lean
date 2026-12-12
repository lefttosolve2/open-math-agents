import Mathlib.Computability.Partrec
import Mathlib.Data.Nat.Log
import Mathlib.ModelTheory.Semantics
import Mathlib.Order.Lattice.Nat

/-!
# A question about the Chaitin constant of a theory

MathOverflow question 234116 (asked by Payam Seraji):
https://mathoverflow.net/questions/234116

For a consistent recursively enumerable theory `T ⊇ Q` in the first-order language of arithmetic
`{0, S, +, ·}` enumerated by a self-delimiting machine description `p` of length `|p|`, Chaitin's
incompleteness theorem yields a constant `d_T`, defined as the least positive integer `m` satisfying
`|p| + ⌈log₂ m⌉ + e < m` (where `e` is the search-algorithm overhead constant for the plain
Kolmogorov complexity `K = K_U` of an additively optimal universal decompressor `U`), such that for
every `m ≥ d_T` and every `x`, `T` does not prove the sentence `K(x) ≥ m`. The Chaitin
(characteristic) constant `c_T` of `T` is the least `m` such that `T` proves no sentence of the
form `K(x) ≥ m`. Clearly `c_T ≤ d_T`; the question asks whether `c_T` and `d_T` can be equal (with
potential dependence on the choice of Kolmogorov complexity machine and coding) or whether `c_T` is
always strictly smaller than `d_T`.
-/

namespace OMA.S_mo_234116

open FirstOrder FirstOrder.Language

/-- Function symbols of the first-order language of arithmetic `{0, S, +, ·}` indexed by arity. -/
inductive ArithFunc : ℕ → Type
  | zero : ArithFunc 0
  | succ : ArithFunc 1
  | add : ArithFunc 2
  | mul : ArithFunc 2

/-- The first-order language of arithmetic `{0, S, +, ·}` (with equality and no extra relations). -/
def arithLang : Language where
  Functions := ArithFunc
  Relations _ := Empty

/-- Interpretation of `arithLang` on the standard model `ℕ`. -/
instance standardArithStructure : arithLang.Structure ℕ where
  funMap f args :=
    match f with
    | .zero => 0
    | .succ => args 0 + 1
    | .add => args 0 + args 1
    | .mul => args 0 * args 1
  RelMap r _ := Empty.elim r

/-- Term constructors in `arithLang`. -/
def zeroTerm {α : Type} : arithLang.Term α :=
  Term.func ArithFunc.zero Fin.elim0

def succTerm {α : Type} (t : arithLang.Term α) : arithLang.Term α :=
  Term.func ArithFunc.succ (fun _ => t)

def addTerm {α : Type} (t₁ t₂ : arithLang.Term α) : arithLang.Term α :=
  Term.func ArithFunc.add (Fin.cases t₁ (fun _ => t₂))

def mulTerm {α : Type} (t₁ t₂ : arithLang.Term α) : arithLang.Term α :=
  Term.func ArithFunc.mul (Fin.cases t₁ (fun _ => t₂))

/-- Standard numeral `S^k(0)` in `arithLang`. -/
def numeral {α : Type} : ℕ → arithLang.Term α
  | 0 => zeroTerm
  | k + 1 => succTerm (numeral k)

/-- Bound-variable helper `&i` in `arithLang.Term (Empty ⊕ Fin n)`. -/
def bvar {n : ℕ} (i : Fin n) : arithLang.Term (Empty ⊕ Fin n) :=
  Term.var (Sum.inr i)

/-- Existential quantifier `∃ x, φ` defined as `∼(∀ x, ∼φ)`. -/
def bdEx {n : ℕ} (φ : arithLang.BoundedFormula Empty (n + 1)) :
    arithLang.BoundedFormula Empty n :=
  ((φ.imp BoundedFormula.falsum).all).imp BoundedFormula.falsum

/-- The seven axioms of Robinson arithmetic `Q` in `arithLang`. -/
def qAx1 : arithLang.Sentence :=
  (((succTerm (bvar (0 : Fin 1))).bdEqual zeroTerm).imp BoundedFormula.falsum).all

def qAx2 : arithLang.Sentence :=
  (((succTerm (bvar (0 : Fin 2))).bdEqual (succTerm (bvar (1 : Fin 2)))).imp
    ((bvar (0 : Fin 2)).bdEqual (bvar (1 : Fin 2)))).all.all

def qAx3 : arithLang.Sentence :=
  ((((bvar (0 : Fin 1)).bdEqual zeroTerm).imp BoundedFormula.falsum).imp
    (bdEx ((bvar (0 : Fin 2)).bdEqual (succTerm (bvar (1 : Fin 2)))))).all

def qAx4 : arithLang.Sentence :=
  ((addTerm (bvar (0 : Fin 1)) zeroTerm).bdEqual (bvar (0 : Fin 1))).all

def qAx5 : arithLang.Sentence :=
  ((addTerm (bvar (0 : Fin 2)) (succTerm (bvar (1 : Fin 2)))).bdEqual
    (succTerm (addTerm (bvar (0 : Fin 2)) (bvar (1 : Fin 2))))).all.all

def qAx6 : arithLang.Sentence :=
  ((mulTerm (bvar (0 : Fin 1)) zeroTerm).bdEqual zeroTerm).all

def qAx7 : arithLang.Sentence :=
  ((mulTerm (bvar (0 : Fin 2)) (succTerm (bvar (1 : Fin 2)))).bdEqual
    (addTerm (mulTerm (bvar (0 : Fin 2)) (bvar (1 : Fin 2))) (bvar (0 : Fin 2)))).all.all

/-- Robinson arithmetic `Q = {Q1, ..., Q7}`. -/
def robinsonQ : arithLang.Theory :=
  {qAx1, qAx2, qAx3, qAx4, qAx5, qAx6, qAx7}

/-- Shift bound-variable indices at or above cutoff `k` up by `1`. -/
def liftFinAt {n : ℕ} (k : ℕ) (i : Fin n) : Fin (n + 1) :=
  if i.val < k then i.castSucc else i.succ

/-- Weaken a term in `n` bound variables to `n + 1` bound variables via `Fin.castSucc`. -/
def weakenTerm {n : ℕ} (u : arithLang.Term (Empty ⊕ Fin n)) :
    arithLang.Term (Empty ⊕ Fin (n + 1)) :=
  u.relabel (Sum.map id Fin.castSucc)

/-- Shift bound variables at or above cutoff `k` in a bounded formula, leaving `k` unused. -/
def liftFormulaAt : ∀ {n : ℕ}, ℕ → arithLang.BoundedFormula Empty n →
    arithLang.BoundedFormula Empty (n + 1)
  | _, _, .falsum => .falsum
  | _, k, .equal t₁ t₂ =>
    .equal (t₁.relabel (Sum.map id (liftFinAt k))) (t₂.relabel (Sum.map id (liftFinAt k)))
  | _, _, .rel r _ => Empty.elim r
  | _, k, .imp φ ψ => .imp (liftFormulaAt k φ) (liftFormulaAt k ψ)
  | _, k, .all φ => .all (liftFormulaAt k φ)

/-- Weaken a formula in `n` bound variables to `n + 1` bound variables with `Fin.last n` unused. -/
def weakenFormula {n : ℕ} (φ : arithLang.BoundedFormula Empty n) :
    arithLang.BoundedFormula Empty (n + 1) :=
  liftFormulaAt n φ

/-- Embed a closed sentence into an `n`-variable context (with all `n` variables unused). -/
def embedSentence : (n : ℕ) → arithLang.Sentence → arithLang.BoundedFormula Empty n
  | 0, σ => σ
  | n + 1, σ => weakenFormula (embedSentence n σ)

/-- Substitute term `u` for bound variable `k` in a term with `n + 1` bound variables. -/
def substTermAt {n : ℕ} (k : Fin (n + 1)) (u : arithLang.Term (Empty ⊕ Fin n))
    (t : arithLang.Term (Empty ⊕ Fin (n + 1))) : arithLang.Term (Empty ⊕ Fin n) :=
  t.subst fun v =>
    match v with
    | Sum.inl e => Empty.elim e
    | Sum.inr i =>
      if hlt : i.val < k.val then
        Term.var (Sum.inr ⟨i.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ k.isLt)⟩)
      else if hgt : k.val < i.val then
        Term.var (Sum.inr ⟨i.val - 1,
          Nat.sub_lt_right_of_lt_add (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt) i.isLt⟩)
      else
        u

/-- Capture-avoiding substitution of `u` for bound variable `k` in a bounded formula. -/
def substFormulaAt : ∀ {n : ℕ}, Fin (n + 1) → arithLang.Term (Empty ⊕ Fin n) →
    arithLang.BoundedFormula Empty (n + 1) → arithLang.BoundedFormula Empty n
  | _, _, _, .falsum => .falsum
  | _, k, u, .equal t₁ t₂ => .equal (substTermAt k u t₁) (substTermAt k u t₂)
  | _, _, _, .rel r _ => Empty.elim r
  | _, k, u, .imp φ ψ => .imp (substFormulaAt k u φ) (substFormulaAt k u ψ)
  | _, k, u, .all φ => .all (substFormulaAt k.castSucc (weakenTerm u) φ)

/-- Substitute term `u` for the outermost bound variable `Fin.last n`. -/
def substLast {n : ℕ} (φ : arithLang.BoundedFormula Empty (n + 1))
    (u : arithLang.Term (Empty ⊕ Fin n)) : arithLang.BoundedFormula Empty n :=
  substFormulaAt (Fin.last n) u φ

/-- Standard sound and complete Hilbert deductive system for classical first-order logic with
equality over `arithLang` (axioms A1--A3 for classical propositional logic, A4--A6 for universal
quantification, A7--A8 for equality and Leibniz substitution, plus Modus Ponens and Universal
Generalization). -/
inductive Provable (T : arithLang.Theory) :
    ∀ {n : ℕ}, arithLang.BoundedFormula Empty n → Prop
  | hyp {n : ℕ} {σ : arithLang.Sentence} :
      σ ∈ T → Provable T (embedSentence n σ)
  | ax1 {n : ℕ} (φ ψ : arithLang.BoundedFormula Empty n) :
      Provable T (φ.imp (ψ.imp φ))
  | ax2 {n : ℕ} (φ ψ χ : arithLang.BoundedFormula Empty n) :
      Provable T ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | ax3 {n : ℕ} (φ : arithLang.BoundedFormula Empty n) :
      Provable T (((φ.imp .falsum).imp .falsum).imp φ)
  | ax4 {n : ℕ} (φ : arithLang.BoundedFormula Empty (n + 1))
      (u : arithLang.Term (Empty ⊕ Fin n)) :
      Provable T (φ.all.imp (substLast φ u))
  | ax5 {n : ℕ} (φ ψ : arithLang.BoundedFormula Empty (n + 1)) :
      Provable T ((φ.imp ψ).all.imp (φ.all.imp ψ.all))
  | ax6 {n : ℕ} (φ : arithLang.BoundedFormula Empty n) :
      Provable T (φ.imp (weakenFormula φ).all)
  | eqRefl {n : ℕ} (t : arithLang.Term (Empty ⊕ Fin n)) :
      Provable T (t.bdEqual t)
  | eqSubst {n : ℕ} (φ : arithLang.BoundedFormula Empty (n + 1))
      (t₁ t₂ : arithLang.Term (Empty ⊕ Fin n)) :
      Provable T ((t₁.bdEqual t₂).imp ((substLast φ t₁).imp (substLast φ t₂)))
  | mp {n : ℕ} {φ ψ : arithLang.BoundedFormula Empty n} :
      Provable T (φ.imp ψ) → Provable T φ → Provable T ψ
  | gen {n : ℕ} {φ : arithLang.BoundedFormula Empty (n + 1)} :
      Provable T φ → Provable T φ.all

/-- First-order derivability of an arithmetic sentence `σ` from a theory `T`. -/
def Derives (T : arithLang.Theory) (σ : arithLang.Sentence) : Prop :=
  Provable T σ

/-- Syntactic consistency of an arithmetic theory `T`. -/
def IsConsistent (T : arithLang.Theory) : Prop :=
  ¬ Derives T BoundedFormula.falsum

/-- Canonical injective Gödel numbering of `arithLang` terms. -/
def encodeTerm {n : ℕ} : arithLang.Term (Empty ⊕ Fin n) → ℕ
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr i) => 5 * i.val
  | .func .zero _ => 1
  | .func .succ ts => 5 * encodeTerm (ts 0) + 2
  | .func .add ts => 5 * Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)) + 3
  | .func .mul ts => 5 * Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)) + 4

/-- Canonical injective Gödel numbering of `arithLang` bounded formulas and sentences. -/
def encodeBoundedFormula : ∀ {n : ℕ}, arithLang.BoundedFormula Empty n → ℕ
  | _, .falsum => 0
  | _, .equal t₁ t₂ => 4 * Nat.pair (encodeTerm t₁) (encodeTerm t₂) + 1
  | _, .rel r _ => Empty.elim r
  | _, .imp φ ψ => 4 * Nat.pair (encodeBoundedFormula φ) (encodeBoundedFormula ψ) + 2
  | _, .all φ => 4 * encodeBoundedFormula φ + 3

/-- Canonical Gödel code of an arithmetic sentence. -/
def encodeSentence (σ : arithLang.Sentence) : ℕ :=
  encodeBoundedFormula σ

/-- Canonical Gödel code of an optional arithmetic sentence (`0` for `none`, `code + 1` for
`some`). -/
def encodeOptSentence : Option arithLang.Sentence → ℕ
  | none => 0
  | some σ => encodeSentence σ + 1

/-- A set of arithmetic sentences is recursively enumerable if it is the range of a partial
recursive function under the canonical Gödel numbering `encodeSentence`. -/
def IsRESentenceSet (S : Set arithLang.Sentence) : Prop :=
  ∃ f : ℕ →. ℕ, Nat.Partrec f ∧
    ∀ σ : arithLang.Sentence, σ ∈ S ↔ ∃ n : ℕ, encodeSentence σ ∈ f n

/-- An additively optimal (universal) partial recursive binary decompressor `U : List Bool →. ℕ`
in the sense of the Kolmogorov--Solomonoff--Chaitin invariance theorem. -/
def IsOptimalDecompressor (U : List Bool →. ℕ) : Prop :=
  Partrec U ∧
    ∀ V : List Bool →. ℕ, Partrec V →
      ∃ c : ℕ, ∀ p : List Bool, ∀ x : ℕ, x ∈ V p →
        ∃ q : List Bool, q.length ≤ p.length + c ∧ x ∈ U q

/-- Plain Kolmogorov complexity `K_U(x) = min { |p| : U(p) = x }` with respect to `U`. -/
noncomputable def kolmogorovComplexity (U : List Bool →. ℕ) (x : ℕ) : ℕ :=
  sInf { k : ℕ | ∃ p : List Bool, p.length = k ∧ x ∈ U p }

/-- Substitute standard numerals `S^x(0)` and `S^m(0)` into a two-variable arithmetic formula
`φ(v₀, v₁)` to obtain the sentence representing `K(x) ≥ m`. -/
def subst2 (φ : arithLang.Formula (Fin 2)) (x m : ℕ) : arithLang.Sentence :=
  φ.subst (Fin.cases (numeral x) (fun _ => numeral m))

/-- A two-variable arithmetic formula `φ(v₀, v₁)` faithfully represents the lower-bound relation
`K_U(x) ≥ m` over `Q` if `subst2 φ x m` is true in the standard model `ℕ` iff
`m ≤ kolmogorovComplexity U x`, and `Q` refutes `subst2 φ x m` whenever
`kolmogorovComplexity U x < m` (Σ₁-completeness of halting witnesses in `Q`). -/
def RepresentsComplexity (U : List Bool →. ℕ) (φ : arithLang.Formula (Fin 2)) : Prop :=
  (∀ x m : ℕ, Sentence.Realize ℕ (subst2 φ x m) ↔ m ≤ kolmogorovComplexity U x) ∧
    (∀ x m : ℕ, kolmogorovComplexity U x < m →
      Derives robinsonQ ((subst2 φ x m).imp BoundedFormula.falsum))

/-- A universal self-delimiting machine system `(dom, M)` for enumerating recursively enumerable
sets of arithmetic sentences: `dom` is a decidable prefix-free set of nonempty binary machine
descriptions, `M` is computed on `dom × ℕ` by a partial recursive step interpreter, and every r.e.
set of arithmetic sentences is enumerated by some machine `p ∈ dom`. -/
def IsTheoryMachineSystem (dom : Set (List Bool))
    (M : List Bool → ℕ → Option arithLang.Sentence) : Prop :=
  (∀ p ∈ dom, 1 ≤ p.length) ∧
    (∀ p ∈ dom, ∀ q ∈ dom, p <+: q → p = q) ∧
    (∃ dec : List Bool → Bool, Computable dec ∧ ∀ p : List Bool, p ∈ dom ↔ dec p = true) ∧
    (∃ step : List Bool × ℕ →. ℕ, Partrec step ∧
      ∀ p ∈ dom, ∀ t : ℕ, encodeOptSentence (M p t) ∈ step (p, t)) ∧
    (∀ S : Set arithLang.Sentence, IsRESentenceSet S →
      ∃ p ∈ dom, { σ : arithLang.Sentence | ∃ t : ℕ, M p t = some σ } = S)

/-- Machine description `p ∈ dom` enumerates precisely the theorems of `T`. -/
def EnumeratesTheorems (dom : Set (List Bool))
    (M : List Bool → ℕ → Option arithLang.Sentence)
    (p : List Bool) (T : arithLang.Theory) : Prop :=
  p ∈ dom ∧ ∀ σ : arithLang.Sentence, (∃ t : ℕ, M p t = some σ) ↔ Derives T σ

/-- A constant `e : ℕ` is a valid overhead for Chaitin's theorem-search algorithm relative to
`(U, φ, dom, M)` if there is a computable program compiler `searchProg` mapping each machine `p`
and positive bound `m` to a binary program for `U` of length at most `|p| + ⌈log₂ m⌉ + e` that
searches the enumeration `M p` for the first theorem of the form `K(x) ≥ m` and outputs `x` (and
diverges if none exists). -/
def IsChaitinSearchOverhead (U : List Bool →. ℕ) (φ : arithLang.Formula (Fin 2))
    (dom : Set (List Bool)) (M : List Bool → ℕ → Option arithLang.Sentence) (e : ℕ) : Prop :=
  ∃ searchProg : List Bool → ℕ → List Bool,
    Computable₂ searchProg ∧
      ∀ p ∈ dom, ∀ m : ℕ, 1 ≤ m →
        (searchProg p m).length ≤ p.length + Nat.clog 2 m + e ∧
        (∀ t x : ℕ, M p t = some (subst2 φ x m) →
          (∀ t' < t, ∀ y : ℕ, M p t' ≠ some (subst2 φ y m)) →
          x ∈ U (searchProg p m)) ∧
        ((∀ t y : ℕ, M p t ≠ some (subst2 φ y m)) → U (searchProg p m) = Part.none)

/-- Sharp (least) overhead constant `e` for Chaitin's theorem-search algorithm. -/
def IsLeastChaitinOverhead (U : List Bool →. ℕ) (φ : arithLang.Formula (Fin 2))
    (dom : Set (List Bool)) (M : List Bool → ℕ → Option arithLang.Sentence) (e : ℕ) : Prop :=
  IsChaitinSearchOverhead U φ dom M e ∧
    ∀ e' : ℕ, IsChaitinSearchOverhead U φ dom M e' → e ≤ e'

/-- Chaitin's incompleteness upper bound `d_T`: the least positive integer `m` solving
`|M_{i₀}| + ⌈log₂ m⌉ + e < m`. -/
noncomputable def chaitinBound (machineLen e : ℕ) : ℕ :=
  sInf { m : ℕ | 1 ≤ m ∧ machineLen + Nat.clog 2 m + e < m }

/-- The Chaitin (characteristic) constant `c_T` of a theory `T`: the least `m : ℕ` such that for
every `x : ℕ`, `T` does not prove `K(x) ≥ m`. -/
noncomputable def chaitinConstant (φ : arithLang.Formula (Fin 2)) (T : arithLang.Theory) : ℕ :=
  sInf { m : ℕ | ∀ x : ℕ, ¬ Derives T (subst2 φ x m) }

/-- There exist an additively optimal universal decompressor `U` with faithful complexity formula
`φ` over Robinson arithmetic `Q`, a universal self-delimiting theory-enumerating machine system
`(dom, M)` with least Chaitin search overhead `e`, and a consistent recursively enumerable theory
`T ⊇ Q` with a shortest theorem-enumerating machine `p ∈ dom` such that `c_T = d_T`. -/
theorem main :
    ∃ (U : List Bool →. ℕ) (φ : arithLang.Formula (Fin 2))
      (dom : Set (List Bool)) (M : List Bool → ℕ → Option arithLang.Sentence)
      (e : ℕ) (T : arithLang.Theory) (p : List Bool),
      IsOptimalDecompressor U ∧
      RepresentsComplexity U φ ∧
      IsTheoryMachineSystem dom M ∧
      IsLeastChaitinOverhead U φ dom M e ∧
      robinsonQ ⊆ T ∧
      IsConsistent T ∧
      IsRESentenceSet T ∧
      EnumeratesTheorems dom M p T ∧
      (∀ q : List Bool, EnumeratesTheorems dom M q T → p.length ≤ q.length) ∧
      chaitinConstant φ T = chaitinBound p.length e := by
  sorry

end OMA.S_mo_234116
