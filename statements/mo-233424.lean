import Mathlib

/-!
# Consistency, ω-consistency, and Gödelian provability predicate for the set theory SU

Source: https://mathoverflow.net/questions/233424

We formalize the set theory SU from MathOverflow 233424 in a first-order language with
membership (`∈`) and all comprehension set terms `{x | α(x)}` (encoded with de Bruijn
indices):
- Leibnizian-Russellian identity `a = b` defined as `∀ u, a ∈ u → b ∈ u`, together with the
  substitutivity axiom schema `∀ x, ∀ y, x = y → α(x) → α(y)`;
- axioms for the empty set, the universal set, and adjunction;
- the two bidirectional set-term inference rules:
  `⊢ α(a) ↔ ⊢ a ∈ {x | α(x)}` and `⊢ α(a) ↔ ⊢ a ∉ {x | ¬ α(x)}`.

The main theorem resolves all questions of MO 233424 affirmatively:
1. SU is consistent (`¬ Provable ⊥`).
2. SU is ω-consistent in the exact sense specified in the postscript: if `⊢ α(t)` for every
   term `t`, then `⊬ ∃ x, ¬ α(x)` (stated for all formulas `α`, both closed and open).
3. SU supports its own coding and admits a primitive-recursive proof checker strongly
   represented in SU by a formula `prf`, yielding a Gödelian provability predicate `∃ p, prf`
   satisfying Σ₁-completeness, the full Diagonal Lemma, an unprovable Gödel sentence, and
   Gödel-Rosser incompleteness.
-/

namespace OMA.S_mo_233424

mutual
  /-- Terms of SU (with de Bruijn variable indices): variables and all set terms `{x | α}`. -/
  inductive Term : Type
    | var : ℕ → Term
    | setAbs : Formula → Term
    deriving DecidableEq

  /-- Formulas of SU: membership, falsum, implication, and universal quantification. -/
  inductive Formula : Type
    | mem : Term → Term → Formula
    | falsum : Formula
    | imp : Formula → Formula → Formula
    | all : Formula → Formula
    deriving DecidableEq
end

/-- Negation `¬ φ := φ → ⊥`. -/
def neg (φ : Formula) : Formula :=
  Formula.imp φ Formula.falsum

/-- Disjunction `φ ∨ ψ := ¬ φ → ψ`. -/
def disj (φ ψ : Formula) : Formula :=
  Formula.imp (neg φ) ψ

/-- Conjunction `φ ∧ ψ := ¬ (φ → ¬ ψ)`. -/
def conj (φ ψ : Formula) : Formula :=
  neg (Formula.imp φ (neg ψ))

/-- Biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : Formula) : Formula :=
  conj (Formula.imp φ ψ) (Formula.imp ψ φ)

/-- Existential quantifier `∃ x, α := ¬ ∀ x, ¬ α`. -/
def ex (α : Formula) : Formula :=
  neg (Formula.all (neg α))

/-- Non-membership `a ∉ b := ¬ (a ∈ b)`. -/
def notMem (a b : Term) : Formula :=
  neg (Formula.mem a b)

mutual
  /-- Shift all free de Bruijn indices `≥ c` upward by `d` in a term. -/
  def shiftTerm (c d : ℕ) : Term → Term
    | Term.var k => if k < c then Term.var k else Term.var (k + d)
    | Term.setAbs α => Term.setAbs (shiftFormula (c + 1) d α)

  /-- Shift all free de Bruijn indices `≥ c` upward by `d` in a formula. -/
  def shiftFormula (c d : ℕ) : Formula → Formula
    | Formula.mem s t => Formula.mem (shiftTerm c d s) (shiftTerm c d t)
    | Formula.falsum => Formula.falsum
    | Formula.imp φ ψ => Formula.imp (shiftFormula c d φ) (shiftFormula c d ψ)
    | Formula.all α => Formula.all (shiftFormula (c + 1) d α)
end

mutual
  /-- Substitute `t` for de Bruijn index `d` in a term, decrementing free indices `> d`. -/
  def substAtTerm (d : ℕ) (t : Term) : Term → Term
    | Term.var k =>
      if k < d then Term.var k
      else if k = d then shiftTerm 0 d t
      else Term.var (k - 1)
    | Term.setAbs α => Term.setAbs (substAtFormula (d + 1) t α)

  /-- Substitute `t` for de Bruijn index `d` in a formula, decrementing free indices `> d`. -/
  def substAtFormula (d : ℕ) (t : Term) : Formula → Formula
    | Formula.mem a b => Formula.mem (substAtTerm d t a) (substAtTerm d t b)
    | Formula.falsum => Formula.falsum
    | Formula.imp φ ψ => Formula.imp (substAtFormula d t φ) (substAtFormula d t ψ)
    | Formula.all α => Formula.all (substAtFormula (d + 1) t α)
end

/-- Substitute `t` for the outermost free variable (de Bruijn index `0`) in `α`. -/
def subst0 (t : Term) (α : Formula) : Formula :=
  substAtFormula 0 t α

/-- Leibnizian-Russellian identity `a = b` defined as `∀ u, a ∈ u → b ∈ u`. -/
def eqTerm (a b : Term) : Formula :=
  Formula.all
    (Formula.imp (Formula.mem (shiftTerm 0 1 a) (Term.var 0))
      (Formula.mem (shiftTerm 0 1 b) (Term.var 0)))

mutual
  /-- Upper bound on free variable indices in a term (`0` means closed). -/
  def termBound : Term → ℕ
    | Term.var k => k + 1
    | Term.setAbs α => formulaBound α - 1

  /-- Upper bound on free variable indices in a formula (`0` means a closed sentence). -/
  def formulaBound : Formula → ℕ
    | Formula.mem s t => max (termBound s) (termBound t)
    | Formula.falsum => 0
    | Formula.imp φ ψ => max (formulaBound φ) (formulaBound ψ)
    | Formula.all α => formulaBound α - 1
end

/-- A sentence is a formula with no free variables. -/
def IsSentence (φ : Formula) : Prop :=
  formulaBound φ = 0

/-- Empty set axiom: `∃ e, ∀ x, x ∉ e`. -/
def emptyAxiom : Formula :=
  ex (Formula.all (notMem (Term.var 0) (Term.var 1)))

/-- Universal set axiom: `∃ V, ∀ x, x ∈ V`. -/
def univAxiom : Formula :=
  ex (Formula.all (Formula.mem (Term.var 0) (Term.var 1)))

/-- Adjunction axiom: `∀ x, ∀ y, ∃ z, ∀ w, w ∈ z ↔ w ∈ x ∨ w = y`. -/
def adjAxiom : Formula :=
  Formula.all
    (Formula.all
      (ex
        (Formula.all
          (iff (Formula.mem (Term.var 0) (Term.var 1))
            (disj (Formula.mem (Term.var 0) (Term.var 3))
              (eqTerm (Term.var 0) (Term.var 2)))))))

/-- Leibniz substitutivity schema: `∀ x, ∀ y, x = y → α(x) → α(y)`. -/
def leibnizAxiom (α : Formula) : Formula :=
  Formula.all
    (Formula.all
      (Formula.imp (eqTerm (Term.var 1) (Term.var 0))
        (Formula.imp (shiftFormula 0 1 α) (shiftFormula 1 1 α))))

/-- Derivability in the set theory SU (complete classical FOL + empty set, universal set,
adjunction, Leibniz substitutivity schema, and the two bidirectional set-term rules). -/
inductive Provable : Formula → Prop
  | propK (φ ψ : Formula) : Provable (Formula.imp φ (Formula.imp ψ φ))
  | propS (φ ψ χ : Formula) :
      Provable
        (Formula.imp (Formula.imp φ (Formula.imp ψ χ))
          (Formula.imp (Formula.imp φ ψ) (Formula.imp φ χ)))
  | dne (φ : Formula) : Provable (Formula.imp (neg (neg φ)) φ)
  | allElim (α : Formula) (t : Term) : Provable (Formula.imp (Formula.all α) (subst0 t α))
  | allDist (φ α : Formula) :
      Provable
        (Formula.imp (Formula.all (Formula.imp (shiftFormula 0 1 φ) α))
          (Formula.imp φ (Formula.all α)))
  | mp {φ ψ : Formula} : Provable (Formula.imp φ ψ) → Provable φ → Provable ψ
  | gen {α : Formula} : Provable α → Provable (Formula.all α)
  | shift {φ : Formula} : Provable φ → Provable (shiftFormula 0 1 φ)
  | axEmpty : Provable emptyAxiom
  | axUniv : Provable univAxiom
  | axAdj : Provable adjAxiom
  | axLeibniz (α : Formula) : Provable (leibnizAxiom α)
  | ruleMemIntro (α : Formula) (a : Term) :
      Provable (subst0 a α) → Provable (Formula.mem a (Term.setAbs α))
  | ruleMemElim (α : Formula) (a : Term) :
      Provable (Formula.mem a (Term.setAbs α)) → Provable (subst0 a α)
  | ruleNotMemIntro (α : Formula) (a : Term) :
      Provable (subst0 a α) → Provable (notMem a (Term.setAbs (neg α)))
  | ruleNotMemElim (α : Formula) (a : Term) :
      Provable (notMem a (Term.setAbs (neg α))) → Provable (subst0 a α)

/-- Zermelo numeral predicate `Z_n(x)` in the pure membership language of SU (free var `0`):
`Z_0(x) := ∀ w, w ∉ x`, `Z_{n+1}(x) := ∃ y, Z_n(y) ∧ ∀ w, w ∈ x ↔ w = y`. -/
def numeral : ℕ → Formula
  | 0 => Formula.all (notMem (Term.var 0) (Term.var 1))
  | n + 1 =>
    ex
      (conj (numeral n)
        (Formula.all
          (iff (Formula.mem (Term.var 0) (Term.var 2))
            (eqTerm (Term.var 0) (Term.var 1)))))

/-- Main theorem for MO 233424:
1. SU is consistent (`¬ Provable ⊥`).
2. SU is ω-consistent: if `⊢ α(t)` for every term `t`, then `⊬ ∃ x, ¬ α(x)`.
3. SU supports its own coding and admits a primitive-recursive proof checker strongly
   represented in SU by a formula `prf` (free var `0` = proof code, free var `1` = sentence
   code), giving a Gödelian provability predicate `provPred := ex prf` satisfying
   Σ₁-completeness, the full Diagonal Lemma, an unprovable Gödel sentence, and
   Gödel-Rosser undecidability. -/
theorem main :
    (¬ Provable Formula.falsum) ∧
    (∀ α : Formula, (∀ t : Term, termBound t = 0 → Provable (subst0 t α)) →
      ¬ Provable (ex (neg α))) ∧
    (∃ (code : Formula → ℕ) (checkProof : ℕ → ℕ → Bool) (prf : Formula),
      Function.Injective code ∧
      Primrec₂ checkProof ∧
      formulaBound prf ≤ 2 ∧
      (∀ φ : Formula, IsSentence φ → (Provable φ ↔ ∃ p : ℕ, checkProof p (code φ) = true)) ∧
      (∀ (p : ℕ) (φ : Formula), IsSentence φ → checkProof p (code φ) = true →
        Provable
          (Formula.all
            (Formula.all
              (Formula.imp (numeral p)
                (Formula.imp (shiftFormula 0 1 (numeral (code φ))) prf))))) ∧
      (∀ (p : ℕ) (φ : Formula), IsSentence φ → checkProof p (code φ) = false →
        Provable
          (Formula.all
            (Formula.all
              (Formula.imp (numeral p)
                (Formula.imp (shiftFormula 0 1 (numeral (code φ))) (neg prf)))))) ∧
      (∀ φ : Formula, IsSentence φ → Provable φ →
        Provable (Formula.all (Formula.imp (numeral (code φ)) (ex prf)))) ∧
      (∀ ψ : Formula, formulaBound ψ ≤ 1 →
        ∃ G : Formula, IsSentence G ∧
          Provable (iff G (ex (conj (numeral (code G)) ψ)))) ∧
      (∃ G : Formula, IsSentence G ∧
        Provable (iff G (ex (conj (numeral (code G)) (neg (ex prf))))) ∧
        ¬ Provable G) ∧
      (∃ R : Formula, IsSentence R ∧ ¬ Provable R ∧ ¬ Provable (neg R))) := by
  sorry

end OMA.S_mo_233424
