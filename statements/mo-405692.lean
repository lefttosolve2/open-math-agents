import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Polynomial.Degree.Definitions
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Generic behavior of polynomialish models of Robinson arithmetic

Source: https://mathoverflow.net/questions/405692 (Noah Schweber, 2021)

For a sequence `ℛ = (R_i)_{i ∈ ℕ}` of countable commutative linearly ordered rings with `R_0 = ℤ`
and each `R_i` an ordered subring of `R_{i + 1}`, let `Rob_ℛ` be the ordered sub-semiring of
`(⋃ i, R_i)[X]` consisting of polynomials whose degree-`i` coefficient lies in `R_i` and whose
leading coefficient is nonnegative, ordered by nonnegativity of leading coefficients of
differences. Consider the forcing poset of finite sequences `(R_0, …, R_m)` of countable
commutative linearly ordered rings starting at `R_0 = ℤ`, ordered by extension, where a property
of `Rob_{ℛ_G}` is generically true (forced by the empty condition) if it holds for all
sufficiently generic sequences `ℛ_G` (i.e., whenever `ℛ_G` meets every member of some countable
family of dense sets of conditions).

Given an `∀* ∃*`-sentence `φ ≡ ∀ x₁ … xₙ ∃ y₁ … yₖ θ(x̄, ȳ)` (with `θ` quantifier-free) in the
language `{0, S, +, ·}` of Robinson arithmetic, its perturbed version is
`φ° ≡ ∃ u > 0, ∀ x̄, ∃ z̄, (⋀ᵢ ⌊xᵢ / u⌋ ≤ zᵢ ≤ xᵢ · u) ∧ ∃ ȳ, θ(z̄, ȳ)`,
where `⌊xᵢ / u⌋ ≤ zᵢ` is the ordered-semiring inequality `xᵢ < (zᵢ + 1) · u`.

Question: if `φ` is an `∀* ∃*`-sentence in the language of Robinson arithmetic with `ℕ ⊨ φ`, is
`φ°` necessarily generically true?

## Formalization notes

* `ForcingCond` encodes a finite chain `ℤ = R_0 ⊆ R_1 ⊆ ⋯ ⊆ R_m` of countable commutative
  linearly ordered rings as an increasing chain of subrings of its top ring `R_m` (`Carrier : Type`)
  with `R_0 = ⊥` (the prime subring `ℤ`) and `R_m = ⊤`; `ForcingCond.Extends` is extension via an
  order-preserving ring embedding identifying the first `m + 1` rings.
* `RingSeq` encodes an infinite chain `ℤ = R_0 ⊆ R_1 ⊆ ⋯` via its union `Carrier = ⋃ i, R_i`,
  and `IsGenericallyTrue` states existence of a countable family of dense sets of conditions such
  that every `RingSeq` extending a condition in each dense set satisfies the property.
* `IsRobPoly`, `RobLe`, and `RobLt` define `Rob_ℛ` and its ordering; `ArithTerm`, `ArithQF`, and
  `PiTwoSentence` formalize `∀* ∃*`-sentences in `{0, S, +, ·}` together with satisfaction
  `HoldsInNat` in `ℕ` and perturbed satisfaction `PerturbedHolds` in `Rob_ℛ`.
-/

namespace OMA.S_mo_405692

/-- A forcing condition: a finite chain `ℤ = R_0 ⊆ R_1 ⊆ ⋯ ⊆ R_len` of countable commutative
linearly ordered rings, represented as subrings of its top ring `Carrier = R_len`. -/
structure ForcingCond : Type 1 where
  len : ℕ
  Carrier : Type
  [instCommRing : CommRing Carrier]
  [instLinearOrder : LinearOrder Carrier]
  [instIsStrictOrderedRing : IsStrictOrderedRing Carrier]
  [instCountable : Countable Carrier]
  subring : Fin (len + 1) → Subring Carrier
  mono : Monotone subring
  zero_eq_bot : subring 0 = ⊥
  last_eq_top : subring (Fin.last len) = ⊤

instance instForcingCondCommRing (p : ForcingCond) : CommRing p.Carrier :=
  p.instCommRing

instance instForcingCondLinearOrder (p : ForcingCond) : LinearOrder p.Carrier :=
  p.instLinearOrder

instance instForcingCondStrictOrdered (p : ForcingCond) : IsStrictOrderedRing p.Carrier :=
  p.instIsStrictOrderedRing

instance instForcingCondCountable (p : ForcingCond) : Countable p.Carrier :=
  p.instCountable

/-- Condition `q` extends `p` if `p.len ≤ q.len` and `p.Carrier` embeds as an ordered ring into
`q.Carrier` identifying `p.subring i` with `q.subring i` for every `i ≤ p.len`. -/
def ForcingCond.Extends (p q : ForcingCond) : Prop :=
  ∃ (hle : p.len ≤ q.len) (f : p.Carrier →+* q.Carrier),
    StrictMono f ∧
    ∀ i : Fin (p.len + 1),
      Subring.map f (p.subring i) =
        q.subring ⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.2) hle)⟩

/-- A set `D` of forcing conditions is dense if every condition admits an extension in `D`. -/
def IsDense (D : Set ForcingCond) : Prop :=
  ∀ p : ForcingCond, ∃ q ∈ D, p.Extends q

/-- An infinite increasing chain `ℛ = (R_i)_{i ∈ ℕ}` of countable commutative linearly ordered
rings with `R_0 = ℤ`, represented as an exhaustive chain of subrings of `Carrier = ⋃ i, R_i`. -/
structure RingSeq : Type 1 where
  Carrier : Type
  [instCommRing : CommRing Carrier]
  [instLinearOrder : LinearOrder Carrier]
  [instIsStrictOrderedRing : IsStrictOrderedRing Carrier]
  [instCountable : Countable Carrier]
  subring : ℕ → Subring Carrier
  mono : Monotone subring
  zero_eq_bot : subring 0 = ⊥
  exhaustive : ∀ a : Carrier, ∃ i : ℕ, a ∈ subring i

instance instRingSeqCommRing (ℛ : RingSeq) : CommRing ℛ.Carrier :=
  ℛ.instCommRing

instance instRingSeqLinearOrder (ℛ : RingSeq) : LinearOrder ℛ.Carrier :=
  ℛ.instLinearOrder

instance instRingSeqStrictOrdered (ℛ : RingSeq) : IsStrictOrderedRing ℛ.Carrier :=
  ℛ.instIsStrictOrderedRing

instance instRingSeqCountable (ℛ : RingSeq) : Countable ℛ.Carrier :=
  ℛ.instCountable

/-- A ring sequence `ℛ` extends a finite condition `p` if `p.Carrier` embeds as an ordered ring
into `ℛ.Carrier` identifying `p.subring i` with `ℛ.subring i` for all `i ≤ p.len`. -/
def RingSeq.ExtendsCond (ℛ : RingSeq) (p : ForcingCond) : Prop :=
  ∃ f : p.Carrier →+* ℛ.Carrier,
    StrictMono f ∧
    ∀ i : Fin (p.len + 1), Subring.map f (p.subring i) = ℛ.subring i.1

/-- A property of ring sequences is generically true (forced by the empty condition) if there is a
countable family of dense sets of conditions such that every sequence meeting all of them satisfies
the property. -/
def IsGenericallyTrue (P : RingSeq → Prop) : Prop :=
  ∃ D : ℕ → Set ForcingCond,
    (∀ m : ℕ, IsDense (D m)) ∧
    ∀ ℛ : RingSeq, (∀ m : ℕ, ∃ q ∈ D m, ℛ.ExtendsCond q) → P ℛ

/-- Membership in `Rob_ℛ`: every degree-`i` coefficient belongs to `R_i` and the leading
coefficient is nonnegative. -/
def IsRobPoly (ℛ : RingSeq) (f : Polynomial ℛ.Carrier) : Prop :=
  (∀ i : ℕ, f.coeff i ∈ ℛ.subring i) ∧ 0 ≤ f.leadingCoeff

/-- The order `f ≤ g` on `Rob_ℛ`, given by nonnegativity of the leading coefficient of `g - f`. -/
def RobLe (ℛ : RingSeq) (f g : Polynomial ℛ.Carrier) : Prop :=
  0 ≤ (g - f).leadingCoeff

/-- The strict order `f < g` on `Rob_ℛ`, given by positivity of the leading coefficient of
`g - f`. -/
def RobLt (ℛ : RingSeq) (f g : Polynomial ℛ.Carrier) : Prop :=
  0 < (g - f).leadingCoeff

/-- First-order terms in the language `{0, S, +, ·}` of Robinson arithmetic in `v` variables. -/
inductive ArithTerm (v : ℕ) : Type
  | var : Fin v → ArithTerm v
  | zero : ArithTerm v
  | succ : ArithTerm v → ArithTerm v
  | add : ArithTerm v → ArithTerm v → ArithTerm v
  | mul : ArithTerm v → ArithTerm v → ArithTerm v

/-- Quantifier-free formulas in the language `{0, S, +, ·}` of Robinson arithmetic. -/
inductive ArithQF (v : ℕ) : Type
  | eq : ArithTerm v → ArithTerm v → ArithQF v
  | not : ArithQF v → ArithQF v
  | and : ArithQF v → ArithQF v → ArithQF v
  | or : ArithQF v → ArithQF v → ArithQF v

/-- An `∀* ∃*`-sentence `∀ x₁ … xₙ ∃ y₁ … yₖ θ(x̄, ȳ)` in the language of Robinson arithmetic. -/
structure PiTwoSentence : Type where
  numUniv : ℕ
  numExist : ℕ
  matrix : ArithQF (numUniv + numExist)

/-- Evaluation of an arithmetic term in `ℕ`. -/
def ArithTerm.evalNat {v : ℕ} (env : Fin v → ℕ) : ArithTerm v → ℕ
  | .var i => env i
  | .zero => 0
  | .succ t => t.evalNat env + 1
  | .add t₁ t₂ => t₁.evalNat env + t₂.evalNat env
  | .mul t₁ t₂ => t₁.evalNat env * t₂.evalNat env

/-- Satisfaction of a quantifier-free arithmetic formula in `ℕ`. -/
def ArithQF.holdsNat {v : ℕ} (env : Fin v → ℕ) : ArithQF v → Prop
  | .eq t₁ t₂ => t₁.evalNat env = t₂.evalNat env
  | .not θ => ¬ θ.holdsNat env
  | .and θ₁ θ₂ => θ₁.holdsNat env ∧ θ₂.holdsNat env
  | .or θ₁ θ₂ => θ₁.holdsNat env ∨ θ₂.holdsNat env

/-- Evaluation of an arithmetic term in the polynomial ring over `R`. -/
noncomputable def ArithTerm.evalPoly {R : Type} [CommRing R] {v : ℕ}
    (env : Fin v → Polynomial R) : ArithTerm v → Polynomial R
  | .var i => env i
  | .zero => 0
  | .succ t => t.evalPoly env + 1
  | .add t₁ t₂ => t₁.evalPoly env + t₂.evalPoly env
  | .mul t₁ t₂ => t₁.evalPoly env * t₂.evalPoly env

/-- Satisfaction of a quantifier-free arithmetic formula in the polynomial ring over `R`. -/
def ArithQF.holdsPoly {R : Type} [CommRing R] {v : ℕ}
    (env : Fin v → Polynomial R) : ArithQF v → Prop
  | .eq t₁ t₂ => t₁.evalPoly env = t₂.evalPoly env
  | .not θ => ¬ θ.holdsPoly env
  | .and θ₁ θ₂ => θ₁.holdsPoly env ∧ θ₂.holdsPoly env
  | .or θ₁ θ₂ => θ₁.holdsPoly env ∨ θ₂.holdsPoly env

/-- Standard truth `ℕ ⊨ φ` of an `∀* ∃*`-sentence `φ`. -/
def PiTwoSentence.HoldsInNat (φ : PiTwoSentence) : Prop :=
  ∀ xs : Fin φ.numUniv → ℕ, ∃ ys : Fin φ.numExist → ℕ,
    φ.matrix.holdsNat (Fin.addCases xs ys)

/-- Truth `Rob_ℛ ⊨ φ°` of the perturbed sentence `φ°` in the ordered semiring `Rob_ℛ`. -/
def PiTwoSentence.PerturbedHolds (φ : PiTwoSentence) (ℛ : RingSeq) : Prop :=
  ∃ u : Polynomial ℛ.Carrier, IsRobPoly ℛ u ∧ u ≠ 0 ∧
    ∀ xs : Fin φ.numUniv → Polynomial ℛ.Carrier, (∀ i, IsRobPoly ℛ (xs i)) →
      ∃ zs : Fin φ.numUniv → Polynomial ℛ.Carrier, (∀ i, IsRobPoly ℛ (zs i)) ∧
        (∀ i, RobLt ℛ (xs i) ((zs i + 1) * u) ∧ RobLe ℛ (zs i) (xs i * u)) ∧
        ∃ ys : Fin φ.numExist → Polynomial ℛ.Carrier, (∀ j, IsRobPoly ℛ (ys j)) ∧
          φ.matrix.holdsPoly (Fin.addCases zs ys)

/-- Question of MO 405692: is `φ°` generically true for every `∀* ∃*`-sentence `φ` in the language
of Robinson arithmetic satisfying `ℕ ⊨ φ`? -/
theorem main :
    ∀ φ : PiTwoSentence, φ.HoldsInNat → IsGenericallyTrue φ.PerturbedHolds := by
  sorry

end OMA.S_mo_405692
