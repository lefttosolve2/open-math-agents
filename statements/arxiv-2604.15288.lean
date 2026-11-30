import Mathlib

/-!
# Generalization of Pearl's front-door criterion

Source: https://arxiv.org/abs/2604.15288, Section 6.

A finite graph with finite state spaces determines a table of formal labels, one
per node, assignment to its parents, and state at the node. Row products and
finite counts construct two integer polynomials. Comparing their coefficients gives
a necessary and sufficient criterion for the front-door functional to equal the
truncated-factorization effect for every admissible conditional table.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2604_15288

noncomputable section

/-- Finite DAG and nonempty finite state spaces. The remaining nodes are latent. -/
structure CausalGraph (ι : Type) where
  parents : ι → Finset ι
  rank : ι → ℕ
  rank_lt : ∀ i j, j ∈ parents i → rank j < rank i
  observed : Finset ι
  stateSize : ι → ℕ

abbrev State {ι : Type} (G : CausalGraph ι) (i : ι) := Fin (G.stateSize i + 1)
abbrev Full {ι : Type} (G : CausalGraph ι) := (i : ι) → State G i
abbrev Partial {ι : Type} (G : CausalGraph ι) (S : Finset ι) :=
  (i : S) → State G i.val

def restr {ι : Type} {G : CausalGraph ι} (S : Finset ι) (a : Full G) :
    Partial G S := fun i => a i.val

abbrev Entry {ι : Type} (G : CausalGraph ι) :=
  Σ i : ι, Partial G (G.parents i) × State G i

abbrev Weights {ι : Type} (G : CausalGraph ι) := Entry G → ℝ
abbrev CountPoly {ι : Type} (G : CausalGraph ι) := MvPolynomial (Entry G) ℤ

def rowTotal {ι : Type} {G : CausalGraph ι}
    (w : Weights G) (i : ι) (r : Partial G (G.parents i)) : ℝ :=
  ∑ v : State G i, w ⟨i, r, v⟩

/-- Normalizing nonnegative row weights parametrizes every conditional probability table. -/
def conditional {ι : Type} {G : CausalGraph ι} (w : Weights G) (a : Full G) (i : ι) : ℝ :=
  w ⟨i, restr (G.parents i) a, a i⟩ / rowTotal w i (restr (G.parents i) a)

def joint {ι : Type} [Fintype ι] [DecidableEq ι] {G : CausalGraph ι}
    (w : Weights G) (I : Finset ι) (a : Full G) : ℝ :=
  ∏ i ∈ Finset.univ \ I, conditional w a i

def mass {ι : Type} [Fintype ι] [DecidableEq ι] {G : CausalGraph ι}
    (w : Weights G) (I : Finset ι) (E : Full G → Prop) : ℝ := by
  classical
  exact ∑ a ∈ Finset.univ.filter E, joint w I a

/-- The paper requires every observed joint mass to be positive. -/
def Admissible {ι : Type} [Fintype ι] [DecidableEq ι] {G : CausalGraph ι}
    (w : Weights G) : Prop :=
  (∀ u, 0 ≤ w u) ∧
  (∀ i r, 0 < rowTotal w i r) ∧
  (∀ o : Partial G G.observed, 0 < mass w ∅ (fun a => restr G.observed a = o))

structure Query {ι : Type} (G : CausalGraph ι) where
  X : Finset ι
  Y : Finset ι
  Z : Finset ι
  treatment_observed : X ⊆ G.observed
  outcome_observed : Y ⊆ G.observed
  mediator_observed : Z ⊆ G.observed
  treatment_outcome : Disjoint X Y
  treatment_mediator : Disjoint X Z
  outcome_mediator : Disjoint Y Z

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : CausalGraph ι} (Q : Query G)

def eventX (x : Partial G Q.X) (a : Full G) : Prop := restr Q.X a = x

def eventXZ (x : Partial G Q.X) (z : Partial G Q.Z) (a : Full G) : Prop :=
  restr Q.X a = x ∧ restr Q.Z a = z

def eventXYZ (x : Partial G Q.X) (y : Partial G Q.Y) (z : Partial G Q.Z) (a : Full G) : Prop :=
  restr Q.X a = x ∧ restr Q.Y a = y ∧ restr Q.Z a = z

def eventXY (x : Partial G Q.X) (y : Partial G Q.Y) (a : Full G) : Prop :=
  restr Q.X a = x ∧ restr Q.Y a = y

def intervention (w : Weights G) (x : Partial G Q.X) (y : Partial G Q.Y) : ℝ :=
  mass w Q.X (eventXY Q x y)

def frontDoor (w : Weights G) (x₀ : Partial G Q.X) (y : Partial G Q.Y) : ℝ :=
  ∑ z : Partial G Q.Z,
    (mass w ∅ (eventXZ Q x₀ z) / mass w ∅ (eventX Q x₀)) *
    ∑ x : Partial G Q.X,
      (mass w ∅ (eventXYZ Q x y z) / mass w ∅ (eventXZ Q x z)) *
      mass w ∅ (eventX Q x)

/-- A local table row is counted by its formal sum of possible state labels. -/
def rowPoly (i : ι) (r : Partial G (G.parents i)) : CountPoly G :=
  ∑ v : State G i, MvPolynomial.X ⟨i, r, v⟩

def nodeDen (i : ι) : CountPoly G :=
  ∏ r : Partial G (G.parents i), rowPoly i r

def commonDen (G : CausalGraph ι) : CountPoly G := ∏ i : ι, nodeDen i

/-- Select the label determined by an active row. All inactive rows allow every label.
The product counts completions of all table rows. -/
def nodeNum (I : Finset ι) (a : Full G) (i : ι) : CountPoly G := by
  classical
  exact if i ∈ I then nodeDen i
    else MvPolynomial.X ⟨i, restr (G.parents i) a, a i⟩ *
      ∏ r ∈ Finset.univ.erase (restr (G.parents i) a), rowPoly i r

def massPoly (I : Finset ι) (E : Full G → Prop) : CountPoly G := by
  classical
  exact ∑ a ∈ Finset.univ.filter E, ∏ i : ι, nodeNum I a i

abbrev Pair := Partial G Q.X × Partial G Q.Z

def pairPoly (p : Pair Q) : CountPoly G := massPoly ∅ (eventXZ Q p.1 p.2)

def leftCount (x₀ : Partial G Q.X) (y : Partial G Q.Y) : CountPoly G :=
  massPoly Q.X (eventXY Q x₀ y) * massPoly ∅ (eventX Q x₀) * ∏ p : Pair Q, pairPoly Q p

def rightCount (x₀ : Partial G Q.X) (y : Partial G Q.Y) : CountPoly G := by
  classical
  exact ∑ p : Pair Q,
    massPoly ∅ (eventXZ Q x₀ p.2) * massPoly ∅ (eventXYZ Q p.1 y p.2) *
    massPoly ∅ (eventX Q p.1) * ∏ q ∈ Finset.univ.erase p, pairPoly Q q

/-- A graph-and-state-space test. For each treatment and outcome assignment,
the two constructions must count the same multiplicity for every multiset of local labels.
Polynomial equality compares these integer coefficients. -/
def GraphCriterion : Prop :=
  ∀ x₀ y, leftCount Q x₀ y = rightCount Q x₀ y

theorem main : GraphCriterion Q ↔
    ∀ w : Weights G, Admissible w →
      ∀ x₀ y, intervention Q w x₀ y = frontDoor Q w x₀ y := by sorry

end

end OMA.S_arxiv_2604_15288
