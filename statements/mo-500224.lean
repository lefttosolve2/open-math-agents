import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

namespace OMA.S_mo_500224

/-!
Source: https://mathoverflow.net/questions/500224
Jean's question and answer (https://mathoverflow.net/a/500408), and Sam Nead's
comment, identify a mismatch between (A6) and its use in (A7) of Beardon's
The Geometry of Discrete Groups, Section 9.8.

The first conclusion formalizes the obstruction to the literal uniform (A6).
The side gluing enters through its equivalence classes: interior classes are
singletons and a paired boundary point has a representative on another sheet.
The second conclusion makes precise the compactness argument for the
uniform-radius local-chart interpretation used in the covering argument.
-/

open Set Metric

variable {X G : Type*} [MetricSpace X] [Group G] [MulAction G X]

abbrev Piece (G : Type*) (P : Set X) := G × (closure P : Set X)

def develop {P : Set X} (p : Piece G P) : X := p.1 • (p.2 : X)

def glueClass {P : Set X} (R : Setoid (Piece G P)) (p : Piece G P) :
    Set (Piece G P) := {q | R.r p q}

def piecesNear {P : Set X} (R : Setoid (Piece G P)) (x : closure P)
    (r : ℝ) : Set (Piece G P) :=
  {q | ∃ p ∈ glueClass R (1, x), p.1 = q.1 ∧ (q.2 : X) ∈ ball (p.2 : X) r}

def A6At {P : Set X} (R : Setoid (Piece G P)) (x : closure P)
    (r : ℝ) : Prop :=
  (glueClass R (1, x)).Finite ∧
  develop '' piecesNear R x r = ball (x : X) r ∧
  ∀ w ∈ ball (x : X) r, ∃ p : Piece G P,
    {q ∈ piecesNear R x r | develop q = w} = glueClass R p

theorem main : ∀ (X G : Type*) [MetricSpace X] [Group G] [MulAction G X]
    (P : Set X) (R : Setoid (Piece G P)),
    (IsOpen P → (frontier P).Nonempty →
      (∀ x : closure P, (x : X) ∈ P → glueClass R (1, x) = {(1, x)}) →
      (∀ y : closure P, (y : X) ∈ frontier P →
        ∃ q ∈ glueClass R (1, y), q.1 ≠ 1) →
      ¬ ∃ r > 0, ∀ x : closure P, A6At R x r) ∧
    (∀ (ι : Type*) (U : ι → Set X), IsCompact (closure P) →
      (∀ i, IsOpen (U i)) → closure P ⊆ ⋃ i, U i →
      ∃ r > 0, ∀ x ∈ closure P, ∃ i, ball x r ⊆ U i) := by
  sorry

end OMA.S_mo_500224
