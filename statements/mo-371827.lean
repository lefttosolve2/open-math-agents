import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# How absolute is NIP in a model?

Source: https://mathoverflow.net/questions/371827

Both forcing questions concern an uncountable, uniformly bounded family of continuous real
functions on a compact Hausdorff space. The conclusion answers Question 1 negatively and
Question 2 affirmatively.

A set forcing is presented by a nonempty preorder, with smaller conditions stronger. A
name for a sequence in the ground family is given by its persistent, single-valued decisions,
with a dense set of deciding conditions at each coordinate. It names a surjection precisely
when conditions assigning each ground element to some coordinate are dense. Statements forced
by a condition can be read on the preorder of conditions below it.

Failure of NIP in the canonical compact space in the extension is expressed by a sequence name
and a pair of rational thresholds for which every decided finite prefix realizes all binary
patterns in the ground space. The uniform bound persists on the canonical compact space
by density and continuity. Given an independent sequence in that space, one can choose two
rational thresholds strictly between its original thresholds.
Each finite pattern then has an open neighborhood of realizations at the new thresholds,
which meets the dense ground space. Conversely, ground realizations of every finite pattern
give the finite intersection property for the corresponding closed sets in the canonical
compact space. All finite patterns and rational thresholds are ground objects, and a condition
can be strengthened to decide the two thresholds. This presents the forcing questions using
only ground-space data. A forcing preserves NIP if no condition forces failure.
-/

namespace OMA.S_mo_371827

universe u v w

/-- All patterns of low values (true) and high values (false) are realized. -/
def Shatters {ι : Type*} {X : Type*} (f : ι → X → ℝ) (r s : ℝ) : Prop :=
  ∀ pattern : ι → Bool, ∃ x : X, ∀ i, if pattern i then f i x ≤ r else s ≤ f i x

/-- The first condition of the BFT theorem in the question. -/
def NIP {X : Type*} [TopologicalSpace X] (A : Set C(X, ℝ)) : Prop :=
  ∀ (r s : ℝ) (_ : r < s) (f : ℕ → A), ¬ Shatters (fun i x => (f i : C(X, ℝ)) x) r s

/-- A forcing name for a sequence with values in a ground type, given by its decisions. -/
structure SequenceName (P : Type v) [Preorder P] (A : Type u) where
  value : P → ℕ → A → Prop
  unique : ∀ {p n a b}, value p n a → value p n b → a = b
  persistent : ∀ {p q n a}, q ≤ p → value p n a → value q n a
  dense : ∀ p n, ∃ q ≤ p, ∃ a, value q n a

/-- The forcing makes the nonempty ground family countable. -/
def Collapses (P : Type v) [Preorder P] (A : Type u) : Prop :=
  ∃ name : SequenceName P A, ∀ p a, ∃ q ≤ p, ∃ n, name.value q n a

/-- The forcing forces an independent sequence in the canonical compact space. -/
def ForcesFailure {X : Type u} [TopologicalSpace X] (P : Type v) [Preorder P]
    (A : Set C(X, ℝ)) : Prop :=
  ∃ name : SequenceName P A, ∃ r s : ℚ, r < s ∧
    ∀ (p : P) (n : ℕ) (f : Fin n → A), (∀ i : Fin n, name.value p i (f i)) →
      Shatters (fun (i : Fin n) x => (f i : C(X, ℝ)) x) r s

/-- There is no bad collapse, and every family in the question admits a preserving collapse. -/
theorem main :
    (¬ ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
        (A : Set C(X, ℝ)),
        (∃ M : ℝ, ∀ (f : A) (x : X), |(f : C(X, ℝ)) x| ≤ M) ∧
        ¬ Countable A ∧ NIP A ∧
        ∃ (P : Type (max u w)) (_ : Preorder P),
          Nonempty P ∧ Collapses P A ∧ ForcesFailure P A) ∧
    (∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
        (A : Set C(X, ℝ)),
        (∃ M : ℝ, ∀ (f : A) (x : X), |(f : C(X, ℝ)) x| ≤ M) →
        ¬ Countable A → NIP A →
        ∃ (P : Type (max u w)) (_ : Preorder P),
          Nonempty P ∧ Collapses P A ∧ ∀ p : P, ¬ ForcesFailure (Set.Iic p) A) := by sorry

end OMA.S_mo_371827
