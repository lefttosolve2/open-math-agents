import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# How many linear matroids are transversal

Source: https://mathoverflow.net/questions/446097

We count labelled matroids on a fixed ground set of size (n) by their families of
independent sets. A transversal presentation is an arbitrary finite indexed family
of subsets of the ground set. A set is independent when its elements can be assigned
injectively to presentation sets that contain them. A linear representation assigns
vectors so that the independent sets are exactly the linearly independent subfamilies.
On a finite ground set, a presentation can retain the labels from one matching per
independent set, and a representation can use the finite-dimensional span of its vectors.

The question asks for estimates, with particular interest in real representability.
We give a uniform upper bound on the transversal count and a lower bound on the
representable count over each infinite field. The proportion tends to zero both
among real-representable matroids and among matroids representable over some field.
-/

namespace OMA.S_mo_446097

/-- Independent sets presented by a finite indexed family of finite sets. -/
def Matchable {α ι : Type} (A : ι → Finset α) (X : Set α) : Prop :=
  ∃ f : X → ι, Function.Injective f ∧ ∀ x, x.val ∈ A (f x)

/-- A transversal matroid, specified by its independent sets. -/
def IsTransversal {α : Type} (I : Set (Set α)) : Prop :=
  ∃ m : ℕ, ∃ A : Fin m → Finset α, ∀ X : Set α, X ∈ I ↔ Matchable A X

/-- A matroid represented over (K), specified by its independent sets. -/
def IsRepresentable (K : Type) [Field K] {α : Type} (I : Set (Set α)) : Prop :=
  ∃ d : Type, ∃ _ : Fintype d, ∃ v : α → d → K,
    ∀ X : Set α, X ∈ I ↔ LinearIndependent K (fun x : X ↦ v x.val)

/-- The number of transversal matroids on the labelled ground set `Fin n`. -/
noncomputable def transversalCount (n : ℕ) : ℕ :=
  Nat.card {I : Set (Set (Fin n)) // IsTransversal I}

/-- The number of labelled matroids representable over the given field. -/
noncomputable def representableCount (K : Type) [Field K] (n : ℕ) : ℕ :=
  Nat.card {I : Set (Set (Fin n)) // IsRepresentable K I}

/-- The number of labelled matroids representable over some field. -/
noncomputable def linearCount (n : ℕ) : ℕ :=
  Nat.card {I : Set (Set (Fin n)) // ∃ K : Type, ∃ inst : Field K, @IsRepresentable K inst (Fin n) I}

/-- Eventually the total is positive and the count is at most any prescribed
positive reciprocal integer fraction of the total. This expresses convergence
of the proportion to zero using only the integer counts. -/
def HasVanishingProportion (count total : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, 0 < total n ∧ (c + 1) * count n ≤ total n

theorem main :
    (∀ n : ℕ, transversalCount n ≤ 2 ^ (n * n)) ∧
    (∀ (K : Type) [Field K] [Infinite K] (k n : ℕ), 3 * k + 1 ≤ n →
      k ^ (k * k) ≤ representableCount K n) ∧
    HasVanishingProportion transversalCount (representableCount ℝ) ∧
    HasVanishingProportion transversalCount linearCount := by sorry

end OMA.S_mo_446097
