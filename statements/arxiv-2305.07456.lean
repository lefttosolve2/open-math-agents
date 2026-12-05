import Mathlib.Topology.Path
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

/-! Coarse Hadwiger conjecture, Georgakopoulos and Papasoglu,
https://arxiv.org/abs/2305.07456, Conjecture 1.3. -/

open scoped BigOperators unitInterval

namespace OMA.S_arxiv_2305_07456

/-- The length-space hypothesis via the usual supremum of sums
over ordered finite partitions of a continuous path's parameter interval. -/
def IsLengthSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ ε : ℝ, 0 < ε →
    ∃ p : Path x y, ∀ m : ℕ, ∀ t : Fin (m + 1) → I, StrictMono t →
      (∑ i : Fin m, dist (p (t i.castSucc)) (p (t i.succ))) ≤ dist x y + ε

abbrev Edge (r : ℕ) := {e : Fin r × Fin r // e.1 < e.2}

/-- Pointwise separation expresses a lower bound on the set distance. -/
def Separated {X : Type*} [MetricSpace X] (K : ℝ) (A B : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, K ≤ dist x y

def HasFatCompleteMinor (X : Type*) [MetricSpace X] (r : ℕ) (K : ℝ) : Prop :=
  ∃ B : Fin r → Set X, ∃ a b : Edge r → X,
    ∃ P : ∀ e : Edge r, Path (a e) (b e),
      (∀ v, IsConnected (B v)) ∧
      (∀ v w, v ≠ w → Separated K (B v) (B w)) ∧
      (∀ e, Function.Injective (P e : I → X) ∧
        a e ∈ B e.val.1 ∧ b e ∈ B e.val.2 ∧
        Set.range (P e : I → X) ∩ (⋃ v, B v) = ({a e, b e} : Set X)) ∧
      (∀ e f, e ≠ f → Separated K (Set.range (P e : I → X)) (Set.range (P f : I → X))) ∧
      (∀ e v, v ≠ e.val.1 → v ≠ e.val.2 →
        Separated K (Set.range (P e : I → X)) (B v))

/-- A cover of uniformly linearly bounded diameter with r colours, each
colour class consisting of pairwise s-separated sets at scale s. -/
def ANCover (X : Type*) [MetricSpace X] (r : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 < s →
    ∃ U : Fin r → Set (Set X),
      (∀ x : X, ∃ i, ∃ A ∈ U i, x ∈ A) ∧
      (∀ i, ∀ A ∈ U i, ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ c * s) ∧
      (∀ i, ∀ A ∈ U i, ∀ B ∈ U i, A ≠ B → Separated s A B)

theorem main : ∀ (X : Type*) [MetricSpace X], IsLengthSpace X →
    ∀ n : ℕ, 0 < n → (¬ ∀ K : ℝ, 0 < K → HasFatCompleteMinor X (n + 1) K) →
      ANCover X n := by
  sorry

end OMA.S_arxiv_2305_07456
