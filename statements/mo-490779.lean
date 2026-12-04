import Mathlib

/-!
# Any closed subset of a Tychonoff space $X$ is a $CZ$-set. Is X then normal?

Source: https://mathoverflow.net/questions/490779
Credit: @bufoproover

A zero-set in $X$ is the full preimage of $\{0\}$ under a continuous
real-valued function on $X$. A subset $A$ of $X$ is a $CZ$-set if there
are two families of zero-sets in $X$, $(F_i)_{i \in \omega}$ and
$(S_j)_{j \in \omega}$, such that $A$ is the union of the $F_i$ and its
complement in $X$ is the union of the $S_j$. Both families are indexed by
all natural numbers starting at zero, and empty terms and repetitions
are allowed.

Suppose $X$ is Tychonoff, meaning completely regular and Hausdorff, and
every closed subset of $X$ is a $CZ$-set. Must $X$ be normal, meaning that
any two disjoint closed sets have disjoint open neighborhoods? The
statement takes the affirmative answer.
-/

namespace OMA.S_mo_490779

open Set

def IsZeroSet {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ f : ContinuousMap X ℝ, A = (f : X → ℝ) ⁻¹' ({0} : Set ℝ)

def IsCZSet {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ F S : ℕ → Set X,
    (∀ i, IsZeroSet (F i)) ∧
    (∀ j, IsZeroSet (S j)) ∧
    A = (⋃ i, F i) ∧
    Aᶜ = (⋃ j, S j)

theorem main :
    ∀ (X : Type*) [TopologicalSpace X] [T35Space X],
      (∀ A : Set X, IsClosed A → IsCZSet A) → NormalSpace X := by
  sorry

end OMA.S_mo_490779
