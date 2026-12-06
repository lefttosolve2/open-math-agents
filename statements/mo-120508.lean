import Mathlib

/-!
# Partitions of central sets via dynamical systems

Source: https://mathoverflow.net/questions/120508
Credit: @changeMa37

The witness is a compact metrizable system. Uniform recurrence is expressed by minimality of
the forward orbit closure, equivalent here to bounded gaps in returns to every neighborhood.
Proximality is expressed by the pair orbit having a diagonal limit point. In a compact metric
space this is equivalent to the existence of arbitrarily late times with distance tending to
zero, since equality at one finite iterate persists at later times.
-/

open Set TopologicalSpace

namespace OMA.S_mo_120508

def orbitClosure {X : Type*} [TopologicalSpace X] (T : X → X) (x : X) : Set X :=
  closure (range fun n : ℕ ↦ (T^[n]) x)

def uniformlyRecurrent {X : Type*} [TopologicalSpace X] (T : X → X) (y : X) : Prop :=
  ∀ z ∈ orbitClosure T y, orbitClosure T z = orbitClosure T y

def proximal {X : Type*} [TopologicalSpace X] (T : X → X) (x y : X) : Prop :=
  ∃ z : X, (z, z) ∈ closure (range fun n : ℕ ↦ ((T^[n]) x, (T^[n]) y))

def central (S : Set ℕ) : Prop :=
  ∃ (X : Type) (top : TopologicalSpace X),
    letI : TopologicalSpace X := top
    CompactSpace X ∧ MetrizableSpace X ∧
    ∃ (T : X → X) (x y : X) (U : Set X),
      Continuous T ∧ uniformlyRecurrent T y ∧ proximal T x y ∧
      IsOpen U ∧ y ∈ U ∧ S = {n | 0 < n ∧ (T^[n]) x ∈ U}

theorem main :
    ∀ (q : ℕ) (S : Set ℕ) (B : Fin q → Set ℕ),
    central S → (⋃ i, B i) = S → Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
    ∃ i : Fin q, ∃ A : Set ℕ, A ⊆ B i ∧ central A := by
  sorry

end OMA.S_mo_120508
