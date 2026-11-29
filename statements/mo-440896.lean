import Mathlib

/-! On the full powerset of a topological monoid, setwise multiplication is
continuous for the lower Vietoris topology. On the additive monoid ℕ × ℝ,
it is discontinuous for both the upper and the full Vietoris topologies.

Source: https://mathoverflow.net/questions/440896
-/

namespace OMA.S_mo_440896

open Set TopologicalSpace
open scoped Topology

def upper (X : Type) [TopologicalSpace X] : TopologicalSpace (Set X) :=
  generateFrom (powerset '' {U : Set X | IsOpen U})

def lower (X : Type) [TopologicalSpace X] : TopologicalSpace (Set X) :=
  generateFrom ((fun U : Set X => {s | (s ∩ U).Nonempty}) '' {U | IsOpen U})

def setMul {X : Type} [Monoid X] (s : Set X × Set X) : Set X :=
  image2 (· * ·) s.1 s.2

abbrev Counterexample := Multiplicative (ℕ × ℝ)

theorem main :
    (∀ (X : Type) [Monoid X] [TopologicalSpace X] [ContinuousMul X],
      Continuous[@instTopologicalSpaceProd _ _ (lower X) (lower X), lower X] (setMul (X := X))) ∧
    ¬ Continuous[@instTopologicalSpaceProd _ _ (upper Counterexample) (upper Counterexample), upper Counterexample]
      (setMul (X := Counterexample)) ∧
    ¬ Continuous[@instTopologicalSpaceProd _ _ (TopologicalSpace.vietoris Counterexample)
      (TopologicalSpace.vietoris Counterexample), TopologicalSpace.vietoris Counterexample]
      (setMul (X := Counterexample)) := by sorry

end OMA.S_mo_440896
