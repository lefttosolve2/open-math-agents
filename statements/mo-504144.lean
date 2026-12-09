import Mathlib

/-!
# Finite type subcomplex which is homology equivalent to the given one

Source: https://mathoverflow.net/questions/504144
-/

open CategoryTheory Simplicial

namespace OMA.S_mo_504144

/-- A simplicial set `Y` is of finite type if it has finitely many simplices in each degree. -/
def IsFiniteType (Y : SSet.{0}) : Prop :=
  ∀ n : ℕ, Finite (Y _⦋n⦌)

/-- A simplicial set `X` is countable if it has countably many simplices in each degree. -/
def IsCountable (X : SSet.{0}) : Prop :=
  ∀ n : ℕ, Countable (X _⦋n⦌)

/-- A subcomplex `Y` of `X` is an integral homology equivalence if the inclusion `Y ↪ X`
induces an isomorphism on simplicial homology with `ℤ` coefficients in every degree. -/
def IsIntegralHomologyEquiv {X : SSet.{0}} (Y : X.Subcomplex) : Prop :=
  ∀ n : ℕ, IsIso (SSet.homologyMap Y.ι (AddCommGrpCat.of ℤ) n)

/-- Question 1 of MO 504144 for a finite simplicial set `K`: every countable simplicial set `X`
whose geometric realization is homotopy equivalent to `|K|` contains a finite-type subcomplex
`Y` whose inclusion `Y ↪ X` is an integral homology equivalence. -/
def Q1HoldsFor (K : SSet.{0}) : Prop :=
  ∀ (X : SSet.{0}),
    IsCountable X →
    Nonempty (ContinuousMap.HomotopyEquiv |X| |K|) →
    ∃ (Y : X.Subcomplex),
      IsFiniteType (Y : SSet.{0}) ∧ IsIntegralHomologyEquiv Y

/-- Question 2 of MO 504144 for a finite simplicial set `K`: for every countable simplicial
set `X` whose geometric realization is homotopy equivalent to `|K|` and every finite-type
subcomplex `Z ⊂ X`, there exists a finite-type subcomplex `Y` with `Z ≤ Y` whose inclusion
`Y ↪ X` is an integral homology equivalence. -/
def Q2HoldsFor (K : SSet.{0}) : Prop :=
  ∀ (X : SSet.{0}),
    IsCountable X →
    Nonempty (ContinuousMap.HomotopyEquiv |X| |K|) →
    ∀ (Z : X.Subcomplex),
      IsFiniteType (Z : SSet.{0}) →
      ∃ (Y : X.Subcomplex),
        Z ≤ Y ∧ IsFiniteType (Y : SSet.{0}) ∧ IsIntegralHomologyEquiv Y

/-- The standard 2-cell simplicial model of the 2-sphere `S²`, obtained by collapsing the
boundary `∂Δ[2]` of the 2-simplex `Δ[2]` to a point `Δ[0]`. -/
noncomputable def S2Model : SSet.{0} :=
  Limits.pushout (SSet.boundary 2).ι (Limits.terminal.from (SSet.boundary 2 : SSet.{0}))

/-- Either Question 2 of MO 504144 holds for some non-empty finite simplicial set `K`
(for example a point `Δ[0]` or a finite bouquet of circles `S¹`), or Question 1 holds
for the simply connected finite CW complex `|S2Model| ≅ S²`. -/
theorem main :
    (∃ (K : SSet.{0}), SSet.Finite K ∧ Nonempty (K _⦋0⦌) ∧ Q2HoldsFor K) ∨
    Q1HoldsFor S2Model := by
  sorry

end OMA.S_mo_504144
