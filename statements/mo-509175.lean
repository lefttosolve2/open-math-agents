import Mathlib

/-! # New geometric homology theory
https://mathoverflow.net/questions/509175

Obstruction to the proposed atlas with the ordinary simplex boundary topology:
in dimension n ≥ 2 even the first vertex chart is not continuous.
-/
namespace OMA.S_mo_509175
open Set

def Junction (n : ℕ) := {x : Fin n → ℝ // (∀ i, 0 ≤ x i) ∧ ∃ i, x i = 0}
def face (n : ℕ) (i : Fin n) : Set (Junction n) := {x | x.val i = 0}
def enlarged (n : ℕ) : TopologicalSpace (Junction n) :=
  TopologicalSpace.generateFrom {s | ∃ (i : Fin n) (U : Set (Fin n → ℝ)), IsOpen U ∧ s = face n i ∩ Subtype.val ⁻¹' U}
def chartDomain (n : ℕ) := {x : Fin (n+1) → ℝ // (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ (∃ i, x i = 0) ∧ 0 < x 0}
def project (n : ℕ) (x : chartDomain n) : Junction n :=
  ⟨fun i => x.val i.succ, fun i => x.property.1 _, by
    obtain ⟨i, hi⟩ := x.property.2.2.1
    cases i using Fin.cases with
    | zero => exact False.elim ((ne_of_gt x.property.2.2.2) hi)
    | succ j => exact ⟨j, hi⟩⟩

theorem main : ∀ k : ℕ, ¬ @Continuous _ _ (TopologicalSpace.induced Subtype.val inferInstance : TopologicalSpace (chartDomain (k+2))) (enlarged (k+2)) (project (k+2)) := by sorry
end OMA.S_mo_509175
