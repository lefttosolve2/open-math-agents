import Mathlib

/-!
# The box and finite-coordinate final topologies differ

Source: https://mathoverflow.net/questions/479433

An open neighborhood of zero for the final topology has open
preimages under all the finite-coordinate inclusions. A neighborhood
of zero for the box topology must contain a box of strictly positive
coordinate radii. The theorem produces a set meeting the first
condition and failing the second for every uncountable index type.
-/

namespace OMA.S_mo_479433

abbrev Vectors (S : Type*) := {v : S → ℝ // (Function.support v).Finite}

noncomputable def includeFinite {S : Type*} (I : Finset S) (x : I → ℝ) : Vectors S := by
  classical
  let f (s : S) := if hs : s ∈ I then x ⟨s, hs⟩ else 0
  exact ⟨f, I.finite_toSet.subset (fun s hs => by by_contra h; exact hs (dif_neg h))⟩

def zeroVector (S : Type*) : Vectors S := ⟨0, by simp⟩

theorem main : ∀ (S : Type*) [Uncountable S], ∃ U : Set (Vectors S),
    zeroVector S ∈ U ∧
    (∀ I : Finset S, IsOpen (includeFinite I ⁻¹' U)) ∧
    ∀ ε : S → ℝ, (∀ s, 0 < ε s) →
      ∃ v : Vectors S, (∀ s, |v.val s| < ε s) ∧ v ∉ U := by
  sorry

end OMA.S_mo_479433
