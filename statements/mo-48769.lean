import Mathlib

/-!
# Covering a subset by submanifolds

Source: https://mathoverflow.net/questions/48769
Credit: @xstreck1

-/

namespace OMA.S_mo_48769

open scoped ContDiff

abbrev Ambient (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- In smooth ambient coordinates around each point, the set is a slice
of a real linear subspace of the prescribed dimension. -/
def IsSmoothSubmanifold {N : ℕ} (l : ℕ) (S : Set (Ambient N)) : Prop :=
  ∀ x ∈ S, ∃ (e : OpenPartialHomeomorph (Ambient N) (Ambient N))
    (V : Submodule ℝ (Ambient N)),
    x ∈ e.source ∧ Module.finrank ℝ V = l ∧
    ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
    ∀ y ∈ e.source, (y ∈ S ↔ e y ∈ V)

/-- For each fixed dimension `l`, consider sufficiently large ambient dimensions.
Every point of the compact set has a relative neighborhood in some
smooth submanifold. Must a single submanifold of that dimension contain it? -/
theorem main : ∀ l : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ K : Set (Ambient N), IsCompact K →
    (∀ x ∈ K, ∃ U S : Set (Ambient N),
      IsOpen U ∧ x ∈ U ∧ IsSmoothSubmanifold l S ∧ K ∩ U ⊆ S) →
    ∃ S : Set (Ambient N), IsSmoothSubmanifold l S ∧ K ⊆ S := by
  sorry

end OMA.S_mo_48769

