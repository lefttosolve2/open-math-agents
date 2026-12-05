import OMAStatements.S_mo_128231
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_128231.main := by
  intro X _ φ I c hnon hshift hbound x y hsharp
  have hshiftxy : I (φ x) - I (φ y) = I x - I y := by
    rw [hshift x, hshift y]
    ring
  have habs : |I (φ x) - I (φ y)| = |I x - I y| := by
    rw [hshiftxy]
  have hlow : dist x y ≤ dist (φ x) (φ y) := by
    calc
      dist x y = |I x - I y| := hsharp.symm
      _ = |I (φ x) - I (φ y)| := habs.symm
      _ ≤ dist (φ x) (φ y) := hbound (φ x) (φ y)
  exact le_antisymm (hnon x y) hlow
