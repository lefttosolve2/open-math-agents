import Mathlib

/-!
# An explicit exponential for the doubled-space rotation

https://mathoverflow.net/questions/485574
The question invites similar examples with changed data. Carlo Beenakker's
second construction places the two basis systems in separate summands, so a
paired cosine vector and sine vector are rotated by the same two-by-two block.
Here the block is realized over any complex Banach star algebra, in particular
as a matrix of bounded operators on the two summands of a Hilbert space.
-/

namespace OMA.S_mo_485574

open scoped Matrix

noncomputable def generator : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (Real.pi : ℂ) / 2 * Complex.I; -((Real.pi : ℂ) / 2 * Complex.I), 0]

noncomputable def blockRotation : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

theorem main : ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [StarRing A] [StarModule ℂ A],
    let B := generator.map (algebraMap ℂ A)
    let U := blockRotation.map (algebraMap ℂ A)
    B.IsHermitian ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ NormedSpace.exp (Complex.I • B) = U := by
  sorry

end OMA.S_mo_485574
