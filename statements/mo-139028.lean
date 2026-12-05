import Mathlib

open Algebra.TensorProduct

namespace OMA.S_mo_139028

/-- The affine-local form of the fiberwise vanishing test for maps of vector
bundles. Matrix entries restrict to the scheme-theoretic fibers via
A → κ(p) ⊗ A. Reducedness of the source suffices, and the identity on
dual numbers gives a counterexample without reducedness, already in rank one. -/
theorem main :
    (∀ (B A : Type) [CommRing B] [CommRing A] [Algebra B A] [IsReduced A]
      (m n : ℕ) (M : Matrix (Fin m) (Fin n) A),
      (∀ (p : PrimeSpectrum B),
        M.map (includeRight : A →ₐ[B] p.asIdeal.Fiber A) = 0) → M = 0) ∧
    (∃ a : DualNumber ℚ, a ≠ 0 ∧
      ∀ p : PrimeSpectrum (DualNumber ℚ),
        (includeRight : DualNumber ℚ →ₐ[DualNumber ℚ] p.asIdeal.Fiber (DualNumber ℚ)) a = 0) := by
  sorry

end OMA.S_mo_139028
