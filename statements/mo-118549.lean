import Mathlib
/-! # Depth for non-commutative rings
https://mathoverflow.net/questions/118549

A counterexample to Q2, using the allowed left ideals: the two nonzero Hom groups witness depth zero, but the cyclic module has a nonsplit length-one free resolution, so its projective dimension is one rather than zero as for the regular module. -/
namespace OMA.S_mo_118549
abbrev R := Matrix (Fin 2) (Fin 2) ℤ

theorem main : ∃ (I : Ideal R) (d : R →ₗ[R] R), I ≠ ⊥ ∧ I ≠ ⊤ ∧ Function.Injective d ∧
    (∃ f : (R ⧸ I) →ₗ[R] R, f ≠ 0) ∧
    (∃ g : (R ⧸ I) →ₗ[R] (R ⧸ d.range), g ≠ 0) ∧
    ¬ ∃ s : (R ⧸ d.range) →ₗ[R] R, d.range.mkQ.comp s = LinearMap.id := by sorry
end OMA.S_mo_118549
