import Mathlib

/-!
# Permutations of points in the projective plane

Source: https://mathoverflow.net/questions/282050

Seven general points are represented by ordered configurations on a nonempty
principal Zariski open subset of the dense affine chart of `(ℙ²_ℂ)^7`.
Every complex algebraic automorphism of `ℙ²` is induced by an invertible
complex linear map, and the conclusion is identity on the whole projective plane.
Ben McKay's answer (https://mathoverflow.net/a/282051) gives the
pointwise rigidity step for a projective quadrilateral.
-/
namespace OMA.S_mo_282050

abbrev Coordinates := Fin 3 → ℂ

abbrev Plane := Projectivization ℂ Coordinates

/-- The affine chart sends `(x, y)` to the point `[1 : x : y]`. -/
noncomputable def affinePoint (p : Fin 2 → ℂ) : Plane :=
  Projectivization.mk ℂ ![1, p 0, p 1] (by
    intro h
    have hz := congrFun h 0
    simp at hz)

/-- An invertible complex linear map induces an automorphism of the projective plane. -/
noncomputable def projectiveMap (f : Coordinates ≃ₗ[ℂ] Coordinates) : Plane → Plane :=
  Projectivization.map f.toLinearMap f.injective

theorem main :
    ∃ G : MvPolynomial (Fin 7 × Fin 2) ℂ,
      (∃ p : Fin 7 → Fin 2 → ℂ, MvPolynomial.eval (fun ij => p ij.1 ij.2) G ≠ 0) ∧
      ∀ p : Fin 7 → Fin 2 → ℂ, MvPolynomial.eval (fun ij => p ij.1 ij.2) G ≠ 0 →
        Function.Injective (fun i => affinePoint (p i)) ∧
        ∀ (f : Coordinates ≃ₗ[ℂ] Coordinates) (σ : Equiv.Perm (Fin 7)),
          (∀ i, projectiveMap f (affinePoint (p i)) = affinePoint (p (σ i))) →
            projectiveMap f = id := by
  sorry

end OMA.S_mo_282050
