import OMAStatements.S_arxiv_2610_22629
import Mathlib

-- Problem arxiv-2610.22629: over a field of characteristic not 2, a bilinear bracket on a unital
-- commutative algebra is a transposed Poisson bracket iff it is x D(y) - y D(x) for a unique
-- derivation D.
-- Credit: @JeremyDevs
--
-- Proof. Put D(y) = [1,y]. The transposed rule with x = 1 gives [z,y] = 2 z D(y) - D(z y);
-- antisymmetry then forces 2 D(z y) = 2 (z D(y) + y D(z)), so D is a derivation and
-- [z,y] = z D(y) - y D(z). Conversely such a bracket is alternating, satisfies the transposed
-- rule and the Jacobi identity by direct expansion. Uniqueness: D(y) = [1,y] since D(1) = 0.

namespace OMA.P2610_22629

open OMA.S_arxiv_2610_22629

lemma uniq {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (br : A →ₗ[K] A →ₗ[K] A) (D : Derivation K A A)
    (hD : ∀ x y : A, br x y = x * D y - y * D x) (y : A) : D y = br 1 y := by
  rw [hD, Derivation.map_one_eq_zero]
  ring

end OMA.P2610_22629

open OMA.S_arxiv_2610_22629 OMA.P2610_22629 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22629.main := by
  intro K A _ _ _ h2 br
  constructor
  · rintro ⟨halt, -, htr⟩
    have hanti : ∀ a b : A, br a b = - br b a := by
      intro a b
      have h := halt (a + b)
      simp only [map_add, LinearMap.add_apply, halt a, halt b, zero_add, add_zero] at h
      linear_combination h
    have hz : ∀ z y : A, br z y = 2 * (z * br 1 y) - br 1 (z * y) := by
      intro z y
      have h := htr 1 y z
      rw [mul_one] at h
      rw [h]
      ring
    have hinv : (algebraMap K A (2 : K)⁻¹) * 2 = 1 := by
      rw [← map_ofNat (algebraMap K A) 2, ← map_mul, inv_mul_cancel₀ h2, map_one]
    have hleib : ∀ a b : A, br 1 (a * b) = a * br 1 b + b * br 1 a := by
      intro a b
      have h1 := hz a b
      have h2' := hz b a
      have h3 := hanti a b
      have e2 : (2 : A) * br 1 (a * b) = 2 * (a * br 1 b + b * br 1 a) := by
        rw [mul_comm b a] at h2'
        linear_combination h1 + h2' - h3
      have := congrArg (fun t => algebraMap K A (2 : K)⁻¹ * t) e2
      simp only [← mul_assoc, hinv, one_mul] at this
      exact this
    let D : Derivation K A A :=
      Derivation.mk' (br 1) (fun a b => by
        rw [smul_eq_mul, smul_eq_mul]
        exact hleib a b)
    have hDf : ∀ x y : A, br x y = x * D y - y * D x := by
      intro x y
      show br x y = x * br 1 y - y * br 1 x
      rw [hz x y, hleib x y]
      ring
    refine ⟨D, hDf, ?_⟩
    intro D' hD'
    ext y
    rw [uniq br D' hD' y, uniq br D hDf y]
  · rintro ⟨D, hD, -⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [hD]
      ring
    · intro x y z
      simp only [hD, map_sub, Derivation.leibniz, smul_eq_mul]
      ring
    · intro x y z
      simp only [hD, Derivation.leibniz, smul_eq_mul]
      ring
