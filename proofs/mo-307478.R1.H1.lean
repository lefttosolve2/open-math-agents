import OMAReductions.R_mo_307478_R1

/-!
The change (X,Y) ↦ (A X,A²Y/2) identifies the affine equations on both
sides. Its inverse is (u,v) ↦ (u/A,2v/A²). The smooth Weierstrass model
completes the equation at infinity and supplies the projective group law.
Credit: @manolosake
-/

open Polynomial OMA.S_mo_307478

private theorem twist_discriminant (A : ℂ[X]) (a b : ℂ) :
    (curve A a b).Δ = -(RatFunc.C (a ^ 3 + 27 * b ^ 2)) * radicand A ^ 6 := by
  norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, map_ofNat] <;> ring

private theorem change_bijective (A : ℂ[X]) (hA : radicand A ≠ 0) :
    Function.Bijective (toWeierstrass A) := by
  let inv : K × K → K × K := fun P ↦ (P.1 / radicand A, 2 * P.2 / radicand A ^ 2)
  have left : Function.LeftInverse inv (toWeierstrass A) := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> dsimp [inv, toWeierstrass] <;> field_simp [hA]
  have right : Function.RightInverse inv (toWeierstrass A) := by
    rintro ⟨u,v⟩
    apply Prod.ext <;> dsimp [inv, toWeierstrass] <;> field_simp [hA]
  exact ⟨left.injective, right.surjective⟩

private theorem change_equation (A : ℂ[X]) (a b : ℂ) (hA : radicand A ≠ 0) (x y : K) :
    twistEquation A a b x y ↔ (curve A a b).toAffine.Equation
      (toWeierstrass A (x,y)).1 (toWeierstrass A (x,y)).2 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [twistEquation, toWeierstrass, curve]
  simp only [zero_mul, add_zero]
  constructor
  · intro heq
    linear_combination (radicand A ^ 3 / 4) * heq
  · intro heq
    apply mul_left_cancel₀ (pow_ne_zero 3 hA)
    linear_combination 4 * heq

theorem OMA.solution : OMA.R_mo_307478_R1.H1 := by
  intro A a b hA hdisc
  have hD : radicand A ≠ 0 := RatFunc.algebraMap_ne_zero hA
  refine ⟨?_, change_bijective A hD, change_equation A a b hD⟩
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, twist_discriminant]
  exact mul_ne_zero (neg_ne_zero.mpr ((map_ne_zero (RatFunc.C : ℂ →+* K)).mpr hdisc))
    (pow_ne_zero _ hD)
