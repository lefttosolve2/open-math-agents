import OMAStatements.S_arxiv_2203_05404
import Mathlib

namespace OMA.S_arxiv_2203_05404.Aux

open Matrix

theorem mon1 {M : Type*} [Monoid M] (y x Ma Mai Mb Na Nb Nbi : M)
    (h1 : Mai * Ma = 1) (h2 : Nb * Nbi = 1) (h3 : Mb * x = x * Nb) (h4 : x * Na = Ma * x) :
    y * Mai * Mb * (x * Nbi * Na) = y * x := by
  calc y * Mai * Mb * (x * Nbi * Na) = y * Mai * (Mb * x) * Nbi * Na := by
        simp only [mul_assoc]
    _ = y * Mai * x * (Nb * Nbi) * Na := by rw [h3]; simp only [mul_assoc]
    _ = y * Mai * (x * Na) := by rw [h2]; simp only [mul_assoc, mul_one]
    _ = y * (Mai * Ma) * x := by rw [h4]; simp only [mul_assoc]
    _ = y * x := by rw [h1, mul_one]

theorem mon2 {M : Type*} [Monoid M] (x P Pi Q Qi : M) (h1 : P * Pi = 1) (h2 : Qi * Q = 1) :
    x * Qi * P * Pi * Q = x := by
  rw [mul_assoc (x * Qi) P Pi, h1, mul_one, mul_assoc, h2, mul_one]

theorem twine {r : ℕ} (c : ℝ) (x y : Matrix (Fin r) (Fin r) ℝ) :
    (1 + c • (x * y)) * x = x * (1 + c • (y * x)) := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc]

theorem unit_aux {r : ℕ} (α : ℝ) (hα : 0 < α) (x y : Matrix (Fin r) (Fin r) ℝ)
    (hx : x.PosDef) (hy : y.PosDef) : IsUnit (1 + α • (x * y)) := by
  have hxu : IsUnit x := hx.isUnit
  have hP : (x⁻¹ + α • y).PosDef := hx.inv.add (hy.smul hα)
  have h : 1 + α • (x * y) = x * (x⁻¹ + α • y) := by
    rw [Matrix.mul_add, Matrix.mul_nonsing_inv x ((Matrix.isUnit_iff_isUnit_det x).1 hxu),
      Matrix.mul_smul]
  rw [h]
  exact hxu.mul hP.isUnit

theorem pd_aux {r : ℕ} (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (x y : Matrix (Fin r) (Fin r) ℝ)
    (hx : x.PosDef) (hy : y.PosDef) :
    (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y))).PosDef := by
  have hU : IsUnit (1 + α • (x * y)) := unit_aux α hα x y hx hy
  have hdet : IsUnit (1 + α • (x * y)).det := (Matrix.isUnit_iff_isUnit_det _).1 hU
  rw [← Matrix.IsUnit.posDef_star_left_conjugate_iff hU]
  have hstar : star (1 + α • (x * y)) = 1 + α • (y * x) := by
    rw [star_eq_conjTranspose, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
      conjTranspose_mul, hx.isHermitian.eq, hy.isHermitian.eq]
    simp
  have hS : star (1 + α • (x * y)) * (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y)))
        * (1 + α • (x * y))
      = y + (α + β) • (yᴴ * x * y) + (α * β) • ((x * y)ᴴ * y * (x * y)) := by
    rw [hstar]
    calc (1 + α • (y * x)) * (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y))) * (1 + α • (x * y))
        = ((1 + α • (y * x)) * y) * (1 + α • (x * y))⁻¹ * (1 + β • (x * y))
            * (1 + α • (x * y)) := by
          simp only [Matrix.mul_assoc]
      _ = y * (1 + β • (x * y)) * (1 + α • (x * y)) := by
          rw [twine α y x, Matrix.mul_nonsing_inv_cancel_right _ _ hdet]
      _ = _ := by
          rw [conjTranspose_mul, hx.isHermitian.eq, hy.isHermitian.eq]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_add, smul_smul, add_smul]
          abel
  rw [hS]
  exact (hy.add_posSemidef ((hx.posSemidef.conjTranspose_mul_mul_same y).smul
    (add_pos hα hβ).le)).add_posSemidef
      ((hy.posSemidef.conjTranspose_mul_mul_same (x * y)).smul (mul_pos hα hβ).le)

end OMA.S_arxiv_2203_05404.Aux

open OMA.S_arxiv_2203_05404.Aux in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05404.main := by
  intro r α β hα hβ _ x y hx hy
  have hu := pd_aux α β hα hβ x y hx hy
  have hv := pd_aux β α hβ hα y x hy hx
  refine ⟨hu, hv, ?_⟩
  have dMa : IsUnit (1 + α • (x * y)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (unit_aux α hα x y hx hy)
  have dMb : IsUnit (1 + β • (x * y)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (unit_aux β hβ x y hx hy)
  have dNa : IsUnit (1 + α • (y * x)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (unit_aux α hα y x hy hx)
  have dNb : IsUnit (1 + β • (y * x)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (unit_aux β hβ y x hy hx)
  have huv : (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y)))
      * (x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x))) = y * x :=
    mon1 y x (1 + α • (x * y)) (1 + α • (x * y))⁻¹ (1 + β • (x * y)) (1 + α • (y * x))
      (1 + β • (y * x)) (1 + β • (y * x))⁻¹ (Matrix.nonsing_inv_mul _ dMa)
      (Matrix.mul_nonsing_inv _ dNb) (twine β x y) (twine α x y).symm
  have hvu : (x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x)))
      * (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y))) = x * y :=
    mon1 x y (1 + β • (y * x)) (1 + β • (y * x))⁻¹ (1 + α • (y * x)) (1 + β • (x * y))
      (1 + α • (x * y)) (1 + α • (x * y))⁻¹ (Matrix.nonsing_inv_mul _ dNb)
      (Matrix.mul_nonsing_inv _ dMa) (twine α y x) (twine β y x).symm
  simp only [OMA.S_arxiv_2203_05404.F]
  rw [huv, hvu]
  refine Prod.ext ?_ ?_
  · exact mon2 x (1 + α • (y * x)) (1 + α • (y * x))⁻¹ (1 + β • (y * x)) (1 + β • (y * x))⁻¹
      (Matrix.mul_nonsing_inv _ dNa) (Matrix.nonsing_inv_mul _ dNb)
  · exact mon2 y (1 + β • (x * y)) (1 + β • (x * y))⁻¹ (1 + α • (x * y)) (1 + α • (x * y))⁻¹
      (Matrix.mul_nonsing_inv _ dMb) (Matrix.nonsing_inv_mul _ dMa)
