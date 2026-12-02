import OMAStatements.S_arxiv_2203_05404
import Mathlib

/-!
The map `F(x, y) = (y (1 + α x y)⁻¹ (1 + β x y), x (1 + β y x)⁻¹ (1 + α y x))` of
arXiv:2203.05404 preserves positive definiteness and is an involution.

Write `A = 1 + α x y`, `B = 1 + β x y`, `A' = 1 + α y x`, `B' = 1 + β y x`; all four are invertible
because `1 + c x y = (y⁻¹ + c x) y` (`isUnit_det_aux`), and `y A = A' y`, `B x = x B'`
(`push_left`).

* Positivity (`G_posDef`): `y A⁻¹ B = (y⁻¹ + α x)⁻¹ + β (y⁻¹ x⁻¹ y⁻¹ + α y⁻¹)⁻¹`, a sum of positive
  definite matrices. The second component is the same expression with `x`, `y` and `α`, `β`
  exchanged.
* Involution: with `u = y A⁻¹ B` and `v = x B'⁻¹ A'` one gets `u v = y x` and `v u = x y`, hence
  `v (1 + α u v)⁻¹ (1 + β u v) = x B'⁻¹ A' A'⁻¹ B' = x` and
  `u (1 + β v u)⁻¹ (1 + α v u) = y A⁻¹ B B⁻¹ A = y`.

The hypothesis `α ≠ β` is not used.
-/

namespace AX220305404

open Matrix

/-- `y * (1 + c • (x * y)) = (1 + c • (y * x)) * y`. -/
theorem push_left {r : ℕ} (x y : Matrix (Fin r) (Fin r) ℝ) (c : ℝ) :
    y * (1 + c • (x * y)) = (1 + c • (y * x)) * y := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc]

/-- `1 + c • (x * y)` is invertible for positive definite `x`, `y` and `c > 0`. -/
theorem isUnit_det_aux {r : ℕ} (x y : Matrix (Fin r) (Fin r) ℝ) (hx : x.PosDef) (hy : y.PosDef)
    (c : ℝ) (hc : 0 < c) : IsUnit (1 + c • (x * y)).det := by
  have hyu : IsUnit y.det := (Matrix.isUnit_iff_isUnit_det _).mp hy.isUnit
  have h1 : (y⁻¹ + c • x).PosDef := hy.inv.add (hx.smul hc)
  have h2 : (1 + c • (x * y)) = (y⁻¹ + c • x) * y := by
    rw [Matrix.add_mul, Matrix.nonsing_inv_mul _ hyu, Matrix.smul_mul]
  rw [h2, Matrix.det_mul]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp h1.isUnit).mul hyu

/-- `y (1 + a x y)⁻¹ (1 + b x y)` is positive definite: it equals
`(y⁻¹ + a x)⁻¹ + b (y⁻¹ x⁻¹ y⁻¹ + a y⁻¹)⁻¹`. -/
theorem G_posDef {r : ℕ} (x y : Matrix (Fin r) (Fin r) ℝ) (hx : x.PosDef) (hy : y.PosDef)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (y * (1 + a • (x * y))⁻¹ * (1 + b • (x * y))).PosDef := by
  have hxu : IsUnit x.det := (Matrix.isUnit_iff_isUnit_det _).mp hx.isUnit
  have hyu : IsUnit y.det := (Matrix.isUnit_iff_isUnit_det _).mp hy.isUnit
  have hA := isUnit_det_aux x y hx hy a ha
  have hP : (y⁻¹ + a • x)⁻¹ = y * (1 + a • (x * y))⁻¹ := by
    apply Matrix.inv_eq_right_inv
    have h1 : (y⁻¹ + a • x) * y = 1 + a • (x * y) := by
      rw [Matrix.add_mul, Matrix.nonsing_inv_mul _ hyu, Matrix.smul_mul]
    rw [← Matrix.mul_assoc, h1, Matrix.mul_nonsing_inv _ hA]
  have hQ : (y⁻¹ * x⁻¹ * y⁻¹ + a • y⁻¹)⁻¹ = y * (1 + a • (x * y))⁻¹ * (x * y) := by
    apply Matrix.inv_eq_right_inv
    have h1 : (y⁻¹ * x⁻¹ * y⁻¹ + a • y⁻¹) * y = y⁻¹ * x⁻¹ * (1 + a • (x * y)) := by
      have e1 : (y⁻¹ * x⁻¹ * y⁻¹ + a • y⁻¹) * y = y⁻¹ * x⁻¹ + a • (1 : Matrix (Fin r) (Fin r) ℝ) := by
        rw [Matrix.add_mul, Matrix.nonsing_inv_mul_cancel_right _ _ hyu, Matrix.smul_mul,
          Matrix.nonsing_inv_mul _ hyu]
      have e2 : y⁻¹ * x⁻¹ * (1 + a • (x * y)) = y⁻¹ * x⁻¹ + a • (1 : Matrix (Fin r) (Fin r) ℝ) := by
        rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc y⁻¹ x⁻¹ (x * y),
          Matrix.nonsing_inv_mul_cancel_left _ _ hxu, Matrix.nonsing_inv_mul _ hyu]
      rw [e1, e2]
    calc (y⁻¹ * x⁻¹ * y⁻¹ + a • y⁻¹) * (y * (1 + a • (x * y))⁻¹ * (x * y))
        = ((y⁻¹ * x⁻¹ * y⁻¹ + a • y⁻¹) * y) * (1 + a • (x * y))⁻¹ * (x * y) := by
          simp only [Matrix.mul_assoc]
      _ = y⁻¹ * x⁻¹ * (x * y) := by
          rw [h1, Matrix.mul_nonsing_inv_cancel_right _ _ hA]
      _ = 1 := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hxu,
            Matrix.nonsing_inv_mul _ hyu]
  have hsplit : y * (1 + a • (x * y))⁻¹ * (1 + b • (x * y)) =
      (y⁻¹ + a • x)⁻¹ + b • (y⁻¹ * x⁻¹ * y⁻¹ + a • y⁻¹)⁻¹ := by
    rw [hP, hQ, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  rw [hsplit]
  have hinj : Function.Injective (y⁻¹).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hy.inv.isUnit
  have hC : (y⁻¹ * x⁻¹ * y⁻¹).PosDef := by
    have h := hx.inv.conjTranspose_mul_mul_same (B := y⁻¹) hinj
    rwa [hy.inv.isHermitian.eq] at h
  exact (hy.inv.add (hx.smul ha)).inv.add ((hC.add (hy.inv.smul ha)).inv.smul hb)

theorem involution {r : ℕ} (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (x y : Matrix (Fin r) (Fin r) ℝ) (hx : x.PosDef) (hy : y.PosDef) :
    OMA.S_arxiv_2203_05404.F r α β (OMA.S_arxiv_2203_05404.F r α β x y).1
      (OMA.S_arxiv_2203_05404.F r α β x y).2 = (x, y) := by
  have hA := isUnit_det_aux x y hx hy α hα
  have hB := isUnit_det_aux x y hx hy β hβ
  have hA' := isUnit_det_aux y x hy hx α hα
  have hB' := isUnit_det_aux y x hy hx β hβ
  -- u * v = y * x and v * u = x * y
  have huv : (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y))) *
      (x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x))) = y * x := by
    have e1 : ∀ Z : Matrix (Fin r) (Fin r) ℝ,
        (1 + β • (x * y)) * (x * Z) = x * ((1 + β • (y * x)) * Z) := by
      intro Z
      rw [← Matrix.mul_assoc, ← push_left y x β, Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
    rw [e1, Matrix.mul_nonsing_inv_cancel_left _ _ hB', push_left y x α,
      Matrix.nonsing_inv_mul_cancel_left _ _ hA]
  have hvu : (x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x))) *
      (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y))) = x * y := by
    have e1 : ∀ Z : Matrix (Fin r) (Fin r) ℝ,
        (1 + α • (y * x)) * (y * Z) = y * ((1 + α • (x * y)) * Z) := by
      intro Z
      rw [← Matrix.mul_assoc, ← push_left x y α, Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
    rw [e1, Matrix.mul_nonsing_inv_cancel_left _ _ hA, push_left x y β,
      Matrix.nonsing_inv_mul_cancel_left _ _ hB']
  unfold OMA.S_arxiv_2203_05404.F
  refine Prod.ext ?_ ?_
  · show (x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x))) *
        (1 + α • ((y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y))) *
          (x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x)))))⁻¹ *
        (1 + β • ((y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y))) *
          (x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x))))) = x
    rw [huv, Matrix.mul_nonsing_inv_cancel_right _ _ hA', Matrix.nonsing_inv_mul_cancel_right _ _ hB']
  · show (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y))) *
        (1 + β • ((x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x))) *
          (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y)))))⁻¹ *
        (1 + α • ((x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x))) *
          (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y))))) = y
    rw [hvu, Matrix.mul_nonsing_inv_cancel_right _ _ hB, Matrix.nonsing_inv_mul_cancel_right _ _ hA]

end AX220305404

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05404.main := by
  intro r α β hα hβ _ x y hx hy
  refine ⟨?_, ?_, AX220305404.involution α β hα hβ x y hx hy⟩
  · exact AX220305404.G_posDef x y hx hy α β hα hβ
  · exact AX220305404.G_posDef y x hy hx β α hβ hα
