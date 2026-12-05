import OMAStatements.S_arxiv_2203_05404

open OMA.S_arxiv_2203_05404

namespace OMA.P_arxiv_2203_05404

variable {r : ℕ}

/-- 1 + c x y = (y⁻¹ + c x) y. -/
lemma fac {x y : Matrix (Fin r) (Fin r) ℝ} (hy : y.PosDef) (c : ℝ) :
    1 + c • (x * y) = (y⁻¹ + c • x) * y := by
  rw [add_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det y).mp hy.isUnit),
    smul_mul_assoc]

lemma unit1 {x y : Matrix (Fin r) (Fin r) ℝ} (hx : x.PosDef) (hy : y.PosDef) {c : ℝ}
    (hc : 0 < c) : IsUnit (1 + c • (x * y)) := by
  rw [fac hy c]
  exact (hy.inv.add (hx.smul hc)).isUnit.mul hy.isUnit

/-- y (1 + a x y)⁻¹ (1 + b x y) = M⁻¹ (1 + b x y), with M = y⁻¹ + a x. -/
lemma formA {x y : Matrix (Fin r) (Fin r) ℝ} (hy : y.PosDef) (a b : ℝ) :
    y * (1 + a • (x * y))⁻¹ * (1 + b • (x * y)) = (y⁻¹ + a • x)⁻¹ * (1 + b • (x * y)) := by
  rw [fac hy a, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det y).mp hy.isUnit), Matrix.one_mul]

lemma pd {x y : Matrix (Fin r) (Fin r) ℝ} (hx : x.PosDef) (hy : y.PosDef) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    (y * (1 + a • (x * y))⁻¹ * (1 + b • (x * y))).PosDef := by
  set M := y⁻¹ + a • x with hM
  have hMpd : M.PosDef := hy.inv.add (hx.smul ha)
  have hMu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hMpd.isUnit
  set P := y⁻¹ + (a + b) • x + (a * b) • (x * y * x) with hP
  have hPpd : P.PosDef := by
    refine (hy.inv.add (hx.smul (add_pos ha hb))).add_posSemidef ?_
    refine Matrix.PosSemidef.smul ?_ (mul_pos ha hb).le
    have := hy.posSemidef.mul_mul_conjTranspose_same x
    rwa [hx.isHermitian.eq] at this
  have key : (1 + b • (x * y)) * M = P := by
    rw [hM, hP]
    simp only [add_mul, mul_add, one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det y).mp hy.isUnit),
      Matrix.mul_one, add_smul]
    abel
  have e : y * (1 + a • (x * y))⁻¹ * (1 + b • (x * y)) = (M⁻¹).conjTranspose * P * M⁻¹ := by
    rw [formA hy a b, ← key, hMpd.inv.isHermitian.eq, Matrix.mul_assoc M⁻¹, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hMu, Matrix.mul_one]
  rw [e]
  apply hPpd.conjTranspose_mul_mul_same
  exact Matrix.mulVec_injective_iff_isUnit.mpr hMpd.inv.isUnit

lemma fac2 {x y : Matrix (Fin r) (Fin r) ℝ} (hx : x.PosDef) (c : ℝ) :
    1 + c • (x * y) = x * (x⁻¹ + c • y) := by
  rw [mul_add, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det x).mp hx.isUnit),
    Matrix.mul_smul]

end OMA.P_arxiv_2203_05404

open OMA.P_arxiv_2203_05404 in
/-- Both components are congruences M⁻¹ P M⁻¹ of a positive definite P, and u v = y x,
v u = x y (the identity uv = yx of the paper), which makes F ∘ F the identity. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05404.main := by
  intro r α β hα hβ _ x y hx hy
  have hu : (F r α β x y).1.PosDef := pd hx hy hα hβ
  have hv : (F r α β x y).2.PosDef := pd hy hx hβ hα
  refine ⟨hu, hv, ?_⟩
  have hxu := (Matrix.isUnit_iff_isUnit_det x).mp hx.isUnit
  have hyu := (Matrix.isUnit_iff_isUnit_det y).mp hy.isUnit
  set M := y⁻¹ + α • x with hM
  set Q := x⁻¹ + β • y with hQ
  have hMu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (hy.inv.add (hx.smul hα)).isUnit
  have hQu : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp (hx.inv.add (hy.smul hβ)).isUnit
  have eu : (F r α β x y).1 = M⁻¹ * (x * Q) := by
    show y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y)) = _
    rw [formA hy α β, fac2 hx β]
  have ev : (F r α β x y).2 = Q⁻¹ * (y * M) := by
    show x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x)) = _
    rw [formA hx β α, fac2 hy α]
  have c1 : x * y * M = M * (y * x) := by
    rw [hM]
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hyu, Matrix.nonsing_inv_mul_cancel_left _ _ hyu, Matrix.mul_one]
  have c2 : y * x * Q = Q * (x * y) := by
    rw [hQ]
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hxu, Matrix.nonsing_inv_mul_cancel_left _ _ hxu, Matrix.mul_one]
  have huv : (F r α β x y).1 * (F r α β x y).2 = y * x := by
    rw [eu, ev]
    calc M⁻¹ * (x * Q) * (Q⁻¹ * (y * M)) = M⁻¹ * (x * (Q * Q⁻¹) * y * M) := by
          simp only [Matrix.mul_assoc]
      _ = M⁻¹ * (M * (y * x)) := by
          rw [Matrix.mul_nonsing_inv _ hQu, Matrix.mul_one, c1]
      _ = y * x := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMu, Matrix.one_mul]
  have hvu : (F r α β x y).2 * (F r α β x y).1 = x * y := by
    rw [eu, ev]
    calc Q⁻¹ * (y * M) * (M⁻¹ * (x * Q)) = Q⁻¹ * (y * (M * M⁻¹) * x * Q) := by
          simp only [Matrix.mul_assoc]
      _ = Q⁻¹ * (Q * (x * y)) := by
          rw [Matrix.mul_nonsing_inv _ hMu, Matrix.mul_one, c2]
      _ = x * y := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQu, Matrix.one_mul]
  have hA := (Matrix.isUnit_iff_isUnit_det _).mp (unit1 hy hx hβ)
  have hB := (Matrix.isUnit_iff_isUnit_det _).mp (unit1 hy hx hα)
  have hC := (Matrix.isUnit_iff_isUnit_det _).mp (unit1 hx hy hα)
  have hD := (Matrix.isUnit_iff_isUnit_det _).mp (unit1 hx hy hβ)
  show (_, _) = (x, y)
  rw [huv, hvu]
  simp only [F, Prod.mk.injEq]
  constructor
  · simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hB,
      Matrix.nonsing_inv_mul _ hA, Matrix.mul_one]
  · simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hD,
      Matrix.nonsing_inv_mul _ hC, Matrix.mul_one]
