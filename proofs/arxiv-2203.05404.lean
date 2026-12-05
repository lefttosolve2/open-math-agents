import OMAStatements.S_arxiv_2203_05404

namespace OMA.Aux
open Matrix

variable {r : ℕ}

abbrev M (r : ℕ) := Matrix (Fin r) (Fin r) ℝ

lemma detU {A : M r} (h : A.PosDef) : IsUnit A.det :=
  (Matrix.isUnit_iff_isUnit_det A).1 h.isUnit

lemma fac (x y : M r) (hy : y.PosDef) (a : ℝ) :
    1 + a • (x * y) = (y⁻¹ + a • x) * y := by
  rw [add_mul, Matrix.nonsing_inv_mul _ (detU hy), smul_mul_assoc]

lemma unitP (x y : M r) (hx : x.PosDef) (hy : y.PosDef) (a : ℝ) (ha : 0 < a) :
    IsUnit (1 + a • (x * y)).det := by
  rw [fac x y hy, Matrix.det_mul]
  exact (detU (hy.inv.add (hx.smul ha))).mul (detU hy)

lemma key (x y : M r) (hx : x.PosDef) (hy : y.PosDef) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (y * (1 + a • (x * y))⁻¹ * (1 + b • (x * y))).PosDef := by
  have hA : (y⁻¹ + a • x).PosDef := hy.inv.add (hx.smul ha)
  have hB : (y⁻¹ + b • x).PosDef := hy.inv.add (hx.smul hb)
  set A := y⁻¹ + a • x with hAdef
  set B := y⁻¹ + b • x with hBdef
  have hyu := detU hy
  have hAu := detU hA
  have hBu := detU hB
  have hu : y * (1 + a • (x * y))⁻¹ * (1 + b • (x * y)) = A⁻¹ * B * y := by
    rw [fac x y hy a, fac x y hy b, Matrix.mul_inv_rev, ← mul_assoc y,
      Matrix.mul_nonsing_inv _ hyu, one_mul, mul_assoc]
  rw [hu]
  rcases le_or_gt b a with hab | hab
  · have hBe : B = (b/a) • A + (1 - b/a) • y⁻¹ := by
      rw [hAdef, hBdef, smul_add, smul_smul, div_mul_cancel₀ _ ha.ne']
      module
    have : A⁻¹ * B * y = (b/a) • y + (1 - b/a) • A⁻¹ := by
      rw [hBe, mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.nonsing_inv_mul _ hAu, one_mul, mul_assoc,
        Matrix.nonsing_inv_mul _ hyu, mul_one]
    rw [this]
    refine (hy.smul (div_pos hb ha)).add_posSemidef (hA.inv.posSemidef.smul ?_)
    rw [sub_nonneg, div_le_one ha]; exact hab
  · set W := a • y⁻¹ + (b - a) • (y⁻¹ * B⁻¹ * y⁻¹) with hW
    have hWp : W.PosDef := by
      refine (hy.inv.smul ha).add_posSemidef (PosSemidef.smul ?_ (by linarith))
      have := hB.inv.posSemidef.conjTranspose_mul_mul_same y⁻¹
      rwa [hy.inv.isHermitian.eq] at this
    have hWu := detU hWp
    have hrel : a • B + (b - a) • y⁻¹ = b • A := by
      rw [hAdef, hBdef]; module
    have hUW : A⁻¹ * B * y * W = b • (1 : M r) := by
      rw [hW, mul_add, Matrix.mul_smul, Matrix.mul_smul]
      have e1 : A⁻¹ * B * y * y⁻¹ = A⁻¹ * B := by
        rw [mul_assoc, Matrix.mul_nonsing_inv _ hyu, mul_one]
      have e2 : A⁻¹ * B * y * (y⁻¹ * B⁻¹ * y⁻¹) = A⁻¹ * y⁻¹ := by
        rw [mul_assoc, mul_assoc, ← mul_assoc y, ← mul_assoc y, Matrix.mul_nonsing_inv _ hyu,
          one_mul, ← mul_assoc B, Matrix.mul_nonsing_inv _ hBu, one_mul]
      rw [e1, e2, ← Matrix.mul_smul, ← Matrix.mul_smul, ← mul_add, hrel, Matrix.mul_smul,
        Matrix.nonsing_inv_mul _ hAu]
    have : A⁻¹ * B * y = b • W⁻¹ := by
      calc A⁻¹ * B * y = A⁻¹ * B * y * W * W⁻¹ := by
            rw [mul_assoc (A⁻¹ * B * y), Matrix.mul_nonsing_inv _ hWu, mul_one]
        _ = b • W⁻¹ := by rw [hUW, Matrix.smul_mul, one_mul]
    rw [this]
    exact hWp.inv.smul hb

end OMA.Aux

open OMA.Aux in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05404.main := by
  intro r α β hα hβ _ x y hx hy
  have hu := key x y hx hy α β hα hβ
  have hv := key y x hy hx β α hβ hα
  refine ⟨hu, hv, ?_⟩
  simp only [OMA.S_arxiv_2203_05404.F]
  set P := 1 + α • (x * y)
  set Q := 1 + β • (x * y)
  set R := 1 + β • (y * x)
  set S := 1 + α • (y * x)
  have hP := unitP x y hx hy α hα
  have hQ := unitP x y hx hy β hβ
  have hR := unitP y x hy hx β hβ
  have hS := unitP y x hy hx α hα
  have hQx : Q * x = x * R := by
    simp only [Q, R, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
  have hSx : x * S = P * x := by
    simp only [P, S, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
  have hSy : S * y = y * P := by
    simp only [P, S, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
  have hyQ : y * Q = R * y := by
    simp only [Q, R, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
  have huv : y * P⁻¹ * Q * (x * R⁻¹ * S) = y * x := by
    calc y * P⁻¹ * Q * (x * R⁻¹ * S) = y * P⁻¹ * ((Q * x) * R⁻¹) * S := by simp only [mul_assoc]
      _ = y * P⁻¹ * (x * S) := by
        rw [hQx, mul_assoc x, Matrix.mul_nonsing_inv _ hR, mul_one, mul_assoc]
      _ = y * x := by rw [hSx, ← mul_assoc, mul_assoc y, Matrix.nonsing_inv_mul _ hP, mul_one]
  have hvu : x * R⁻¹ * S * (y * P⁻¹ * Q) = x * y := by
    calc x * R⁻¹ * S * (y * P⁻¹ * Q) = x * R⁻¹ * ((S * y) * P⁻¹) * Q := by simp only [mul_assoc]
      _ = x * R⁻¹ * (y * Q) := by
        rw [hSy, mul_assoc y, Matrix.mul_nonsing_inv _ hP, mul_one, mul_assoc]
      _ = x * y := by rw [hyQ, ← mul_assoc, mul_assoc x, Matrix.nonsing_inv_mul _ hR, mul_one]
  rw [huv, hvu]
  change (x * R⁻¹ * S * S⁻¹ * R, y * P⁻¹ * Q * Q⁻¹ * P) = (x, y)
  have e1 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hS
  have e2 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hR
  have e3 : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv _ hQ
  have e4 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ hP
  rw [mul_assoc (x * R⁻¹) S S⁻¹, e1, mul_one, mul_assoc x, e2, mul_one,
    mul_assoc (y * P⁻¹) Q Q⁻¹, e3, mul_one, mul_assoc y, e4, mul_one]
