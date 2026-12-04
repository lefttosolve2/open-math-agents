import OMAStatements.S_arxiv_2203_05404
namespace OMA.X_arxiv_2203_05404
open Matrix

variable {r : ℕ}

theorem tr_eq {x : Matrix (Fin r) (Fin r) ℝ} (hx : x.PosDef) : xᵀ = x := by
  have := hx.1
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  exact this

theorem unit_of {x y : Matrix (Fin r) (Fin r) ℝ} (hx : x.PosDef) (hy : y.PosDef) {a : ℝ} (ha : 0 ≤ a) :
    IsUnit (1 + a • (x * y)) := by
  rw [← mulVec_injective_iff_isUnit]
  intro w1 w2 h12
  rw [← sub_eq_zero]
  set w := w1 - w2 with hwdef
  have hw : (1 + a • (x * y)) *ᵥ w = 0 := by rw [hwdef, mulVec_sub, h12, sub_self]
  by_contra hne
  have h1 : w + a • (x *ᵥ (y *ᵥ w)) = 0 := by
    rw [add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec] at hw
    exact hw
  have hpos : 0 < w ⬝ᵥ (y *ᵥ w) := by
    have := (posDef_iff_dotProduct_mulVec.mp hy).2 hne
    simpa using this
  have hnn : 0 ≤ (y *ᵥ w) ⬝ᵥ (x *ᵥ (y *ᵥ w)) := by
    have := (posDef_iff_dotProduct_mulVec.mp hx).1
    exact hx.posSemidef.dotProduct_mulVec_nonneg (y *ᵥ w) |>.trans_eq' (by simp)
  have hw' : w = -(a • (x *ᵥ (y *ᵥ w))) := eq_neg_of_add_eq_zero_left h1
  have : w ⬝ᵥ (y *ᵥ w) = -a * ((y *ᵥ w) ⬝ᵥ (x *ᵥ (y *ᵥ w))) := by
    rw [dotProduct_comm]
    have e := congrArg (fun z => (y *ᵥ w) ⬝ᵥ z) hw'
    rw [e, dotProduct_neg, dotProduct_smul, smul_eq_mul]; ring
  have : -a * ((y *ᵥ w) ⬝ᵥ (x *ᵥ (y *ᵥ w))) ≤ 0 := by
    have := mul_nonneg ha hnn; linarith
  linarith

theorem comm_of (P : Matrix (Fin r) (Fin r) ℝ) (a b : ℝ) :
    (1 + a • P) * (1 + b • P) = (1 + b • P) * (1 + a • P) := by
  have hP : Commute (a • P) (b • P) := ((Commute.refl P).smul_left a).smul_right b
  exact ((Commute.one_left (1 + b • P)).add_left ((Commute.one_right (a • P)).add_right hP)).eq

theorem inv_comm {A B : Matrix (Fin r) (Fin r) ℝ} (hA : IsUnit A.det) (h : A * B = B * A) :
    A⁻¹ * B = B * A⁻¹ := by
  calc A⁻¹ * B = A⁻¹ * B * (A * A⁻¹) := by rw [mul_nonsing_inv A hA, mul_one]
    _ = A⁻¹ * (B * A) * A⁻¹ := by simp only [mul_assoc]
    _ = A⁻¹ * (A * B) * A⁻¹ := by rw [h]
    _ = B * A⁻¹ := by rw [← mul_assoc, nonsing_inv_mul A hA, one_mul]

theorem expand (x y : Matrix (Fin r) (Fin r) ℝ) (a b : ℝ) :
    (1 + a • (y * x)) * y * (1 + b • (x * y)) =
      y + (a + b) • (y * x * y) + (a * b) • (y * x * y * x * y) := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    add_smul, mul_assoc]
  rw [smul_add, smul_smul, mul_comm b a]; abel

theorem pd (x y : Matrix (Fin r) (Fin r) ℝ) (hx : x.PosDef) (hy : y.PosDef) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (y * (1 + a • (x * y))⁻¹ * (1 + b • (x * y))).PosDef := by
  set A := 1 + a • (x * y) with hAdef
  set B := 1 + b • (x * y) with hBdef
  have hAu : IsUnit A.det := (isUnit_iff_isUnit_det A).mp (unit_of hx hy ha)
  have hxh : xᴴ = x := hx.1
  have hyh : yᴴ = y := hy.1
  have hAH : Aᴴ = 1 + a • (y * x) := by
    rw [hAdef, conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, hxh, hyh]
    simp
  have hM : Aᴴ * y * B = y + (a + b) • (yᴴ * x * y) + (a * b) • ((x * y)ᴴ * y * (x * y)) := by
    rw [hAH, hBdef, expand, conjTranspose_mul, hxh, hyh]
    simp only [mul_assoc]
  have hMpd : (Aᴴ * y * B).PosDef := by
    rw [hM]
    refine (hy.add_posSemidef ?_).add_posSemidef ?_
    · exact (hx.posSemidef.conjTranspose_mul_mul_same y).smul (by positivity)
    · exact (hy.posSemidef.conjTranspose_mul_mul_same (x * y)).smul (mul_nonneg ha hb)
  have hinj : Function.Injective (A⁻¹).mulVec := by
    rw [mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det]
    exact isUnit_nonsing_inv_det A hAu
  have hu : y * A⁻¹ * B = (A⁻¹)ᴴ * (Aᴴ * y * B) * A⁻¹ := by
    have h1 : (A⁻¹)ᴴ * Aᴴ = 1 := by
      rw [← conjTranspose_mul, mul_nonsing_inv A hAu, conjTranspose_one]
    have h2 : A⁻¹ * B = B * A⁻¹ := inv_comm hAu (comm_of _ a b)
    calc y * A⁻¹ * B = y * (A⁻¹ * B) := mul_assoc _ _ _
      _ = (A⁻¹)ᴴ * Aᴴ * y * (B * A⁻¹) := by rw [h1, one_mul, h2]
      _ = (A⁻¹)ᴴ * (Aᴴ * y * B) * A⁻¹ := by simp only [mul_assoc]
  rw [hu]
  exact hMpd.conjTranspose_mul_mul_same hinj

theorem push (P Q : Matrix (Fin r) (Fin r) ℝ) (c : ℝ) :
    (1 + c • (P * Q)) * P = P * (1 + c • (Q * P)) := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc]

theorem involution (x y : Matrix (Fin r) (Fin r) ℝ) (hx : x.PosDef) (hy : y.PosDef) {α β : ℝ}
    (ha : 0 ≤ α) (hb : 0 ≤ β) :
    OMA.S_arxiv_2203_05404.F r α β (OMA.S_arxiv_2203_05404.F r α β x y).1
      (OMA.S_arxiv_2203_05404.F r α β x y).2 = (x, y) := by
  unfold OMA.S_arxiv_2203_05404.F
  set A := 1 + α • (x * y) with hAdef
  set B := 1 + β • (x * y) with hBdef
  set C := 1 + β • (y * x) with hCdef
  set D := 1 + α • (y * x) with hDdef
  have hA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp (unit_of hx hy ha)
  have hB : IsUnit B.det := (isUnit_iff_isUnit_det B).mp (unit_of hx hy hb)
  have hC : IsUnit C.det := (isUnit_iff_isUnit_det C).mp (unit_of hy hx hb)
  have hD : IsUnit D.det := (isUnit_iff_isUnit_det D).mp (unit_of hy hx ha)
  have e1 : B * x = x * C := push x y β
  have e2 : x * D = A * x := (push x y α).symm
  have e3 : D * y = y * A := push y x α
  have e4 : y * B = C * y := (push y x β).symm
  have huv : y * A⁻¹ * B * (x * C⁻¹ * D) = y * x := by
    calc y * A⁻¹ * B * (x * C⁻¹ * D) = y * A⁻¹ * (B * x) * C⁻¹ * D := by simp only [mul_assoc]
      _ = y * A⁻¹ * x * (C * C⁻¹) * D := by rw [e1]; simp only [mul_assoc]
      _ = y * A⁻¹ * (x * D) := by rw [mul_nonsing_inv C hC, mul_one]; simp only [mul_assoc]
      _ = y * (A⁻¹ * A) * x := by rw [e2]; simp only [mul_assoc]
      _ = y * x := by rw [nonsing_inv_mul A hA, mul_one]
  have hvu : x * C⁻¹ * D * (y * A⁻¹ * B) = x * y := by
    calc x * C⁻¹ * D * (y * A⁻¹ * B) = x * C⁻¹ * (D * y) * A⁻¹ * B := by simp only [mul_assoc]
      _ = x * C⁻¹ * y * (A * A⁻¹) * B := by rw [e3]; simp only [mul_assoc]
      _ = x * C⁻¹ * (y * B) := by rw [mul_nonsing_inv A hA, mul_one]; simp only [mul_assoc]
      _ = x * (C⁻¹ * C) * y := by rw [e4]; simp only [mul_assoc]
      _ = x * y := by rw [nonsing_inv_mul C hC, mul_one]
  rw [huv, hvu]
  ext1
  · show x * C⁻¹ * D * D⁻¹ * C = x
    rw [mul_assoc (x * C⁻¹) D, mul_nonsing_inv D hD, mul_one, mul_assoc, nonsing_inv_mul C hC, mul_one]
  · show y * A⁻¹ * B * B⁻¹ * A = y
    rw [mul_assoc (y * A⁻¹) B, mul_nonsing_inv B hB, mul_one, mul_assoc, nonsing_inv_mul A hA, mul_one]

end OMA.X_arxiv_2203_05404

open OMA.X_arxiv_2203_05404 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05404.main := by
  intro r α β hα hβ _ x y hx hy
  exact ⟨pd x y hx hy hα.le hβ.le, pd y x hy hx hβ.le hα.le, involution x y hx hy hα.le hβ.le⟩
