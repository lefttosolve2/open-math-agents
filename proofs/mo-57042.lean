import OMAStatements.S_mo_57042

open OMA.S_mo_57042 Matrix Polynomial
open scoped MatrixOrder

namespace OMA.Mo57042

private abbrev RealMatrix := Matrix (Fin 15) (Fin 15) ℝ

private theorem complexVector_apply (q : SO15) (i j : Fin 15) :
    complexVector q i j = ((q : RealMatrix) i j : ℂ) := rfl

/-- A complex intertwiner yields a real one by evaluating its real and
imaginary parts at a real scalar where the determinant is nonzero. -/
private theorem realIntertwiner {G : Type} (a b : G → SO15) (T : ComplexMatrix)
    (hT : IsUnit T) (h : ∀ x, T * complexVector (a x) = complexVector (b x) * T) :
    ∃ R : RealMatrix, IsUnit R ∧
      ∀ x, R * (a x : RealMatrix) = (b x : RealMatrix) * R := by
  classical
  let P : Matrix (Fin 15) (Fin 15) ℝ[X] :=
    fun i j => C (T i j).re + C (T i j).im * X
  have atI : (eval₂RingHom Complex.ofRealHom Complex.I).mapMatrix P = T := by
    ext i j
    change eval₂ Complex.ofRealHom Complex.I (C (T i j).re + C (T i j).im * X) = T i j
    simpa only [eval₂_add, eval₂_C, eval₂_mul, eval₂_X, Complex.ofRealHom_eq_coe]
      using Complex.re_add_im (T i j)
  have hP : P.det ≠ 0 := by
    intro hzero
    have hd := (eval₂RingHom Complex.ofRealHom Complex.I).map_det P
    rw [hzero, map_zero, atI] at hd
    exact ((Matrix.isUnit_iff_isUnit_det T).mp hT).ne_zero hd.symm
  have he : ∃ r : ℝ, P.det.eval r ≠ 0 := by
    by_contra! hall
    exact hP (Polynomial.zero_of_eval_zero _ hall)
  obtain ⟨r, hr⟩ := he
  let R : RealMatrix := P.map (evalRingHom r)
  refine ⟨R, (Matrix.isUnit_iff_isUnit_det R).mpr (isUnit_iff_ne_zero.mpr ?_), ?_⟩
  · rw [show R.det = P.det.eval r from ((evalRingHom r).map_det P).symm]
    exact hr
  · have hRe (x : G) : T.map Complex.re * (a x : RealMatrix) =
        (b x : RealMatrix) * T.map Complex.re := by
      ext i j
      have eq := congrArg (fun M : ComplexMatrix => (M i j).re) (h x)
      simpa only [Matrix.mul_apply, Matrix.map_apply, complexVector_apply, Complex.re_sum,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
        using eq
    have hIm (x : G) : T.map Complex.im * (a x : RealMatrix) =
        (b x : RealMatrix) * T.map Complex.im := by
      ext i j
      have eq := congrArg (fun M : ComplexMatrix => (M i j).im) (h x)
      simpa only [Matrix.mul_apply, Matrix.map_apply, complexVector_apply, Complex.im_sum,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero,
        zero_add] using eq
    have hR : R = T.map Complex.re + r • T.map Complex.im := by
      ext i j
      change (C (T i j).re + C (T i j).im * X).eval r = (T i j).re + r * (T i j).im
      simp only [eval_add, eval_mul, eval_C, eval_X, mul_comm (T i j).im r]
    intro x
    rw [hR, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, hRe x, hIm x]

private theorem star_mul_so (A : SO15) :
    star (A : RealMatrix) * (A : RealMatrix) = 1 := A.property.1.1

private theorem mul_star_so (A : SO15) :
    (A : RealMatrix) * star (A : RealMatrix) = 1 := A.property.1.2

/-- The orthogonal factor in the polar decomposition still intertwines.
In dimension fifteen its sign can be chosen to give determinant one. -/
private theorem specialIntertwiner {G : Type} (a b : G → SO15) (T : RealMatrix)
    (hUnit : IsUnit T) (hT : ∀ x, T * (a x : RealMatrix) = (b x : RealMatrix) * T) :
    ∃ U : SO15, ∀ x, U * a x = b x * U := by
  let S := CFC.sqrt (star T * T)
  have hA : 0 ≤ star T * T := (Matrix.posSemidef_conjTranspose_mul_self T).nonneg
  have hSsq : S * S = star T * T := CFC.sqrt_mul_sqrt_self _ hA
  have hSself : star S = S := (CFC.sqrt_nonneg (star T * T)).posSemidef.isHermitian.eq
  obtain ⟨s, hs⟩ := (CFC.isUnit_sqrt_iff _ hA).mpr (hUnit.star.mul hUnit)
  change (↑s : RealMatrix) = S at hs
  have hSstar : star s = s := Units.ext (by simpa only [Units.coe_star, hs] using hSself)
  have hInvStar : star (↑s⁻¹ : RealMatrix) = ↑s⁻¹ := by
    rw [← Units.coe_star, star_inv, hSstar]
  let U : RealMatrix := T * ↑s⁻¹
  have hOrth : star U * U = 1 := by
    calc
      star U * U = star (↑s⁻¹ : RealMatrix) * (star T * T) * ↑s⁻¹ := by
        simp only [U, star_mul, mul_assoc]
      _ = 1 := by
        rw [hInvStar, ← hSsq, ← hs]
        simp only [← mul_assoc, Units.inv_mul, one_mul, Units.mul_inv]
  have hInter (x : G) : U * (a x : RealMatrix) = (b x : RealMatrix) * U := by
    let A : RealMatrix := a x
    let B : RealMatrix := b x
    have ht : T * A = B * T := hT x
    have htstar : star A * star T = star T * star B := by
      simpa only [star_mul] using congrArg star ht
    have hBack : star T * B = A * star T := by
      calc
        star T * B = A * (star A * star T) * B := by
          simp only [← mul_assoc, show A * star A = 1 from mul_star_so (a x), one_mul]
        _ = A * star T := by
          rw [htstar]
          simp only [mul_assoc, show star B * B = 1 from star_mul_so (b x), mul_one]
    have hComm : Commute (star T * T) A := by
      change (star T * T) * A = A * (star T * T)
      calc
        (star T * T) * A = (star T * B) * T := by simp only [mul_assoc, ht]
        _ = A * (star T * T) := by rw [hBack, mul_assoc]
    have hsComm : Commute (↑s : RealMatrix) A := by
      rw [hs]
      exact hComm.cfcₙ_nnreal NNReal.sqrt
    change (T * ↑s⁻¹) * A = B * (T * ↑s⁻¹)
    rw [mul_assoc, hsComm.units_inv_left.eq, ← mul_assoc, ht, mul_assoc]
  have hTranspose : Uᵀ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hOrth
  have hDet : U.det * U.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
      congrArg Matrix.det hTranspose
  have mkSO (V : RealMatrix) (ho : Vᵀ * V = 1) (hd : V.det = 1) :
      V ∈ Matrix.specialOrthogonalGroup (Fin 15) ℝ :=
    Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mpr ho, hd⟩
  rcases mul_self_eq_one_iff.mp hDet with hpos | hneg
  · exact ⟨⟨U, mkSO U hTranspose hpos⟩, fun x => Subtype.ext (hInter x)⟩
  · have hNegOrth : (-U)ᵀ * (-U) = 1 := by simpa using hTranspose
    have hNegDet : (-U).det = 1 := by
      rw [Matrix.det_neg, Fintype.card_fin, hneg]
      norm_num
    refine ⟨⟨-U, mkSO (-U) hNegOrth hNegDet⟩, fun x => Subtype.ext ?_⟩
    show -U * (a x : RealMatrix) = (b x : RealMatrix) * -U
    rw [neg_mul, mul_neg, hInter x]

end OMA.Mo57042

open OMA.Mo57042

theorem OMA.solution : type_of% @OMA.S_mo_57042.main := by
  intro G H _ _ _ _ _ _ p hp hsurj f g hf hg
  constructor
  · rintro ⟨T, ht, h⟩
    obtain ⟨R, hr, hri⟩ := realIntertwiner (fun x => p (f x)) (fun x => p (g x)) T ht h
    obtain ⟨U, hu⟩ := specialIntertwiner _ _ R hr hri
    obtain ⟨k, hk⟩ := hsurj U
    let lift : G → H := fun x => k * f x * k⁻¹
    have hlift : Continuous lift := (continuous_const.mul hf).mul continuous_const
    have hsame : p ∘ lift = p ∘ g := by
      funext x
      change p (k * f x * k⁻¹) = p (g x)
      simp only [map_mul, map_inv, hk, hu x, mul_inv_cancel_right]
    have hbase : lift 1 = g 1 := by simp [lift]
    exact ⟨k, congrFun (hp.eq_of_comp_eq hlift hg hsame 1 hbase)⟩
  · rintro ⟨k, hk⟩
    let U := p k
    have hmat : ∀ x, U * p (f x) = p (g x) * U := by
      intro x
      have hh : k * f x = g x * k := by
        rw [← hk x, inv_mul_cancel_right]
      simpa only [U, map_mul] using congrArg p hh
    have hu : IsUnit (U : RealMatrix) :=
      ⟨⟨U, star (U : RealMatrix), mul_star_so U, star_mul_so U⟩, rfl⟩
    refine ⟨complexVector U, hu.map Complex.ofRealHom.mapMatrix, ?_⟩
    intro x
    change Complex.ofRealHom.mapMatrix (U : RealMatrix) *
      Complex.ofRealHom.mapMatrix (p (f x) : RealMatrix) =
      Complex.ofRealHom.mapMatrix (p (g x) : RealMatrix) *
        Complex.ofRealHom.mapMatrix (U : RealMatrix)
    rw [← map_mul, ← map_mul]
    exact congrArg Complex.ofRealHom.mapMatrix (congrArg Subtype.val (hmat x))
