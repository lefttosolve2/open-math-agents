import OMAStatements.S_arxiv_2405_00947

/-!
The two registered gradient formulas, including zero dimensions and signed weights.
Source: Amit Kumer Podder, Tomonori Sadamoto, Aranya Chakrabortty, Co-Optimization of EV Charging Control and Incentivization for Enhanced Power System Stability, AppendixB equations48/49, https://arxiv.org/abs/2405.00947, https://doi.org/10.48550/arXiv.2405.00947. The primary institutional publication record identifies the refereed IEEE Transactions on Control Systems Technology34(1)(2026)203-214; journal DOI was not separately verified.
The formulas are credited. The generic affine quadratic derivative and all Lean
are authored here; no external target proof code or merged proof is reused.
This is not a proof of power-system stability or controller convergence.
-/

namespace OwnGradients
open OMA.S_arxiv_2405_00947 InnerProductSpace
open scoped RealInnerProductSpace Matrix

lemma affine_gradient {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (A : E →ₗ[ℝ] F) (L : F →ₗ[ℝ] F)
    (hL : L.IsSymmetric) (b : F) (x : E) :
    HasGradientAt (fun y => ⟪b+A y,L (b+A y)⟫_ℝ)
      ((2 : ℝ) • A.adjoint (L (b+A x))) x := by
  let Ac := A.toContinuousLinearMap
  let Lc := L.toContinuousLinearMap
  have hf : HasFDerivAt (fun y => b+A y) Ac x := by
    convert! (hasFDerivAt_const b x).add (Ac.hasFDerivAt (x:=x)) using 1 <;> first | rfl | simp
  have hg : HasFDerivAt (fun y => L (b+A y)) (Lc.comp Ac) x :=
    Lc.hasFDerivAt.comp x hf
  have heq : toDual ℝ E ((2 : ℝ) • A.adjoint (L (b+A x))) =
      (fderivInnerCLM ℝ (b+A x,L (b+A x))).comp (Ac.prod (Lc.comp Ac)) := by
    ext v
    change ⟪(2 : ℝ) • A.adjoint (L (b+A x)),v⟫_ℝ =
      ⟪b+A x,L (A v)⟫_ℝ+⟪A v,L (b+A x)⟫_ℝ
    rw [real_inner_smul_left,LinearMap.adjoint_inner_left]
    have hsym := hL (b+A x) (A v)
    have hcomm := real_inner_comm (A v) (L (b+A x))
    linarith
  apply hasGradientAt_iff_hasFDerivAt.mpr
  rw [heq]
  exact hf.inner ℝ hg

lemma own_root : type_of% @OMA.S_arxiv_2405_00947.main := by
  intro m n L B₁ B₂ β demand current hL
  have hs : L.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hL.isHermitian
  have ha : B₂.toEuclideanLin.adjoint=B₂ᵀ.toEuclideanLin := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint B₂).symm
  constructor
  · change HasGradientAt
      (fun y => ⟪B₁+B₂.toEuclideanLin y,L.toEuclideanLin (B₁+B₂.toEuclideanLin y)⟫_ℝ)
      ((2 : ℝ) • B₂ᵀ.toEuclideanLin (L.toEuclideanLin B₁)) 0
    simpa only [map_zero,add_zero,ha] using affine_gradient B₂.toEuclideanLin
      L.toEuclideanLin hs B₁ 0
  · have hd : (Matrix.diagonal β).toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (by simp [Matrix.IsHermitian])
    change HasGradientAt
      (fun y => ⟪y-demand,(Matrix.diagonal β).toEuclideanLin (y-demand)⟫_ℝ)
      ((2 : ℝ) • (Matrix.diagonal β).toEuclideanLin (current-demand)) current
    simpa only [LinearMap.id_apply,LinearMap.adjoint_id,sub_eq_add_neg,add_comm] using
      affine_gradient (LinearMap.id : OMA.S_arxiv_2405_00947.Vec n →ₗ[ℝ] OMA.S_arxiv_2405_00947.Vec n)
        (Matrix.diagonal β).toEuclideanLin hd (-demand) current

end OwnGradients

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_00947.main := OwnGradients.own_root
