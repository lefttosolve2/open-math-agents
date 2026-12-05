import OMAStatements.S_arxiv_2405_00947

open scoped InnerProductSpace Matrix
open OMA.S_arxiv_2405_00947

namespace OMA.X_arxiv_2405_00947

lemma quadratic {m n : ℕ} (L : Vec m →L[ℝ] Vec m)
    (hL : L.toLinearMap.IsSymmetric) (f : Vec n → Vec m)
    (D : Vec n →L[ℝ] Vec m) (x : Vec n) (hf : HasFDerivAt f D x) :
    HasGradientAt (fun y => ⟪f y, L (f y)⟫_ℝ) ((2:ℝ) • D.adjoint (L (f x))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  apply (hf.inner ℝ (L.hasFDerivAt.comp x hf)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro y
  symm
  change ⟪(2:ℝ) • D.adjoint (L (f x)), y⟫_ℝ =
    ⟪f x, L (D y)⟫_ℝ + ⟪D y, L (f x)⟫_ℝ
  rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, ← hL.apply_clm,
    real_inner_comm (D y)]
  ring

end OMA.X_arxiv_2405_00947

open OMA.X_arxiv_2405_00947 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_00947.main := by
  intro m n L b B β d x hL
  let T := L.toEuclideanLin.toContinuousLinearMap
  let D := B.toEuclideanLin.toContinuousLinearMap
  let Q := (Matrix.diagonal β).toEuclideanLin.toContinuousLinearMap
  constructor
  · have h := quadratic T (Matrix.isHermitian_iff_isSymmetric.mp hL.isHermitian)
      (fun y => b + D y) D 0 (D.hasFDerivAt.const_add b)
    have adj (v : Vec m) : D.adjoint v = Bᵀ.toEuclideanLin v := by
      change B.toEuclideanLin.adjoint v = Bᵀ.toEuclideanLin v
      rw [← B.toEuclideanLin_conjTranspose_eq_adjoint]
      rfl
    simp only [map_zero, add_zero, adj] at h
    exact h
  · have h := quadratic Q (Matrix.isHermitian_iff_isSymmetric.mp (Matrix.isHermitian_diagonal β))
      (fun y => y-d) (ContinuousLinearMap.id ℝ _) x ((hasFDerivAt_id x).sub_const d)
    simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] at h
    exact h
