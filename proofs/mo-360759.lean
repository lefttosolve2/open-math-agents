import OMAStatements.S_mo_360759
import Mathlib

/-!
The graph Laplacian is Hermitian, so the spectral theorem gives an orthonormal eigenvector basis with
real eigenvalues. Expansion in this basis is `sum_repr`, Parseval is `sum_sq_norm_inner_right`, and the
Laplacian acts on the expansion term by term, multiplying each coefficient by its eigenvalue.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_360759.main := by
  intro V _ _ G _
  have hA : (G.lapMatrix ℝ).IsHermitian := G.isHermitian_lapMatrix ℝ
  refine ⟨hA.eigenvectorBasis, hA.eigenvalues, hA.mulVec_eigenvectorBasis,
    fun x => ⟨hA.eigenvectorBasis.sum_repr x, ?_, ?_⟩⟩
  · simp only [OrthonormalBasis.repr_apply_apply]
    exact hA.eigenvectorBasis.sum_sq_norm_inner_right x
  · conv_lhs => rw [← hA.eigenvectorBasis.sum_repr x]
    rw [WithLp.ofLp_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis, smul_smul, mul_comm]
