import OMAStatements.S_mo_54695
import Mathlib

open Matrix OMA.S_mo_54695

theorem OMA.solution : type_of% @OMA.S_mo_54695.main := by
  classical
  intro n p d _ _ _ X A
  have h : (A.transpose * A).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self A
  let f := fun i : Fin p => OrderDual.toDual (h.1.eigenvalues i)
  let e := Tuple.sort f
  let b := h.1.eigenvectorBasis.reindex e.symm
  let v := fun i => h.1.eigenvalues (e i)
  have he (j : Fin p) : (A.transpose * A) *ᵥ ⇑(b j) = v j • ⇑(b j) := by
    simpa only [b, OrthonormalBasis.reindex_apply, Equiv.symm_symm, v] using h.1.mulVec_eigenvectorBasis (e j)
  refine ⟨b, v, Tuple.monotone_sort f, fun i => h.eigenvalues_nonneg (e i), he, ?_⟩
  intro i j
  rw [← Matrix.dotProduct_transpose_mulVec A, Matrix.mulVec_mulVec, he, dotProduct_smul]
  have hd : ⇑(b j) ⬝ᵥ ⇑(b i) = if i = j then 1 else 0 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using (orthonormal_iff_ite.mp b.orthonormal i j)
  rw [hd]
  by_cases hij : i = j <;> simp [hij]
