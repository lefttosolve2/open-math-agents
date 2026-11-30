import OMAStatements.S_mo_54695
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_54695.main := by
  intro n p d _ _ _ X
  intro A
  set M : Matrix (Fin p) (Fin p) ℝ := A.transpose * A with hM
  have hH : M.IsHermitian := by
    have := Matrix.isHermitian_conjTranspose_mul_self A
    simpa [hM, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hT : (Matrix.toEuclideanLin M).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = p := finrank_euclideanSpace_fin
  set b := hT.eigenvectorBasis hn
  set v := hT.eigenvalues hn
  have heig : ∀ j, M *ᵥ ⇑(b j) = v j • ⇑(b j) := by
    intro j
    have h2 := congrArg WithLp.ofLp (hT.apply_eigenvectorBasis hn j)
    rw [WithLp.ofLp_smul] at h2
    exact h2
  have hdot : ∀ i j, (A *ᵥ ⇑(b i)) ⬝ᵥ (A *ᵥ ⇑(b j)) = v i * (⇑(b i) ⬝ᵥ ⇑(b j)) := by
    intro i j
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, ← hM, heig i,
      smul_dotProduct, smul_eq_mul]
  have horth : ∀ i j, ⇑(b i) ⬝ᵥ ⇑(b j) = if i = j then 1 else 0 := by
    intro i j
    have := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa [dotProduct_comm] using this
  refine ⟨b, v, hT.eigenvalues_antitone hn, fun j => ?_, heig, fun i j => ?_⟩
  · have h := hdot j j
    rw [horth, if_pos rfl, mul_one] at h
    rw [← h]
    exact Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
  · rw [hdot, horth]
    split_ifs with h
    · subst h; ring
    · ring
