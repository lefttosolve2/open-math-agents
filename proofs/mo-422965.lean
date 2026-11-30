import OMAStatements.S_mo_422965
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422965.main := by
  intro n B hB imin imax hmin hmax z
  have hH := hB.isHermitian
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin n) (Fin n) ℝ, U = (hH.eigenvectorUnitary : Matrix _ _ ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨ev, hev⟩ : ∃ ev : Fin n → ℝ, ev = hH.eigenvalues := ⟨_, rfl⟩
  have hspec : B = U * Matrix.diagonal ev * star U := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [hU, hev]
    simpa using this
  have hUU : star U * U = 1 := by rw [hU]; exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hstar : star U = U.transpose := by
    ext i j; simp [Matrix.star_apply]
  rw [hstar] at hspec hUU
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ, w = U.transpose.mulVec z := ⟨_, rfl⟩
  have hzBz : z ⬝ᵥ B.mulVec z = ∑ i, ev i * w i ^ 2 := by
    rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← hw]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hzz : z ⬝ᵥ z = ∑ i, w i ^ 2 := by
    have h1 : w ⬝ᵥ w = z ⬝ᵥ (U * U.transpose).mulVec z := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hw]
    have hUU' : U * U.transpose = 1 := mul_eq_one_comm.mp hUU
    rw [hUU', Matrix.one_mulVec] at h1
    rw [← h1]
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hpos : 0 ≤ ev imin := by rw [hev]; exact (hB.eigenvalues_pos imin).le
  have hpos' : 0 ≤ ev imax := by rw [hev]; exact (hB.eigenvalues_pos imax).le
  have hlo : ev imin * (z ⬝ᵥ z) ≤ z ⬝ᵥ B.mulVec z := by
    rw [hzz, hzBz, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [hev]; exact hmin i
  have hhi : z ⬝ᵥ B.mulVec z ≤ ev imax * (z ⬝ᵥ z) := by
    rw [hzz, hzBz, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [hev]; exact hmax i
  rw [← hev]
  constructor
  · rw [← Real.sqrt_mul hpos]
    exact Real.sqrt_le_sqrt hlo
  · rw [← Real.sqrt_mul hpos']
    exact Real.sqrt_le_sqrt hhi
