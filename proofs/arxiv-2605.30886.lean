import OMAStatements.S_arxiv_2605_30886
import Mathlib

open Matrix

private lemma trace_mul_nonneg_of_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  have hB_eq := hB.isHermitian.spectral_theorem
  let U : Matrix (Fin n) (Fin n) ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix _ _ _)
  let d : Fin n → ℝ := hB.isHermitian.eigenvalues
  have hd_nn : ∀ i, 0 ≤ d i := hB.eigenvalues_nonneg
  have htr : (A * B).trace = ∑ i : Fin n, d i * ((Uᵀ * A * U) i i) := by
    have hB' : B = U * Matrix.diagonal d * Uᵀ := by
      simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using hB_eq
    rw [hB']
    calc (A * (U * Matrix.diagonal d * Uᵀ)).trace
        = (Uᵀ * (A * (U * Matrix.diagonal d))).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = ((Uᵀ * A * U) * Matrix.diagonal d).trace := by simp [Matrix.mul_assoc]
      _ = ∑ i : Fin n, ((Uᵀ * A * U) * Matrix.diagonal d) i i := rfl
      _ = ∑ i : Fin n, d i * (Uᵀ * A * U) i i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Matrix.mul_diagonal, mul_comm]
  rw [htr]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hd_nn i) ?_
  have hUAU : (Uᵀ * A * U).PosSemidef := by
    have : Uᵀ = Uᴴ := (conjTranspose_eq_transpose_of_trivial U).symm
    rw [this]
    exact hA.conjTranspose_mul_mul_same U
  exact hUAU.diag_nonneg

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30886.main := by
  intro n Q v eig c hQ hv hQv hpsd hc
  dsimp only
  have hvv_psd : (vecMulVec v v).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext i j; simp [vecMulVec_apply, mul_comm]
    · have heq : star x ⬝ᵥ (vecMulVec v v) *ᵥ x = (v ⬝ᵥ x) ^ 2 := by
        simp only [star_trivial, dotProduct, mulVec, vecMulVec_apply, sq]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [heq]; exact sq_nonneg _
  have hvv_tr : (vecMulVec v v).trace = 1 := by
    change ∑ i, v i * v i = 1
    exact hv
  have hQvv_tr : (Q * vecMulVec v v).trace = eig := by
    have h1 : (Q * vecMulVec v v).trace = (Q *ᵥ v) ⬝ᵥ v := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hQv, smul_dotProduct, hv, smul_eq_mul, mul_one]
  have hupper : ∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef → (Q * S).trace ≤ eig * S.trace := by
    intro S hS
    have hnn := trace_mul_nonneg_of_posSemidef hpsd hS
    rw [sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      smul_eq_mul] at hnn
    linarith
  split_ifs with heig
  · refine ⟨hvv_psd.smul hc, ?_, ?_, ?_⟩
    · rw [Matrix.trace_smul, smul_eq_mul, hvv_tr, mul_one]
    · intro S hS hStr
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hQvv_tr]
      have h1 := hupper S hS
      have h2 : eig * S.trace ≤ eig * c := mul_le_mul_of_nonneg_left hStr heig.le
      linarith
    · intro _; rw [Matrix.trace_smul, smul_eq_mul, hvv_tr, mul_one]
  · refine ⟨PosSemidef.zero, by simpa using hc, ?_, fun h => absurd h heig⟩
    intro S hS _
    rw [Matrix.mul_zero, Matrix.trace_zero]
    have h1 := hupper S hS
    have hStr_nn : 0 ≤ S.trace := hS.trace_nonneg
    have h2 : eig * S.trace ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp heig) hStr_nn
    linarith
