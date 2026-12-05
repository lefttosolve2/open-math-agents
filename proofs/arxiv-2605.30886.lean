import OMAStatements.S_arxiv_2605_30886
import Mathlib

open scoped MatrixOrder

lemma OMA.trace_mul_nonneg {n : ℕ} (A S : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
    (hS : S.PosSemidef) : 0 ≤ (A * S).trace := by
  have hS0 : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ S := Matrix.nonneg_iff_posSemidef.mpr hS
  have hR : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hRR : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS0
  have h2 := (hA.mul_mul_conjTranspose_same (CFC.sqrt S)).trace_nonneg
  rw [hR.isHermitian.eq] at h2
  have h1 : (A * S).trace = (CFC.sqrt S * A * CFC.sqrt S).trace := by
    calc (A * S).trace = (A * (CFC.sqrt S * CFC.sqrt S)).trace := by rw [hRR]
      _ = (A * CFC.sqrt S * CFC.sqrt S).trace := by rw [Matrix.mul_assoc]
      _ = (CFC.sqrt S * (A * CFC.sqrt S)).trace := Matrix.trace_mul_comm _ _
      _ = (CFC.sqrt S * A * CFC.sqrt S).trace := by rw [Matrix.mul_assoc]
  rw [h1]
  exact h2

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30886.main := by
  intro n Q v eig c hQ hv hQv hpsd hc candidate
  have hvv : (Matrix.vecMulVec v v).PosSemidef := by
    have h := Matrix.posSemidef_vecMulVec_self_star v
    have e : star v = v := by
      ext i
      simp
    rwa [e] at h
  have htrvv : (Matrix.vecMulVec v v).trace = 1 := by rw [Matrix.trace_vecMulVec, hv]
  have hQvv : (Q * Matrix.vecMulVec v v).trace = eig := by
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, hQv, smul_dotProduct, hv]
    simp
  have hS : ∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef → (Q * S).trace ≤ eig * S.trace := by
    intro S hS
    have h := OMA.trace_mul_nonneg _ S hpsd hS
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul] at h
    simp only [smul_eq_mul] at h
    linarith
  by_cases he : 0 < eig
  · have hcand : candidate = c • Matrix.vecMulVec v v := if_pos he
    rw [hcand]
    refine ⟨hvv.smul hc, ?_, ?_, ?_⟩
    · rw [Matrix.trace_smul, htrvv]
      simp
    · intro S hSpsd hSc
      rw [Matrix.mul_smul, Matrix.trace_smul, hQvv, smul_eq_mul]
      have h1 := hS S hSpsd
      nlinarith
    · intro _
      rw [Matrix.trace_smul, htrvv]
      simp
  · have hcand : candidate = 0 := if_neg he
    rw [hcand]
    refine ⟨Matrix.PosSemidef.zero, ?_, ?_, ?_⟩
    · simpa using hc
    · intro S hSpsd hSc
      have h1 := hS S hSpsd
      have h0 := hSpsd.trace_nonneg
      simp only [Matrix.mul_zero, Matrix.trace_zero]
      nlinarith
    · intro h
      exact absurd h he
