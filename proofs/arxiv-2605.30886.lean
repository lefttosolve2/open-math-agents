import OMAStatements.S_arxiv_2605_30886

open Matrix
open scoped MatrixOrder

namespace OMA.X_arxiv_2605_30886

private theorem trace_prod_nonneg {n : ℕ} [Nonempty (Fin n)] {R S : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosSemidef) (hS : S.PosSemidef) : 0 ≤ (R*S).trace := by
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
  change S = Cᴴ*C at hC
  have he := (hR.mul_mul_conjTranspose_same C).trace_nonneg
  rw [hC]
  rwa [mul_assoc,trace_mul_comm C (R*Cᴴ),mul_assoc] at he

end OMA.X_arxiv_2605_30886

open OMA.X_arxiv_2605_30886

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30886.main := by
  intro n Q v eig c hQ hv hQv hR hc
  haveI : Nonempty (Fin n) := by
    cases n with
    | zero => simp [dotProduct] at hv
    | succ n => infer_instance
  have hupper (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) :
      (Q*S).trace ≤ eig*S.trace := by
    have h := trace_prod_nonneg hR hS
    rw [sub_mul,smul_mul_assoc,one_mul,trace_sub,trace_smul,smul_eq_mul] at h
    exact sub_nonneg.mp h
  by_cases h : 0 < eig
  · dsimp only
    rw [if_pos h]
    have hps : (vecMulVec v v).PosSemidef := by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star v
    have ht : (c • vecMulVec v v).trace = c := by
      rw [trace_smul,trace_vecMulVec,hv,smul_eq_mul,mul_one]
    have hobj : (Q*(c • vecMulVec v v)).trace = eig*c := by
      rw [mul_smul_comm,trace_smul,mul_vecMulVec,hQv,smul_vecMulVec,trace_smul,trace_vecMulVec,hv]
      simp [smul_eq_mul,mul_comm]
    have hp : (c • vecMulVec v v).PosSemidef := by
      apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hps.1.smul (by simp [IsSelfAdjoint]))
      intro x
      rw [smul_mulVec,dotProduct_smul,smul_eq_mul]
      exact mul_nonneg hc (hps.dotProduct_mulVec_nonneg x)
    refine ⟨hp,ht.le,fun S hS hle => ?_,fun _ => ht⟩
    rw [hobj]
    exact (hupper S hS).trans (mul_le_mul_of_nonneg_left hle h.le)
  · dsimp only
    rw [if_neg h]
    refine ⟨PosSemidef.zero,by simpa using hc,fun S hS _ => ?_,fun hp => (h hp).elim⟩
    simp only [mul_zero,trace_zero]
    exact (hupper S hS).trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hS.trace_nonneg)
