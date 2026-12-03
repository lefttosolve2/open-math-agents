import OMAStatements.S_arxiv_2605_30886
import Mathlib

namespace Ax260530886

open Matrix
open scoped MatrixOrder

theorem trace_mul_nonneg {n : ℕ} (A S : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
    (hS : S.PosSemidef) : 0 ≤ (A * S).trace := by
  have hS0 : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ S := Matrix.nonneg_iff_posSemidef.mpr hS
  rw [StarOrderedRing.nonneg_iff] at hS0
  clear hS
  induction hS0 using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    have h1 : (A * (star s * s)).trace = (s * A * sᴴ).trace := by
      rw [Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc]
    rw [h1]
    exact (hA.mul_mul_conjTranspose_same s).trace_nonneg
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Matrix.mul_add, Matrix.trace_add]
    exact add_nonneg hx hy

theorem main' (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (eig c : ℝ)
    (hv : v ⬝ᵥ v = 1) (hQv : Q *ᵥ v = eig • v)
    (hM : (eig • (1 : Matrix (Fin n) (Fin n) ℝ) - Q).PosSemidef) (hc : 0 ≤ c) :
    let candidate : Matrix (Fin n) (Fin n) ℝ := if 0 < eig then c • vecMulVec v v else 0
    candidate.PosSemidef ∧ candidate.trace ≤ c ∧
      (∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef → S.trace ≤ c →
        (Q * S).trace ≤ (Q * candidate).trace) ∧
      (0 < eig → candidate.trace = c) := by
  intro candidate
  have hvv : (Matrix.vecMulVec v v).PosSemidef := by
    have h := Matrix.posSemidef_vecMulVec_self_star v
    simpa using h
  have htr : (Matrix.vecMulVec v v).trace = 1 := by rw [Matrix.trace_vecMulVec, hv]
  have hQvv : (Q * Matrix.vecMulVec v v).trace = eig := by
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, hQv, smul_dotProduct, hv, smul_eq_mul,
      mul_one]
  have key : ∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef → (Q * S).trace ≤ eig * S.trace := by
    intro S hS
    have h := trace_mul_nonneg _ S hM hS
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      smul_eq_mul] at h
    linarith
  by_cases he : 0 < eig
  · have hcand : candidate = c • Matrix.vecMulVec v v := if_pos he
    rw [hcand]
    refine ⟨hvv.smul hc, ?_, ?_, ?_⟩
    · rw [Matrix.trace_smul, htr, smul_eq_mul, mul_one]
    · intro S hS hSc
      rw [Matrix.mul_smul, Matrix.trace_smul, hQvv, smul_eq_mul]
      have h2 := key S hS
      nlinarith
    · intro _
      rw [Matrix.trace_smul, htr, smul_eq_mul, mul_one]
  · have hcand : candidate = 0 := if_neg he
    rw [hcand]
    refine ⟨Matrix.PosSemidef.zero, by simpa using hc, ?_, fun h => absurd h he⟩
    intro S hS hSc
    have h2 := key S hS
    have h0 := hS.trace_nonneg
    rw [Matrix.mul_zero, Matrix.trace_zero]
    nlinarith [not_lt.mp he]

end Ax260530886

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30886.main := fun n Q v eig c _ hv hQv hM hc => Ax260530886.main' n Q v eig c hv hQv hM hc
