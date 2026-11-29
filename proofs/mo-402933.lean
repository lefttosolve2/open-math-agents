import OMAStatements.S_mo_402933
import Mathlib

open OMA.S_mo_402933 Matrix

namespace OMA.P_mo_402933

def B₁ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; 1, 0, 1; 1, 1, 0]
def B₂ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, 0]
def B₃ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, -1]

lemma qcqp_least : IsLeast (qcqpValues B₁ B₂ B₃) (-2/3) := by
  constructor
  · set s : ℝ := Real.sqrt 3 / 3 with hs
    have hs2 : s * s = 1/3 := by
      rw [hs]; have := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num); nlinarith
    refine ⟨![s, s, -s], ?_, ?_, ?_, ?_⟩ <;>
      simp [B₁, B₂, B₃, dotProduct, mulVec, Fin.sum_univ_three] <;> nlinarith
  · rintro x ⟨u, h1, h2, h3, rfl⟩
    simp [B₁, B₂, B₃, dotProduct, mulVec, Fin.sum_univ_three] at h1 h2 h3 ⊢
    have e2 : (u 0 - u 1) * (u 0 + u 1) = 0 := by nlinarith
    have e3 : (u 0 - u 2) * (u 0 + u 2) = 0 := by nlinarith
    rcases mul_eq_zero.1 e2 with a | a <;> rcases mul_eq_zero.1 e3 with b | b
    · have : u 1 = u 0 := by linarith
      have : u 2 = u 0 := by linarith
      nlinarith
    all_goals nlinarith

lemma sdp_greatest : IsGreatest (sdpValues B₁ B₂ B₃) (-1) := by
  constructor
  · refine ⟨0, 0, ?_⟩
    have : B₁ + (0:ℝ) • B₂ + (0:ℝ) • B₃ - (-1:ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        = vecMulVec ![1, 1, 1] (star ![1, 1, 1]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B₁, vecMulVec]
    rw [this]; exact posSemidef_vecMulVec_self_star _
  · rintro l ⟨t₁, t₂, h⟩
    have ha := h.dotProduct_mulVec_nonneg ![1, -1, 0]
    have hb := h.dotProduct_mulVec_nonneg ![1, 1, -2]
    simp [B₁, B₂, B₃, dotProduct, mulVec, Fin.sum_univ_three, Matrix.one_apply] at ha hb
    nlinarith

end OMA.P_mo_402933

open OMA.P_mo_402933 in
theorem OMA.solution : type_of% @OMA.S_mo_402933.main := by
  refine ⟨3, le_rfl, B₁, B₂, B₃, ?_, ?_, ?_, -2/3, -1, qcqp_least, sdp_greatest, by norm_num⟩ <;>
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B₁, B₂, B₃]
