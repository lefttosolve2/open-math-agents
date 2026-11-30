import OMAStatements.S_mo_510446
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

-- Problem: truncated 3 × 3 unitary matrix (MathOverflow 510446)
-- Upstream: statements/mo-510446.lean (declaration OMA.S_mo_510446.main)
-- S S^† = 1 - c c^† with c the truncated third column; take v orthogonal to c.

namespace OMA.P510446

open OMA.S_mo_510446

theorem key (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U * star U = 1) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (trunc U * (trunc U).conjTranspose).mulVec v = v := by
  have r00 := congrFun (congrFun hU 0) 0
  have r01 := congrFun (congrFun hU 0) 1
  have r10 := congrFun (congrFun hU 1) 0
  have r11 := congrFun (congrFun hU 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] at r00 r01 r10 r11
  by_cases hcf : U 0 2 = 0 ∧ U 1 2 = 0
  · obtain ⟨hc, hf⟩ := hcf
    refine ⟨![1, 0], by simp [funext_iff], ?_⟩
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, trunc,
        Matrix.conjTranspose_apply] <;>
      simp [hc, hf] at r00 r10 <;>
      first | linear_combination r00 | linear_combination r10
  · refine ⟨![(starRingEnd ℂ) (U 1 2), -(starRingEnd ℂ) (U 0 2)], ?_, ?_⟩
    · intro h
      apply hcf
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      exact ⟨h1, h0⟩
    · ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, trunc,
          Matrix.conjTranspose_apply]
      · linear_combination ((starRingEnd ℂ) (U 1 2)) * r00 - ((starRingEnd ℂ) (U 0 2)) * r01
      · linear_combination ((starRingEnd ℂ) (U 1 2)) * r10 - ((starRingEnd ℂ) (U 0 2)) * r11

end OMA.P510446

open OMA.P510446 in
theorem OMA.solution : type_of% @OMA.S_mo_510446.main := by
  intro U hU
  exact key U (Matrix.mem_unitaryGroup_iff.1 hU)
