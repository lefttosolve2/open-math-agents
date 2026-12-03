import OMAStatements.S_mo_411906
import Mathlib

theorem OMA.rank_one_aux : (Matrix.vecMulVec ![(1:ℂ), 0] ![(1:ℂ), 0, 0]).rank = 1 := by
  apply le_antisymm
  · exact Matrix.rank_vecMulVec_le _ _
  · rw [Matrix.rank, Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
    intro h
    have := congrFun (LinearMap.congr_fun h (Pi.single 0 1)) 0
    simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Fin.sum_univ_three] at this

theorem OMA.solution : type_of% @OMA.S_mo_411906.main := by
  intro h
  have hA : Matrix.vecMulVec ![(1:ℂ), 0] ![(1:ℂ), 0, 0] ∈ OMA.S_mo_411906.cone :=
    ⟨_, 1, OMA.rank_one_aux, by simp⟩
  rw [← h] at hA
  simp [OMA.S_mo_411906.proposed, Matrix.vecMulVec] at hA
