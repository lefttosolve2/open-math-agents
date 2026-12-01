import OMAStatements.S_mo_411906
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_411906.main := by
  intro h
  have hB : Matrix.vecMulVec ![(1 : ℂ), 0] ![(1 : ℂ), 0, 0] ∈ OMA.S_mo_411906.cone := by
    refine ⟨Matrix.vecMulVec ![(1 : ℂ), 0] ![(1 : ℂ), 0, 0], 1, ?_, by simp⟩
    apply le_antisymm (Matrix.rank_vecMulVec_le _ _)
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have hr : LinearMap.range
        (Matrix.vecMulVec ![(1 : ℂ), 0] ![(1 : ℂ), 0, 0]).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp h0
    have hmem : (Matrix.vecMulVec ![(1 : ℂ), 0] ![(1 : ℂ), 0, 0]).mulVecLin ![1, 0, 0] ∈
        LinearMap.range (Matrix.vecMulVec ![(1 : ℂ), 0] ![(1 : ℂ), 0, 0]).mulVecLin :=
      LinearMap.mem_range_self _ _
    rw [hr, Submodule.mem_bot] at hmem
    have h00 := congrFun hmem 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecMulVec_apply] at h00
  rw [← h] at hB
  simp [OMA.S_mo_411906.proposed, Matrix.vecMulVec_apply] at hB
