import OMAStatements.S_mo_411906
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_411906.main := by
  intro h
  set B : Matrix (Fin 2) (Fin 3) ℂ := Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1) with hB
  have hB00 : B 0 0 = 1 := by simp [hB, Matrix.vecMulVec_apply]
  have hrank : B.rank = 1 := by
    apply le_antisymm (Matrix.rank_vecMulVec_le _ _)
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    rw [Matrix.rank, Submodule.finrank_eq_zero] at h0
    have hm : B.mulVecLin (Pi.single 0 1) ∈ LinearMap.range B.mulVecLin := LinearMap.mem_range_self _ _
    rw [h0, Submodule.mem_bot] at hm
    have := congrFun hm 0
    simp [hB, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply] at this
  have hc : B ∈ OMA.S_mo_411906.cone := ⟨B, 1, hrank, by simp⟩
  rw [← h] at hc
  simp only [OMA.S_mo_411906.proposed, Set.mem_ofPred_eq] at hc
  have := congrArg Complex.re hc
  have h1 : B 1 1 = 0 := by simp [hB, Matrix.vecMulVec_apply]
  have h2 : B 1 2 = 0 := by simp [hB, Matrix.vecMulVec_apply]
  rw [h1, h2, hB00] at this
  simp at this
  nlinarith [Complex.normSq_nonneg (B 0 1), Complex.normSq_nonneg (B 0 2), Complex.normSq_nonneg (B 1 0)]
