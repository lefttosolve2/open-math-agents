import OMAStatements.S_mo_411906
import Mathlib

/-!
# MO 411906: the proposed equation does not cut out the cone over rank-one matrices

Take `B = E₀₀ = vecMulVec ![1, 0] ![1, 0, 0]`. Its rank is at most `1` (`rank_vecMulVec_le`) and at
least `1`, because `P * B * Q = 1` for the `1 × 2` row selector `P` and the `3 × 1` column
selector `Q`. So `B = 1 • B` lies in `cone`. But the defining expression of `proposed` evaluates
to `|1|² = 1 ≠ 0` at `B`, so `B ∉ proposed`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_411906.main := by
  intro h
  set B : Matrix (Fin 2) (Fin 3) ℂ := Matrix.vecMulVec ![1, 0] ![1, 0, 0] with hB
  have hle : B.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have hge : 1 ≤ B.rank := by
    set P : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, 0]] with hP
    set Q : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of ![![1], ![0], ![0]] with hQ
    have e : P * B * Q = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp [hP, hQ, hB, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMulVec, Matrix.vecHead]
    have h1 := Matrix.rank_mul_le_left (P * B) Q
    have h2 := Matrix.rank_mul_le_right P B
    rw [e, Matrix.rank_one, Fintype.card_fin] at h1
    omega
  have hmem : B ∈ OMA.S_mo_411906.cone := ⟨B, 1, le_antisymm hle hge, (one_smul _ _).symm⟩
  rw [← h] at hmem
  simp [OMA.S_mo_411906.proposed, hB, Matrix.vecMulVec] at hmem
