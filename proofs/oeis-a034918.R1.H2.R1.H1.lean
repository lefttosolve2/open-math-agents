import OMAReductions.R_oeis_a034918_R1_H2_R1

-- Step oeis-a034918.R1.H2.R1.H1: order 1 uses (1); order 2 uses [[1, 1], [-1, 1]]
-- (persymmetric, rows orthogonal, determinant 2).

open Matrix

theorem OMA.solution : OMA.R_oeis_a034918_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a034918_R1_H2_R1.H1
  intro k hk
  interval_cases k
  · show ∃ A : Matrix (Fin 1) (Fin 1) ℤ, OMA.S_oeis_a034918.IsPersymmetric A ∧ A.IsHadamard ∧ 0 < A.det
    refine ⟨!![1], ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i j
      fin_cases i; fin_cases j; rfl
    · intro i j
      fin_cases i; fin_cases j; simp
    · ext i j
      fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    · ext i j
      fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    · simp
  · show ∃ A : Matrix (Fin 2) (Fin 2) ℤ, OMA.S_oeis_a034918.IsPersymmetric A ∧ A.IsHadamard ∧ 0 < A.det
    refine ⟨!![1, 1; -1, 1], ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [Unitary.mem_iff]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.det_fin_two_of]
