import OMAStatements.S_mse_3014429
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3014429.main := by
  intro K _ A ⟨n, hn, hA⟩
  have hch : A ^ 2 = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
  have hdet : A.det = 0 := by
    have h1 := congrArg Matrix.det hA
    rw [Matrix.det_pow, Matrix.det_zero] at h1
    exact (pow_eq_zero_iff hn.ne').1 h1
  rw [hdet, zero_smul, sub_zero] at hch
  have hpow : ∀ k : ℕ, A ^ (k + 1) = A.trace ^ k • A := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ A, ih, smul_mul_assoc, ← sq, hch, smul_smul, pow_succ A.trace]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hpow] at hA
  rw [hch]
  rcases smul_eq_zero.1 hA with h | h
  · have ht : A.trace = 0 := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        simp at h
      · exact (pow_eq_zero_iff hm.ne').1 h
    rw [ht, zero_smul]
  · rw [h, smul_zero]
