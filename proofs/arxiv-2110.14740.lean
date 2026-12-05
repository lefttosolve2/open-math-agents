import OMAStatements.S_arxiv_2110_14740

open OMA.S_arxiv_2110_14740

namespace OMA.P_arxiv_2110_14740

theorem HV (K : Type) [Field K] (ℓ : ℕ) : H K ℓ * V K ℓ = Jb K (ℓ + 1) := by
  ext i j
  simp only [H, V, Jb, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  have hj := j.isLt
  by_cases hi : (i : ℕ) < ℓ
  · rw [Finset.sum_eq_single_of_mem (⟨i, hi⟩ : Fin ℓ) (Finset.mem_univ _)]
    · simp
    · intro b _ hb
      have : (i : ℕ) ≠ b := fun h => hb (Fin.ext h.symm)
      simp [this]
  · rw [Finset.sum_eq_zero]
    · have : (j : ℕ) ≠ i + 1 := by omega
      simp [this]
    · intro b _
      have hb := b.isLt
      have : (i : ℕ) ≠ b := by omega
      simp [this]

theorem VH (K : Type) [Field K] (ℓ : ℕ) : V K ℓ * H K ℓ = Jb K ℓ := by
  ext i j
  simp only [H, V, Jb, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  have hi := i.isLt
  rw [Finset.sum_eq_single_of_mem (⟨i + 1, by omega⟩ : Fin (ℓ + 1)) (Finset.mem_univ _)]
  · simp [eq_comm]
  · intro b _ hb
    have : (b : ℕ) ≠ i + 1 := fun h => hb (Fin.ext h)
    simp [this]

end OMA.P_arxiv_2110_14740

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14740.main := by
  intro K _ ℓ
  simp only [Matrix.mul_one, Matrix.one_mul, OMA.P_arxiv_2110_14740.HV,
    OMA.P_arxiv_2110_14740.VH, and_self]
