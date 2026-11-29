import OMAStatements.S_mo_281675

/-!
The swap matrix is nonnegative and irreducible but has trace zero. Conjugation preserves the
trace, while a matrix with strictly positive entries has positive trace.
-/

namespace OMA.P_mo_281675

open OMA.S_mo_281675

def swap : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

lemma swap_nonneg : ∀ i j, 0 ≤ swap i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [swap]

lemma swap_sq : swap ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swap, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

lemma swap_irreducible : IsIrreducible swap := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨1, by rw [swap_sq]; simp⟩
  · exact ⟨0, by simp [swap]⟩
  · exact ⟨0, by simp [swap]⟩
  · exact ⟨1, by rw [swap_sq]; simp⟩

lemma not_conj_pos : ¬ ∃ G : GL (Fin 2) ℝ,
    ∀ i j, 0 < ((G : Matrix (Fin 2) (Fin 2) ℝ) * swap *
      ((G⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) i j := by
  rintro ⟨G, hG⟩
  have htr : Matrix.trace ((G : Matrix (Fin 2) (Fin 2) ℝ) * swap *
      ((G⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    simp [swap, Matrix.trace, Fin.sum_univ_two]
  have h0 := hG 0 0
  have h1 := hG 1 1
  rw [Matrix.trace, Fin.sum_univ_two] at htr
  simp only [Matrix.diag_apply] at htr
  linarith

end OMA.P_mo_281675

open OMA.P_mo_281675 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281675.main) := by
  intro h
  exact not_conj_pos (h 2 swap swap_nonneg swap_irreducible)
