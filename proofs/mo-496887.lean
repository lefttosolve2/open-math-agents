import OMAStatements.S_mo_496887

open Matrix OMA.S_mo_496887
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace OMA.X_mo_496887

noncomputable def d : Qubits 1 → ℂ := fun q => if (q.1 : ℕ) = (q.2 : ℕ) then 1 / 2 else 0

noncomputable def ρ : Matrix (Qubits 1) (Qubits 1) ℂ := Matrix.diagonal d

theorem marg : marginal ρ = Matrix.diagonal (fun _ => (1 / 2 : ℂ)) := by
  ext a a'
  fin_cases a <;> fin_cases a' <;> simp [marginal, ρ, d, Matrix.diagonal, Fin.sum_univ_two]

theorem psd : ρ.PosSemidef := by
  rw [ρ, Matrix.posSemidef_diagonal_iff]
  intro q; unfold d; split_ifs <;> norm_num [Complex.le_def]

theorem not_pd : ¬ ρ.PosDef := by
  rw [ρ, Matrix.posDef_diagonal_iff]
  intro h
  have := h ((0 : Fin (2 ^ 1)), (1 : Fin 2))
  simp [d] at this

theorem tr : ρ.trace = 1 := by
  simp [ρ, d, Matrix.trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

theorem marg_pd : (marginal ρ).PosDef := by
  rw [marg, Matrix.posDef_diagonal_iff]
  intro _; norm_num [Complex.lt_def]

theorem expect_zero (i : Fin 3) : expectation ρ i = 0 := by
  unfold expectation
  rw [ρ, Matrix.trace]
  simp only [Matrix.diagonal_mul, Matrix.diag, Matrix.of_apply, if_true]
  fin_cases i <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, d, pauli]

end OMA.X_mo_496887

open OMA.X_mo_496887 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496887.main) := by
  intro h
  apply not_pd
  refine h 1 ρ psd tr marg_pd ?_
  simp only [expect_zero, norm_zero]
  norm_num
  rw [marg]
  intro h0
  have := congrFun (congrFun h0 0) 0
  simp at this
