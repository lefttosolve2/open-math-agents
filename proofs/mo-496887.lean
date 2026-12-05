import OMAStatements.S_mo_496887
open OMA.S_mo_496887
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace OMAAux_S_mo_496887
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
theorem main_aux : ¬ (∀ (k : ℕ) (ρ : Matrix (Qubits k) (Qubits k) ℂ),
    ρ.PosSemidef → ρ.trace = 1 → (marginal ρ).PosDef →
    Real.sqrt (∑ i : Fin 3, ‖expectation ρ i‖ ^ 2) < ‖marginal ρ‖ →
    ρ.PosDef) := by
  intro H
  let d : Qubits 1 → ℂ := fun q => if q.1.val = q.2.val then (1/2 : ℂ) else 0
  let ρ : Matrix (Qubits 1) (Qubits 1) ℂ := Matrix.diagonal d
  have h1 : ρ.PosSemidef := by
    refine Matrix.PosSemidef.diagonal (fun q => ?_)
    show (0:ℂ) ≤ d q
    simp only [d]
    split
    · rw [Complex.le_def]; norm_num
    · exact le_rfl
  have h2 : ρ.trace = 1 := by
    show (Matrix.diagonal d).trace = 1
    rw [Matrix.trace_diagonal]
    show ∑ q : Fin 2 × Fin 2, d q = 1
    rw [Fintype.sum_prod_type]
    simp [d, Fin.sum_univ_two]
    norm_num
  have hm : marginal ρ = Matrix.diagonal (fun _ : Fin (2^1) => (1/2 : ℂ)) := by
    funext a a'
    show (∑ b : Fin 2, ρ (a, b) (a', b)) = Matrix.diagonal (fun _ : Fin 2 => (1/2 : ℂ)) a a'
    change Fin 2 at a a'
    fin_cases a <;> fin_cases a' <;> simp [ρ, d, Matrix.diagonal, Fin.sum_univ_two]
  have h3 : (marginal ρ).PosDef := by
    rw [hm]
    exact Matrix.PosDef.diagonal (fun _ => by norm_num)
  have h4 : ∀ i : Fin 3, expectation ρ i = 0 := by
    intro i
    show (Matrix.diagonal d * (Matrix.of fun (a b : Qubits 1) =>
      if a.1 = b.1 then pauli i a.2 b.2 else 0)).trace = 0
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Matrix.of_apply, if_true]
    show ∑ q : Fin 2 × Fin 2, d q * pauli i q.2 q.2 = 0
    rw [Fintype.sum_prod_type]
    fin_cases i <;> simp [d, pauli, Fin.sum_univ_two]
  have h5 : Real.sqrt (∑ i : Fin 3, ‖expectation ρ i‖ ^ 2) < ‖marginal ρ‖ := by
    simp only [h4, norm_zero]
    simp
    intro h
    have := congrFun (congrFun h ⟨0, by norm_num⟩) ⟨0, by norm_num⟩
    rw [hm] at this
    simp at this
  have h6 := H 1 ρ h1 h2 h3 h5
  have := h6.diag_pos (i := ((⟨0, by norm_num⟩ : Fin (2^1)), (1 : Fin 2)))
  simp [ρ, d] at this
end OMAAux_S_mo_496887

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496887.main) := by exact @OMAAux_S_mo_496887.main_aux
