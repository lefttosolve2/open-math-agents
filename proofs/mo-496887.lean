import OMAStatements.S_mo_496887
import Mathlib

open Matrix OMA.S_mo_496887
open scoped ComplexOrder Matrix.Norms.L2Operator

private noncomputable def weight (i : Qubits 1) : ℂ :=
  if i.1 = i.2 then 1 / 2 else 0

private noncomputable def witness : Matrix (Qubits 1) (Qubits 1) ℂ :=
  diagonal weight

private theorem marginal_witness : marginal witness = diagonal (fun _ => (1 / 2 : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [marginal, witness, weight, Fin.sum_univ_two, Matrix.one_apply, Matrix.diagonal_apply]

private theorem expectation_witness (i : Fin 3) : expectation witness i = 0 := by
  fin_cases i <;>
    norm_num [expectation, witness, weight, pauli, Matrix.trace, Matrix.mul_apply,
      Matrix.diagonal_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  change (∑ x : Fin 2, ((if x = 0 then (1 / 2 : ℂ) else 0) +
    if x = 1 then -(1 / 2) else 0)) = 0
  norm_num [Fin.sum_univ_two]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496887.main) := by
  intro h
  have hpsd : witness.PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    unfold weight
    split <;> norm_num [Complex.nonneg_iff, Complex.div_re, Complex.div_im, Complex.normSq]
  have htrace : witness.trace = 1 := by
    norm_num [witness, weight, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hm : (marginal witness).PosDef := by
    rw [marginal_witness]
    exact Matrix.posDef_diagonal_iff.mpr (by intro i; norm_num [Complex.pos_iff, Complex.div_re, Complex.div_im, Complex.normSq])
  have hbound : Real.sqrt (∑ i : Fin 3, ‖expectation witness i‖ ^ 2) <
      ‖marginal witness‖ := by
    simp only [expectation_witness, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
      Real.sqrt_zero]
    rw [marginal_witness]
    refine norm_pos_iff.mpr ?_
    intro he
    have h0 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 0) he
    norm_num at h0
  have hp := h 1 witness hpsd htrace hm hbound
  have hw : weight (0, 1) = 0 := by norm_num [weight]
  have he := Matrix.posDef_diagonal_iff.mp hp (0, 1)
  rw [hw] at he
  exact (lt_irrefl 0) he
