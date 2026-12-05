import OMAStatements.S_mo_496887
import Mathlib

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

open OMA.S_mo_496887

noncomputable def rho : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal (fun p => if p.1 = p.2 then (1/2 : ℂ) else 0)

lemma c_half_nonneg : (0 : ℂ) ≤ 1/2 := by
  rw [Complex.nonneg_iff]; norm_num

lemma c_half_pos : (0 : ℂ) < 1/2 := by
  rw [Complex.pos_iff]; norm_num

lemma rho_psd : rho.PosSemidef := by
  rw [rho, Matrix.posSemidef_diagonal_iff]
  intro p
  split_ifs
  · exact c_half_nonneg
  · exact le_rfl

lemma rho_tr : rho.trace = 1 := by
  simp [rho, Matrix.trace_diagonal, Fintype.sum_prod_type]

lemma marg_eq : (fun a a' : Fin 2 => ∑ b : Fin 2, rho (a, b) (a', b)) =
    Matrix.diagonal (fun _ => (1/2 : ℂ)) := by
  ext a a'
  fin_cases a <;> fin_cases a' <;> simp [rho]

lemma exp_zero (i : Fin 3) :
    (rho * (of fun (a b : Fin 2 × Fin 2) => if a.1 = b.1 then pauli i a.2 b.2 else 0)).trace = 0 := by
  fin_cases i <;>
  simp [rho, Matrix.trace, Matrix.diagonal_mul, Fintype.sum_prod_type, Fin.sum_univ_two, pauli]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496887.main) := by
  intro h
  have hm : marginal (k := 1) rho = Matrix.diagonal (fun _ => (1/2 : ℂ)) := marg_eq
  have he : ∀ i, expectation (k := 1) rho i = 0 := exp_zero
  have hpd := h 1 rho rho_psd rho_tr ?_ ?_
  · rw [rho, Matrix.posDef_diagonal_iff] at hpd
    have h01 := hpd ((0 : Fin 2), (1 : Fin 2))
    simp at h01
  · rw [hm, Matrix.posDef_diagonal_iff]
    intro _
    exact c_half_pos
  · simp only [he, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      Real.sqrt_zero]
    rw [norm_pos_iff, hm]
    intro h0
    have h1 := congrFun (congrFun h0 0) 0
    simp at h1
