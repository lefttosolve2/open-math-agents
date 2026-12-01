import OMAStatements.S_mo_354277
import Mathlib

/-! The bracket {p, q} = y (p_x q_y - p_y q_x) on Q[x, y] is Poisson, every bracket is a multiple
of y, so the ideal (y) is a Poisson ideal, and {x, y} = y forces the coefficient Z = 1. -/

namespace MO354277Proof

open MvPolynomial

abbrev P := MvPolynomial (Fin 2) ℚ

lemma comm01 (p : P) : pderiv 1 (pderiv 0 p) = pderiv 0 (pderiv 1 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [pderiv_mul, map_add, pderiv_X]
    fin_cases i <;> simp [hp]

noncomputable def brFun (p q : P) : P := X 1 * (pderiv 0 p * pderiv 1 q - pderiv 1 p * pderiv 0 q)

noncomputable def br : P →ₗ[ℚ] P →ₗ[ℚ] P :=
  LinearMap.mk₂ ℚ brFun
    (by intro a b c; simp only [brFun, map_add]; ring)
    (by intro r a b; simp only [brFun, Derivation.map_smul]; simp only [Algebra.smul_def]; ring)
    (by intro a b c; simp only [brFun, map_add]; ring)
    (by intro r a b; simp only [brFun, Derivation.map_smul]; simp only [Algebra.smul_def]; ring)

lemma br_apply (p q : P) : br p q = brFun p q := rfl

lemma d0y : pderiv 0 (X 1 : P) = 0 := pderiv_X_of_ne (by decide)
lemma d1y : pderiv 1 (X 1 : P) = 1 := pderiv_X_self _

lemma isPoisson : OMA.S_mo_354277.IsPoissonBracket br where
  alternating a := by simp only [br_apply, brFun]; ring
  jacobi a b c := by
    simp only [br_apply, brFun, pderiv_mul, map_sub, d0y, d1y, comm01]
    ring
  leibniz_left a b c := by simp only [br_apply, brFun, pderiv_mul]; ring
  leibniz_right a b c := by simp only [br_apply, brFun, pderiv_mul]; ring

end MO354277Proof

theorem OMA.solution : type_of% @OMA.S_mo_354277.main := by
  refine ⟨2, 1, MO354277Proof.br, fun _ => MvPolynomial.X 1, MO354277Proof.isPoisson, ?_, ?_⟩
  · intro a _ b
    rw [MO354277Proof.br_apply, MO354277Proof.brFun]
    apply Ideal.mul_mem_right
    exact Ideal.subset_span ⟨0, rfl⟩
  · intro Z hZ
    refine ⟨0, 0, 0, fun h0 => ?_⟩
    have h := hZ 0 0
    rw [MO354277Proof.br_apply, MO354277Proof.brFun] at h
    simp [h0] at h
