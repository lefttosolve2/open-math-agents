import OMAStatements.S_mo_81741
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_81741.main := by
  intro n Q B σ A
  have hP : ∀ (τ : Equiv.Perm (Fin n)) i j,
      (τ.permMatrix ℂ * B * (τ.permMatrix ℂ).transpose) i j = B (τ i) (τ j) := by
    intro τ i j
    simp [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.transpose_apply,
      Equiv.symm_apply_eq, Finset.sum_ite_eq]
  have hE : ∀ τ, OMA.S_mo_81741.error A B τ = (∑ i, ∑ j, Complex.normSq (A i j)) + (∑ i, ∑ j, Complex.normSq (B i j))
      - 2 * OMA.S_mo_81741.score A B τ := by
    intro τ
    unfold OMA.S_mo_81741.error OMA.S_mo_81741.score
    have hs : ∀ i j, Complex.normSq (A i j - B (τ i) (τ j)) = Complex.normSq (A i j) + Complex.normSq (B (τ i) (τ j)) - 2 * (A i j * star (B (τ i) (τ j))).re := fun i j => Complex.normSq_sub _ _
    simp only [hP, hs, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have e : ∑ i, ∑ j, Complex.normSq (B (τ i) (τ j)) = ∑ i, ∑ j, Complex.normSq (B i j) := by
      rw [← Equiv.sum_comp τ (fun i => ∑ j, Complex.normSq (B i j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Equiv.sum_comp τ (fun j => Complex.normSq (B (τ i) j))
    rw [e]
  constructor
  · intro h τ
    have := h τ
    rw [hE, hE] at this
    linarith
  · intro h τ
    rw [hE, hE]
    have := h τ
    linarith

