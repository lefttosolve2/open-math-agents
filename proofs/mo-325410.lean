import OMAStatements.S_mo_325410
import Mathlib

namespace OMA.P_mo_325410

open Matrix OMA.S_mo_325410

lemma key {m n : ℕ} (e : Fin n ↪ Fin m) (A : Matrix (Fin m) (Fin m) ℂ) :
    Aᴴ * selected e * A = (rows e A)ᴴ * rows e A := by
  classical
  ext j k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [selected, Matrix.mul_diagonal, Matrix.conjTranspose_apply, rows]
  rw [← Finset.sum_map Finset.univ e (fun i => star (A i j) * A i k)]
  symm
  apply Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _)
  · intro x hx
    have hx' : x ∉ Set.range e := by
      intro h
      obtain ⟨l, rfl⟩ := h
      simp at hx
    simp [hx']
  · intro x hx
    have hx' : x ∈ Set.range e := by
      simp only [Finset.mem_map, Finset.mem_univ, true_and] at hx
      exact hx
    simp [hx']

lemma part1 {m n : ℕ} (U : Matrix (Fin n) (Fin m) ℂ) (d : Fin m → ℝ) (t : ℂ)
    (ht : ∀ i, t ≠ (d i : ℂ)) :
    (Uᴴ * U + diagonal (fun i => (d i : ℂ))).charpoly.eval t = (∏ i, (t - (d i : ℂ))) *
      (1 - U * diagonal (fun i => (t - (d i : ℂ))⁻¹) * Uᴴ).det := by
  have hT : diagonal (fun i => t - (d i : ℂ)) * diagonal (fun i => (t - (d i : ℂ))⁻¹)
      = (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (sub_ne_zero.mpr (ht i))
  have h2 : (diagonal (fun i => t - (d i : ℂ)) : Matrix (Fin m) (Fin m) ℂ)
      = diagonal (fun _ => t) - diagonal (fun i => (d i : ℂ)) :=
    (Matrix.diagonal_sub _ _).symm
  have h1 : Matrix.scalar (Fin m) t - (Uᴴ * U + diagonal (fun i => (d i : ℂ))) =
      diagonal (fun i => t - (d i : ℂ)) *
        (1 - (diagonal (fun i => (t - (d i : ℂ))⁻¹) * Uᴴ) * U) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hT,
      Matrix.one_mul, Matrix.scalar_apply, h2]
    abel
  rw [Matrix.eval_charpoly, h1, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_one_sub_mul_comm, Matrix.mul_assoc]

end OMA.P_mo_325410

theorem OMA.solution : type_of% @OMA.S_mo_325410.main := by
  intro m n e A d C U
  have hC : C = U.conjTranspose * U + Matrix.diagonal (fun i => (d i : ℂ)) := by
    show A.conjTranspose * OMA.S_mo_325410.selected e * A + Matrix.diagonal (fun i => (d i : ℂ)) = _
    rw [OMA.P_mo_325410.key]
  have h1 : ∀ t : ℂ, (∀ i, t ≠ (d i : ℂ)) →
      C.charpoly.eval t = (∏ i, (t - (d i : ℂ))) *
        (1 - U * Matrix.diagonal (fun i => (t - (d i : ℂ))⁻¹) * U.conjTranspose).det := by
    intro t ht
    rw [hC]
    exact OMA.P_mo_325410.part1 U d t ht
  refine ⟨h1, fun p hp => ?_⟩
  apply Polynomial.eq_of_infinite_eval_eq
  have hinf : (Set.range (fun i => (d i : ℂ)))ᶜ.Infinite :=
    (Set.finite_range _).infinite_compl
  refine hinf.mono ?_
  intro t ht
  have ht' : ∀ i, t ≠ (d i : ℂ) := by
    intro i h
    exact ht ⟨i, h.symm⟩
  show Polynomial.eval t p = Polynomial.eval t C.charpoly
  rw [hp t ht', h1 t ht']
