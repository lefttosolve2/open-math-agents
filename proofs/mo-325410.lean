import OMAStatements.S_mo_325410
import Mathlib

lemma OMA.aux325410_sel {m n : ℕ} (e : Fin n ↪ Fin m) (A : Matrix (Fin m) (Fin m) ℂ) :
    A.conjTranspose * OMA.S_mo_325410.selected e * A =
      (OMA.S_mo_325410.rows e A).conjTranspose * OMA.S_mo_325410.rows e A := by
  classical
  have hs : OMA.S_mo_325410.selected e =
      Matrix.diagonal (fun i => if i ∈ Finset.univ.map e then (1 : ℂ) else 0) := by
    unfold OMA.S_mo_325410.selected
    congr 1; funext i
    simp
  rw [hs]
  ext j k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, OMA.S_mo_325410.rows]
  simp_rw [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_map]

theorem OMA.solution : type_of% @OMA.S_mo_325410.main := by
  intro m n e A d C U
  have hC : C = U.conjTranspose * U + Matrix.diagonal (fun i => (d i : ℂ)) := by
    simp only [C, U]; rw [OMA.aux325410_sel]
  have part1 : ∀ t : ℂ, (∀ i, t ≠ (d i : ℂ)) →
      C.charpoly.eval t = (∏ i, (t - (d i : ℂ))) *
        (1 - U * Matrix.diagonal (fun i => (t - (d i : ℂ))⁻¹) * U.conjTranspose).det := by
    intro t ht
    rw [Matrix.eval_charpoly, hC]
    set X := Matrix.diagonal (fun i => t - (d i : ℂ))
    set Y := Matrix.diagonal (fun i => (t - (d i : ℂ))⁻¹)
    have hXY : X * Y = 1 := by
      simp only [X, Y, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]
      congr 1; funext i
      exact mul_inv_cancel₀ (sub_ne_zero.2 (ht i))
    have h1 : Matrix.scalar (Fin m) t - (U.conjTranspose * U + Matrix.diagonal (fun i => (d i : ℂ)))
        = X * (1 - (Y * U.conjTranspose) * U) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hXY,
        Matrix.one_mul]
      have : Matrix.scalar (Fin m) t = Matrix.diagonal (fun _ => t) := rfl
      rw [this]
      simp only [X]
      rw [show (Matrix.diagonal fun i => t - (d i : ℂ)) = Matrix.diagonal (fun _ => t) -
        Matrix.diagonal (fun i => (d i : ℂ)) from (Matrix.diagonal_sub _ _).symm]
      abel
    rw [h1, Matrix.det_mul, Matrix.det_one_sub_mul_comm, Matrix.det_diagonal, Matrix.mul_assoc]
  refine ⟨part1, ?_⟩
  intro p hp
  apply Polynomial.eq_of_infinite_eval_eq
  have hfin : (Set.range (fun i => (d i : ℂ))).Finite := Set.finite_range _
  refine hfin.infinite_compl.mono ?_
  intro t ht
  have ht' : ∀ i, t ≠ (d i : ℂ) := by
    intro i h; exact ht ⟨i, h.symm⟩
  simp only [Set.mem_ofPred_eq]
  rw [hp t ht', part1 t ht']
