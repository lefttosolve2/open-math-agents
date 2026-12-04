import OMAStatements.S_mo_292758
import Mathlib

/-!
Let `D` be the block diagonal matrix with blocks `j`, so `J = e D`. Since `e` is a ring
isomorphism and `j * j = -1`, `J * J = -1`; transposition of `e M` is `e` of the blockwise
transpose of `Mᵀ`, which gives `Jᵀ = -J`. The quaternionic adjoint is `-(D * Mᵀ' * D)`, so
`e (A†) = -(J * (e A)ᵀ * J)`, and `A * A† = 1` becomes `-(e A * J * (e A)ᵀ * J) = 1`,
which is equivalent to `e A * J * (e A)ᵀ = J` because `J * J = -1`.
-/

open Matrix in
open OMA.S_mo_292758 in
theorem OMA.solution : type_of% @OMA.S_mo_292758.main := by
  intro K _ n A e J
  have hjj : j K * j K = -1 := by
    rw [j, Matrix.mul_fin_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  have hjT : (j K)ᵀ = -j K := by
    rw [j]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  have hJ : J = e (diagonal fun _ => j K) := rfl
  have he1 : (diagonal fun _ : Fin n => (-1 : Matrix (Fin 2) (Fin 2) K)) = -1 := by
    rw [← (diagonal_one : (diagonal fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) K)) = 1),
      diagonal_neg]
  have hJJ : J * J = -1 := by
    rw [hJ, ← map_mul, diagonal_mul_diagonal, hjj, he1, map_neg, map_one]
  have hTr : (e A)ᵀ = e (Aᵀ.map transpose) := rfl
  have hb : quaternionAdjoint A =
      -((diagonal fun _ => j K) * Aᵀ.map transpose * (diagonal fun _ => j K)) := by
    refine Matrix.ext fun i k => ?_
    simp only [quaternionAdjoint, quaternionConj, Matrix.neg_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.map_apply, Matrix.transpose_apply, neg_mul]
  have hadj : e (quaternionAdjoint A) = -(J * e (Aᵀ.map transpose) * J) := by
    rw [hb, map_neg, map_mul, map_mul, ← hJ]
  refine ⟨hJJ, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, a⟩ := x
    show (diagonal fun _ => j K) i i a a = 0
    rw [diagonal_apply_eq, j]
    fin_cases a <;> simp
  · rw [hJ]
    rw [show (e (diagonal fun _ => j K))ᵀ =
        e ((diagonal fun _ : Fin n => j K)ᵀ.map transpose) from rfl,
      diagonal_transpose, diagonal_map transpose_zero, hjT, ← diagonal_neg, map_neg]
  · rw [hTr]
    constructor
    · intro h
      have h2 : e A * e (quaternionAdjoint A) = 1 := by rw [← map_mul, h, map_one]
      rw [hadj] at h2
      calc e A * J * e (Aᵀ.map transpose)
          = e A * J * e (Aᵀ.map transpose) * (-(J * J)) := by rw [hJJ, neg_neg, mul_one]
        _ = (e A * -(J * e (Aᵀ.map transpose) * J)) * J := by noncomm_ring
        _ = J := by rw [h2, one_mul]
    · intro h
      apply e.injective
      rw [map_mul, map_one, hadj]
      calc e A * -(J * e (Aᵀ.map transpose) * J)
          = -(e A * J * e (Aᵀ.map transpose) * J) := by noncomm_ring
        _ = 1 := by rw [h, hJJ, neg_neg]
