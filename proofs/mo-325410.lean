import OMAStatements.S_mo_325410
import Mathlib

namespace P14mo325410
open OMA.S_mo_325410 Matrix

theorem gram {m n : ℕ} (e : Fin n ↪ Fin m) (A : Matrix (Fin m) (Fin m) ℂ) :
    Aᴴ * selected e * A = (rows e A)ᴴ * rows e A := by
  classical
  ext j k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [selected, Matrix.mul_diagonal, Matrix.conjTranspose_apply, rows]
  have h1 : ∀ i : Fin m, star (A i j) * (if i ∈ Set.range e then (1 : ℂ) else 0) * A i k =
      if i ∈ Set.range e then star (A i j) * A i k else 0 := by
    intro i
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have h2 : Finset.univ.filter (fun i : Fin m => i ∈ Set.range e) = Finset.univ.map e := by
    ext i
    simp [Set.mem_range]
  rw [h2, Finset.sum_map]

theorem part1 {m n : ℕ} (e : Fin n ↪ Fin m) (A : Matrix (Fin m) (Fin m) ℂ) (d : Fin m → ℝ)
    (t : ℂ) (ht : ∀ i, t ≠ (d i : ℂ)) :
    (Aᴴ * selected e * A + diagonal (fun i => (d i : ℂ))).charpoly.eval t =
      (∏ i, (t - (d i : ℂ))) *
        (1 - rows e A * diagonal (fun i => (t - (d i : ℂ))⁻¹) * (rows e A)ᴴ).det := by
  rw [Matrix.eval_charpoly, gram]
  set U := rows e A
  set Λ : Matrix (Fin m) (Fin m) ℂ := diagonal (fun i => t - (d i : ℂ))
  set Λi : Matrix (Fin m) (Fin m) ℂ := diagonal (fun i => (t - (d i : ℂ))⁻¹)
  have hΛ : Λ * Λi = 1 := by
    simp only [Λ, Λi, diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (sub_ne_zero.mpr (ht i))
  have h1 : Matrix.scalar (Fin m) t - (Uᴴ * U + diagonal (fun i => (d i : ℂ))) = Λ - Uᴴ * U := by
    ext i j
    simp only [Λ, Matrix.sub_apply, Matrix.add_apply, Matrix.scalar_apply, diagonal_apply]
    split_ifs <;> ring
  have h2 : Λ - Uᴴ * U = Λ * (1 - (Λi * Uᴴ) * U) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hΛ, Matrix.one_mul]
  rw [h1, h2, det_mul, det_one_sub_mul_comm, det_diagonal, Matrix.mul_assoc]

end P14mo325410

open P14mo325410 OMA.S_mo_325410 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_325410.main := by
  intro m n e A d
  simp only
  refine ⟨fun t ht => part1 e A d t ht, ?_⟩
  intro p hp
  apply Polynomial.eq_of_infinite_eval_eq
  have hfin : (Set.range (fun i => (d i : ℂ))).Finite := Set.finite_range _
  apply (hfin.infinite_compl).mono
  intro t ht
  have ht' : ∀ i, t ≠ (d i : ℂ) := by
    intro i h
    exact ht ⟨i, h.symm⟩
  show Polynomial.eval t p = Polynomial.eval t _
  rw [hp t ht', part1 e A d t ht']
