import OMAStatements.S_mo_208109
import Mathlib

namespace OMA.X_mo_208109
open Matrix

theorem sum_sq_eig {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : A.IsHermitian) : ∑ i, hA.eigenvalues i ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  have hB := hA.conjStarAlgAut_star_eigenvectorUnitary
  set u := hA.eigenvectorUnitary
  have key : (diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
      diagonal (RCLike.ofReal ∘ hA.eigenvalues) : Matrix n n ℝ).trace = (A * A).trace := by
    rw [← hB, ← map_mul, Unitary.conjStarAlgAut_apply, trace_mul_comm, ← mul_assoc]
    simp
  rw [diagonal_mul_diagonal, trace_diagonal] at key
  have hs : ∀ i j, A j i = A i j := fun i j => by
    have := congrFun (congrFun hA i) j
    simpa using this
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id] at key
  rw [show ∑ i, hA.eigenvalues i ^ 2 = ∑ i, hA.eigenvalues i * hA.eigenvalues i by
    simp [sq], key, trace]
  simp only [diag_apply, mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs i j, sq]

end OMA.X_mo_208109

open OMA.S_mo_208109 in
theorem OMA.solution : type_of% @OMA.S_mo_208109.main := by
  intro n d x
  have hDs : (D x).IsHermitian := by
    ext i j
    simp [D, dist_comm]
  have hHs : (H x).IsHermitian := by
    ext i j
    simp [H, dist_comm]
  refine ⟨hDs, hHs, ?_⟩
  simp only
  rw [OMA.X_mo_208109.sum_sq_eig _ hDs, OMA.X_mo_208109.sum_sq_eig _ hHs]
  simp only [D, H, Matrix.of_apply]
  set a : Fin n → Fin n → ℝ := fun i j => dist (x i) (x j) ^ 2 with ha
  have ha0 : ∀ i j, 0 ≤ a i j := fun i j => by positivity
  have e4 : ∀ i j, (dist (x i) (x j) ^ 2) ^ 2 = a i j ^ 2 := fun i j => rfl
  simp only [e4]
  refine ⟨trivial, ?_, ?_⟩
  · set S := ∑ i, ∑ j, a i j
    have hle : ∀ i j, a i j ≤ S := fun i j =>
      (Finset.single_le_sum (f := fun j => a i j) (fun j _ => ha0 i j) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, a i j)
          (fun i _ => Finset.sum_nonneg fun j _ => ha0 i j) (Finset.mem_univ i))
    calc ∑ i, ∑ j, a i j ^ 2 ≤ ∑ i, ∑ j, a i j * S :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_left (hle i j) (ha0 i j)
      _ = S ^ 2 := by rw [sq, Finset.sum_mul]; simp [Finset.sum_mul]
  · calc (∑ i, ∑ j, a i j) ^ 2 ≤ (n : ℝ) * ∑ i, (∑ j, a i j) ^ 2 := by
          simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ∑ j, a i j)
      _ ≤ (n : ℝ) * ∑ i, ((n : ℝ) * ∑ j, a i j ^ 2) := by
          gcongr with i
          simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => a i j)
      _ = (n : ℝ) ^ 2 * ∑ i, ∑ j, a i j ^ 2 := by rw [← Finset.mul_sum]; ring
