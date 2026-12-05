import OMAStatements.S_mo_105711
import Mathlib

/-!
The determinant works. Conversely, every matrix over a field is a product of transvections,
a diagonal matrix and transvections, so any such `F` agrees with the determinant.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_105711.main := by
  intro K _ n
  refine ⟨det, ⟨fun d => det_diagonal, fun t A =>
    ⟨by rw [det_mul, t.det, one_mul], by rw [det_mul, t.det, mul_one]⟩⟩, ?_⟩
  rintro F ⟨hd, ht⟩
  have hL : ∀ (L : List (TransvectionStruct (Fin n) K)) (M : Matrix (Fin n) (Fin n) K),
      F ((L.map TransvectionStruct.toMatrix).prod * M) = F M := by
    intro L
    induction L with
    | nil => intro M; simp
    | cons t L ih => intro M; rw [List.map_cons, List.prod_cons, mul_assoc, (ht t _).1, ih]
  have hR : ∀ (L : List (TransvectionStruct (Fin n) K)) (M : Matrix (Fin n) (Fin n) K),
      F (M * (L.map TransvectionStruct.toMatrix).prod) = F M := by
    intro L
    induction L with
    | nil => intro M; simp
    | cons t L ih => intro M; rw [List.map_cons, List.prod_cons, ← mul_assoc, ih, (ht t M).2]
  funext A
  obtain ⟨L, L', D, rfl⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  rw [hR, hL, hd, det_mul, det_mul, TransvectionStruct.det_toMatrix_prod,
    TransvectionStruct.det_toMatrix_prod, det_diagonal, one_mul, mul_one]
