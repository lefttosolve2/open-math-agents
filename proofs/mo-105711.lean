import OMAStatements.S_mo_105711
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_105711.main := by
  intro K _ n
  have key : ∀ G : Matrix (Fin n) (Fin n) K → K,
      (∀ d : Fin n → K, G (diagonal d) = ∏ i, d i) →
      (∀ (t : TransvectionStruct (Fin n) K) (A : Matrix (Fin n) (Fin n) K),
        G (t.toMatrix * A) = G A ∧ G (A * t.toMatrix) = G A) →
      ∀ M, G M = M.det := by
    intro G hd ht M
    obtain ⟨L, L', D, hM⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
    have hl : ∀ (L : List (TransvectionStruct (Fin n) K)) A, G ((L.map TransvectionStruct.toMatrix).prod * A) = G A := by
      intro L
      induction L with
      | nil => intro A; simp
      | cons t L ih => intro A; rw [List.map_cons, List.prod_cons, mul_assoc, (ht _ _).1, ih]
    have hr : ∀ (L : List (TransvectionStruct (Fin n) K)) A, G (A * (L.map TransvectionStruct.toMatrix).prod) = G A := by
      intro L
      induction L with
      | nil => intro A; simp
      | cons t L ih => intro A; rw [List.map_cons, List.prod_cons, ← mul_assoc, ih, (ht _ _).2]
    have hdet : M.det = ∏ i, D i := by
      rw [hM, det_mul, det_mul, det_diagonal]
      have h1 : ∀ (L : List (TransvectionStruct (Fin n) K)), ((L.map TransvectionStruct.toMatrix).prod).det = 1 := by
        intro L
        induction L with
        | nil => simp
        | cons t L ih => rw [List.map_cons, List.prod_cons, det_mul, ih, TransvectionStruct.det, one_mul]
      rw [h1, h1, one_mul, mul_one]
    rw [hdet, hM, hr, hl, hd]
  refine ⟨Matrix.det, ⟨fun d => det_diagonal, fun t A => ?_⟩, fun G hG => funext fun M => key G hG.1 hG.2 M⟩
  constructor
  · rw [det_mul, TransvectionStruct.det, one_mul]
  · rw [det_mul, TransvectionStruct.det, mul_one]
