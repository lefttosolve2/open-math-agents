import OMAStatements.S_mo_105711
open Matrix
open OMA.S_mo_105711
namespace OMAAux_S_mo_105711

theorem main_aux : ∀ (K : Type*) [Field K] (n : ℕ),
  ∃! F : Matrix (Fin n) (Fin n) K → K,
    (∀ d : Fin n → K, F (diagonal d) = ∏ i, d i) ∧
    ∀ (t : TransvectionStruct (Fin n) K) (A : Matrix (Fin n) (Fin n) K),
      F (t.toMatrix * A) = F A ∧ F (A * t.toMatrix) = F A  := by
  intro K _ n
  have base : ∀ F : Matrix (Fin n) (Fin n) K → K,
      (∀ d : Fin n → K, F (diagonal d) = ∏ i, d i) →
      (∀ (t : TransvectionStruct (Fin n) K) (A : Matrix (Fin n) (Fin n) K),
        F (t.toMatrix * A) = F A ∧ F (A * t.toMatrix) = F A) → ∀ A, F A = F (diagonal 1) * 0 + F A := by
    intro F _ _ A
    rw [mul_zero, zero_add]
  have left : ∀ F : Matrix (Fin n) (Fin n) K → K,
      (∀ (t : TransvectionStruct (Fin n) K) (A : Matrix (Fin n) (Fin n) K), F (t.toMatrix * A) = F A) →
      ∀ (L : List (TransvectionStruct (Fin n) K)) (A : Matrix (Fin n) (Fin n) K),
        F ((L.map TransvectionStruct.toMatrix).prod * A) = F A := by
    intro F h L
    induction L with
    | nil => intro A; rw [List.map_nil, List.prod_nil, one_mul]
    | cons t L ih => intro A; rw [List.map_cons, List.prod_cons, mul_assoc, h, ih]
  have right : ∀ F : Matrix (Fin n) (Fin n) K → K,
      (∀ (t : TransvectionStruct (Fin n) K) (A : Matrix (Fin n) (Fin n) K), F (A * t.toMatrix) = F A) →
      ∀ (L : List (TransvectionStruct (Fin n) K)) (A : Matrix (Fin n) (Fin n) K),
        F (A * (L.map TransvectionStruct.toMatrix).prod) = F A := by
    intro F h L
    induction L with
    | nil => intro A; rw [List.map_nil, List.prod_nil, mul_one]
    | cons t L ih => intro A; rw [List.map_cons, List.prod_cons, ← mul_assoc, ih, h]
  have unique : ∀ F : Matrix (Fin n) (Fin n) K → K,
      (∀ d : Fin n → K, F (diagonal d) = ∏ i, d i) →
      (∀ (t : TransvectionStruct (Fin n) K) (A : Matrix (Fin n) (Fin n) K),
        F (t.toMatrix * A) = F A ∧ F (A * t.toMatrix) = F A) →
      ∀ A, ∀ (L L' : List (TransvectionStruct (Fin n) K)) (D : Fin n → K),
        A = (L.map TransvectionStruct.toMatrix).prod * diagonal D * (L'.map TransvectionStruct.toMatrix).prod →
        F A = ∏ i, D i := by
    intro F hd ht A L L' D e
    rw [e, right F (fun t A => (ht t A).2), left F (fun t A => (ht t A).1), hd]
  have detP : (∀ d : Fin n → K, det (diagonal d) = ∏ i, d i) ∧
      ∀ (t : TransvectionStruct (Fin n) K) (A : Matrix (Fin n) (Fin n) K),
        det (t.toMatrix * A) = det A ∧ det (A * t.toMatrix) = det A := by
    refine ⟨fun d => det_diagonal, fun t A => ?_⟩
    rw [det_mul, det_mul, TransvectionStruct.det, one_mul, mul_one]
    exact ⟨rfl, rfl⟩
  refine ⟨det, detP, fun F hF => ?_⟩
  funext A
  obtain ⟨L, L', D, e⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  rw [unique F hF.1 hF.2 A L L' D e, unique det detP.1 detP.2 A L L' D e]
end OMAAux_S_mo_105711

theorem OMA.solution : type_of% @OMA.S_mo_105711.main := by exact @OMAAux_S_mo_105711.main_aux
