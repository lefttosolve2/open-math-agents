import OMAStatements.S_mo_105711
import Mathlib
open Matrix
open scoped BigOperators
 theorem OMA.solution : type_of% @OMA.S_mo_105711.main := by
  intro K hK n
  classical
  let F : Matrix (Fin n) (Fin n) K → K := Matrix.det
  refine ⟨F, ?_, ?_⟩
  · constructor
    · intro d
      simp [F]
    · intro t A
      constructor <;> simp [F, Matrix.det_mul]
  · intro G hG
    funext A
    obtain ⟨L, L', d, hA⟩ := Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal A
    have left : ∀ (xs : List (TransvectionStruct (Fin n) K)) (B : Matrix (Fin n) (Fin n) K),
        G ((xs.map TransvectionStruct.toMatrix).prod * B) = G B := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        intro B
        simp only [List.map_cons, List.prod_cons]
        rw [Matrix.mul_assoc]
        rw [(hG.2 x ((List.map TransvectionStruct.toMatrix xs).prod * B)).1]
        exact ih B
    have right : ∀ (xs : List (TransvectionStruct (Fin n) K)) (B : Matrix (Fin n) (Fin n) K),
        G (B * (xs.map TransvectionStruct.toMatrix).prod) = G B := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        intro B
        simp only [List.map_cons, List.prod_cons]
        rw [← Matrix.mul_assoc]
        rw [ih (B * x.toMatrix)]
        exact (hG.2 x B).2
    have hdet : F A = ∏ i, d i := by
      have hh := congrArg Matrix.det hA
      simpa [F, Matrix.det_mul] using hh
    calc
      G A = G (A * (L'.map TransvectionStruct.toMatrix).prod) := (right L' A).symm
      _ = G ((L.map TransvectionStruct.toMatrix).prod * (A * (L'.map TransvectionStruct.toMatrix).prod)) :=
        (left L (A * (L'.map TransvectionStruct.toMatrix).prod)).symm
      _ = G (diagonal d) := by simpa [Matrix.mul_assoc] using congrArg G hA
      _ = F A := by rw [hG.1 d, hdet]
