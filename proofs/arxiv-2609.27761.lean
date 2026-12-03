import OMAStatements.S_arxiv_2609_27761

namespace OMA.Aux2609_27761

variable {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℂ)

def I (X : Matrix (Fin n) (Fin n) ℂ) (X' : Matrix (Fin m) (Fin m) ℂ) : Prop := T * X = X' * T

theorem I_one : I T 1 1 := by simp [I]

theorem I_add {X Y X' Y'} (h1 : I T X X') (h2 : I T Y Y') : I T (X + Y) (X' + Y') := by
  unfold I at *; rw [Matrix.mul_add, Matrix.add_mul, h1, h2]

theorem I_sub {X Y X' Y'} (h1 : I T X X') (h2 : I T Y Y') : I T (X - Y) (X' - Y') := by
  unfold I at *; rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]

theorem I_mul {X Y X' Y'} (h1 : I T X X') (h2 : I T Y Y') : I T (X * Y) (X' * Y') := by
  unfold I at *; rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, Matrix.mul_assoc]

theorem I_smul {X X'} (c : ℝ) (h1 : I T X X') : I T (c • X) (c • X') := by
  unfold I at *; rw [Matrix.mul_smul, h1, Matrix.smul_mul]

theorem I_inv {X X'} (h1 : I T X X') (hX : IsUnit X.det) (hX' : IsUnit X'.det) :
    I T X⁻¹ X'⁻¹ := by
  unfold I at *
  calc T * X⁻¹ = X'⁻¹ * X' * T * X⁻¹ := by rw [Matrix.nonsing_inv_mul _ hX', Matrix.one_mul]
    _ = X'⁻¹ * (T * X) * X⁻¹ := by rw [h1, Matrix.mul_assoc X'⁻¹]
    _ = X'⁻¹ * T := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hX, Matrix.mul_one]

end OMA.Aux2609_27761

open OMA.S_arxiv_2609_27761 OMA.Aux2609_27761 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27761.main := by
  intro m n h A B A' B' T hA hB hdm hdm' hdf hdf'
  have iA : I T A A' := hA
  have iB : I T B B' := hB
  have iAB := I_add T iA iB
  have iML : I T (midpointLeft h A B) (midpointLeft h A' B') :=
    I_add T (I_sub T (I_one T) (I_smul T _ iB)) (I_smul T _ (I_mul T iB iAB))
  have iMR : I T (midpointRight h A B) (midpointRight h A' B') :=
    I_add T (I_add T (I_one T) (I_smul T _ iA)) (I_smul T _ (I_mul T iA iAB))
  have iM : I T (midpoint h A B) (midpoint h A' B') :=
    I_mul T (I_inv T iML hdm hdm') iMR
  have iFL : I T (finalLeft h A B) (finalLeft h A' B') :=
    I_add T (I_sub T (I_one T) (I_smul T _ iB)) (I_smul T _ (I_mul T iB iAB))
  exact I_mul T (I_inv T iFL hdf hdf')
    (I_add T (I_add T (I_add T (I_one T) (I_smul T _ iA)) (I_smul T _ (I_mul T iA iAB)))
      (I_smul T _ (I_mul T (I_mul T (I_sub T iA iB) iAB) iM)))
