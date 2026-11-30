import OMAStatements.S_arxiv_2609_27761
import Mathlib

open OMA.S_arxiv_2609_27761

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27761.main := by
  intro m n h A B A' B' T hA hB hML hML' hFL hFL'
  have hinv_intertwine : ∀ (X : Square n) (X' : Square m),
      T * X = X' * T → IsUnit X.det → IsUnit X'.det → T * X⁻¹ = X'⁻¹ * T := by
    intro X X' hX huX huX'
    calc T * X⁻¹ = (1 : Square m) * (T * X⁻¹) := (Matrix.one_mul _).symm
      _ = (X'⁻¹ * X') * (T * X⁻¹) := by rw [Matrix.nonsing_inv_mul X' huX']
      _ = X'⁻¹ * ((X' * T) * X⁻¹) := by simp only [Matrix.mul_assoc]
      _ = X'⁻¹ * ((T * X) * X⁻¹) := by rw [← hX]
      _ = X'⁻¹ * (T * (X * X⁻¹)) := by simp only [Matrix.mul_assoc]
      _ = X'⁻¹ * (T * (1 : Square n)) := by rw [Matrix.mul_nonsing_inv X huX]
      _ = X'⁻¹ * T := by rw [Matrix.mul_one]
  have hAB : T * (A + B) = (A' + B') * T := by
    rw [Matrix.mul_add, Matrix.add_mul, hA, hB]
  have hAsB : T * (A - B) = (A' - B') * T := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hA, hB]
  have hBAB : T * (B * (A + B)) = (B' * (A' + B')) * T := by
    rw [← Matrix.mul_assoc, hB, Matrix.mul_assoc, hAB, ← Matrix.mul_assoc]
  have hAAB : T * (A * (A + B)) = (A' * (A' + B')) * T := by
    rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hAB, ← Matrix.mul_assoc]
  have hML_eq : T * midpointLeft h A B = midpointLeft h A' B' * T := by
    dsimp only [midpointLeft]
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, hB, hBAB]
  have hMR_eq : T * midpointRight h A B = midpointRight h A' B' * T := by
    dsimp only [midpointRight]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, hA, hAAB]
  have hMid_eq : T * OMA.S_arxiv_2609_27761.midpoint h A B =
      OMA.S_arxiv_2609_27761.midpoint h A' B' * T := by
    dsimp only [OMA.S_arxiv_2609_27761.midpoint]
    rw [← Matrix.mul_assoc, hinv_intertwine _ _ hML_eq hML hML', Matrix.mul_assoc, hMR_eq,
      ← Matrix.mul_assoc]
  have hFL_eq : T * finalLeft h A B = finalLeft h A' B' * T := by
    dsimp only [finalLeft]
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, hB, hBAB]
  have hRHS_eq : T * (1 + h • A + (h ^ 2 / 6) • (A * (A + B)) +
      (h ^ 2 / 3) • ((A - B) * (A + B) * OMA.S_arxiv_2609_27761.midpoint h A B)) =
      (1 + h • A' + (h ^ 2 / 6) • (A' * (A' + B')) +
      (h ^ 2 / 3) • ((A' - B') * (A' + B') * OMA.S_arxiv_2609_27761.midpoint h A' B')) * T := by
    have hprod : T * ((A - B) * (A + B) * OMA.S_arxiv_2609_27761.midpoint h A B) =
        ((A' - B') * (A' + B') * OMA.S_arxiv_2609_27761.midpoint h A' B') * T := by
      calc T * ((A - B) * (A + B) * OMA.S_arxiv_2609_27761.midpoint h A B)
          = (T * (A - B)) * (A + B) * OMA.S_arxiv_2609_27761.midpoint h A B := by
            simp only [Matrix.mul_assoc]
        _ = (A' - B') * (T * (A + B)) * OMA.S_arxiv_2609_27761.midpoint h A B := by
            rw [hAsB]; simp only [Matrix.mul_assoc]
        _ = (A' - B') * (A' + B') * (T * OMA.S_arxiv_2609_27761.midpoint h A B) := by
            rw [hAB]; simp only [Matrix.mul_assoc]
        _ = ((A' - B') * (A' + B') * OMA.S_arxiv_2609_27761.midpoint h A' B') * T := by
            rw [hMid_eq]; simp only [Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
      Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      hA, hAAB, hprod]
  dsimp only [step]
  rw [← Matrix.mul_assoc, hinv_intertwine _ _ hFL_eq hFL hFL', Matrix.mul_assoc, hRHS_eq,
    ← Matrix.mul_assoc]
