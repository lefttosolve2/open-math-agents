import OMAStatements.S_arxiv_2609_27761
import Mathlib

open OMA.S_arxiv_2609_27761 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27761.main := by
  intro m n h A B A' B' T hA hB hL hL' hF hF'
  have hA' : ∀ M : Matrix (Fin n) (Fin n) ℂ, T * (A * M) = A' * (T * M) := by
    intro M
    rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc]
  have hB' : ∀ M : Matrix (Fin n) (Fin n) ℂ, T * (B * M) = B' * (T * M) := by
    intro M
    rw [← Matrix.mul_assoc, hB, Matrix.mul_assoc]
  have inv : ∀ (L : Matrix (Fin n) (Fin n) ℂ) (L' : Matrix (Fin m) (Fin m) ℂ),
      IsUnit L.det → IsUnit L'.det → T * L = L' * T → T * L⁻¹ = L'⁻¹ * T := by
    intro L L' h1 h2 hTL
    calc T * L⁻¹ = L'⁻¹ * (L' * T) * L⁻¹ := by
          rw [← Matrix.mul_assoc L'⁻¹, Matrix.nonsing_inv_mul _ h2, Matrix.one_mul]
      _ = L'⁻¹ * (T * L) * L⁻¹ := by rw [hTL]
      _ = L'⁻¹ * T := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h1, Matrix.mul_one]
  have e1 : T * midpointLeft h A B = midpointLeft h A' B' * T := by
    simp only [midpointLeft, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc,
      hA', hB', hA, hB]
  have e2 : T * midpointRight h A B = midpointRight h A' B' * T := by
    simp only [midpointRight, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc,
      hA', hB', hA, hB]
  have e3 : T * finalLeft h A B = finalLeft h A' B' * T := by
    simp only [finalLeft, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc,
      hA', hB', hA, hB]
  have hM : T * OMA.S_arxiv_2609_27761.midpoint h A B = OMA.S_arxiv_2609_27761.midpoint h A' B' * T := by
    simp only [OMA.S_arxiv_2609_27761.midpoint]
    rw [← Matrix.mul_assoc, inv _ _ hL hL' e1, Matrix.mul_assoc, e2, Matrix.mul_assoc]
  have e4 : T * (1 + h • A + (h ^ 2 / 6) • (A * (A + B)) +
        (h ^ 2 / 3) • ((A - B) * (A + B) * OMA.S_arxiv_2609_27761.midpoint h A B)) =
      (1 + h • A' + (h ^ 2 / 6) • (A' * (A' + B')) +
        (h ^ 2 / 3) • ((A' - B') * (A' + B') * OMA.S_arxiv_2609_27761.midpoint h A' B')) * T := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc,
      hA', hB', hA, hB, hM]
  simp only [step]
  rw [← Matrix.mul_assoc, inv _ _ hF hF' e3, Matrix.mul_assoc, e4]
  simp only [Matrix.mul_assoc]
