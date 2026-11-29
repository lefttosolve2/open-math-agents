import OMAStatements.S_arxiv_1811_00248
import Mathlib

namespace OMA.Proof_arxiv_1811_00248

open OMA.S_arxiv_1811_00248

private lemma coeff_4_0 : coeff 4 0 = 1 := by
  unfold coeff
  norm_num

private lemma coeff_4_1 : coeff 4 1 = 4 := by
  unfold coeff
  norm_num [Nat.choose]

private lemma coeff_4_2 : coeff 4 2 = 14 := by
  unfold coeff
  have hc : Nat.choose 8 2 = 28 := by decide
  rw [show 2 * 2 + 4 = 8 by rfl, hc]
  norm_num

private lemma coeff_4_3 : coeff 4 3 = 48 := by
  unfold coeff
  have hc : Nat.choose 10 3 = 120 := by decide
  rw [show 2 * 3 + 4 = 10 by rfl, hc]
  norm_num

private lemma coeff_4_4 : coeff 4 4 = 165 := by
  unfold coeff
  have hc : Nat.choose 12 4 = 495 := by decide
  rw [show 2 * 4 + 4 = 12 by rfl, hc]
  norm_num

private lemma hankel_4_1 : hankel 4 1 = 1 := by
  unfold hankel
  change Matrix.det (Matrix.of fun i j : Fin 1 => coeff 4 (i.val + j.val)) = 1
  rw [Matrix.det_fin_one]
  simpa using coeff_4_0

private lemma hankel_4_3 : hankel 4 3 = -2 := by
  unfold hankel
  change Matrix.det (Matrix.of fun i j : Fin 3 => coeff 4 (i.val + j.val)) = -2
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, add_zero]
  norm_num [coeff_4_0, coeff_4_1, coeff_4_2, coeff_4_3, coeff_4_4]

private theorem disproof_proof : ¬ (type_of% @OMA.S_arxiv_1811_00248.main) := by
  intro h
  have h2 := h.2 2 2 (by omega) (by omega) (by omega)
  rcases h2.2 with ⟨P, hdeg, heval⟩
  have hdeg0 : P.degree = 0 := by simpa using hdeg
  have hPconst : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_degree_eq_zero hdeg0
  have heq : P.eval (0 : ℚ) = P.eval (1 : ℚ) := by
    rw [hPconst, Polynomial.eval_C, Polynomial.eval_C]
  have h0 : P.eval (0 : ℚ) = 1 := by
    have hspec := heval 0
    simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul] at hspec
    rw [hspec, show 2 * 0 + 2 - 2 + 1 = 1 by rfl, hankel_4_1]
  have h1 : P.eval (1 : ℚ) = 2 := by
    have hspec := heval 1
    have hch : Nat.choose 2 2 = 1 := by decide
    simp only [Nat.cast_one, one_mul, hch, pow_one] at hspec
    rw [hspec, show 2 * 1 + 2 - 2 + 1 = 3 by rfl, hankel_4_3]
    norm_num
  linarith

end OMA.Proof_arxiv_1811_00248

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1811_00248.main) :=
  OMA.Proof_arxiv_1811_00248.disproof_proof
