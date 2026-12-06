import OMAStatements.S_arxiv_1910_11723
import Mathlib

open MvPolynomial

namespace OMA.S_arxiv_1910_11723

private lemma pderiv_uSum {m : ℕ} (α : Fin m) (B : Finset (Fin m)) :
    pderiv α (uSum B) = C (delta α B) := by
  unfold uSum delta
  rw [map_sum]
  simp only [pderiv_X]
  split_ifs with h
  · simp [Finset.sum_ite_eq', h]
  · simp [Finset.sum_ite_eq', h]

private lemma pderiv_swap {m : ℕ} (a b : Fin m) (f : MvPolynomial (Fin m) ℝ) :
    pderiv a (pderiv b f) = pderiv b (pderiv a f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    have hz : ∀ x y : Fin m, pderiv x (pderiv y (X k : MvPolynomial (Fin m) ℝ)) = 0 := by
      intro x y
      rw [pderiv_X]
      by_cases hy : y = k <;> simp [Pi.single_apply, hy, eq_comm]
    simp only [map_add, pderiv_mul, hp, hz]
    ring

private lemma pderiv_Eop {m : ℕ} (k : ℝ) (α : Fin m) (f : MvPolynomial (Fin m) ℝ) :
    pderiv α (Eop k f) = pderiv α f + Eop k (pderiv α f) := by
  unfold Eop
  rw [map_sub, map_sum, pderiv_C_mul]
  have hsum : (∑ i : Fin m, pderiv α (X i * pderiv i f)) =
      pderiv α f + ∑ i : Fin m, X i * pderiv i (pderiv α f) := by
    have hterm : ∀ i : Fin m, pderiv α (X i * pderiv i f) =
        (if i = α then pderiv α f else 0) + X i * pderiv i (pderiv α f) := by
      intro i
      by_cases h : i = α
      · subst h
        simp [pderiv_mul, pderiv_X]
        ring
      · simp [pderiv_mul, pderiv_X, h, Ne.symm h, pderiv_swap α i]
    simp [hterm, Finset.sum_add_distrib]
  rw [hsum]
  ring

end OMA.S_arxiv_1910_11723

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11723.main := by
  intro n k A B α f
  constructor
  · rw [MvPolynomial.pderiv_mul, OMA.S_arxiv_1910_11723.pderiv_uSum, OMA.S_arxiv_1910_11723.pderiv_Eop]
    ring
  · rw [MvPolynomial.pderiv_mul, OMA.S_arxiv_1910_11723.pderiv_uSum]
    ring
