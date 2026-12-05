import OMAStatements.S_arxiv_1910_11723
import Mathlib

/-!
Partial derivatives of polynomials commute, the derivative of u_B in the direction alpha is the
constant delta, and the derivative of E f is the derivative of f plus E applied to it. Both
commutation relations then follow from the Leibniz rule.
-/

open MvPolynomial in
private lemma pderiv_comm_aux {m : ℕ} (a b : Fin m) (f : MvPolynomial (Fin m) ℝ) :
    pderiv a (pderiv b f) = pderiv b (pderiv a f) := by
  have hX : ∀ c d j : Fin m, pderiv c (pderiv d (X j : MvPolynomial (Fin m) ℝ)) = 0 := by
    intro c d j
    by_cases h : j = d
    · rw [h, pderiv_X_self, pderiv_one]
    · rw [pderiv_X_of_ne h, map_zero]
  induction f using MvPolynomial.induction_on with
  | C r => rw [pderiv_C, pderiv_C, map_zero, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j ih =>
    simp only [pderiv_mul, map_add, ih, hX]
    ring

open MvPolynomial in
private lemma pderiv_uSum_aux {m : ℕ} (α : Fin m) (B : Finset (Fin m)) :
    pderiv α (OMA.S_arxiv_1910_11723.uSum B) = C (OMA.S_arxiv_1910_11723.delta α B) := by
  unfold OMA.S_arxiv_1910_11723.uSum OMA.S_arxiv_1910_11723.delta
  rw [map_sum]
  by_cases h : α ∈ B
  · rw [if_pos h, map_one, Finset.sum_eq_single α]
    · exact pderiv_X_self α
    · intro i _ hi
      exact pderiv_X_of_ne hi
    · intro h'
      exact absurd h h'
  · rw [if_neg h, map_zero]
    refine Finset.sum_eq_zero fun i hi => pderiv_X_of_ne ?_
    rintro rfl
    exact h hi

open MvPolynomial in
private lemma pderiv_Eop_aux {m : ℕ} (k : ℝ) (α : Fin m) (f : MvPolynomial (Fin m) ℝ) :
    pderiv α (OMA.S_arxiv_1910_11723.Eop k f)
      = pderiv α f + OMA.S_arxiv_1910_11723.Eop k (pderiv α f) := by
  have hs : ∑ i, pderiv α (X i : MvPolynomial (Fin m) ℝ) * pderiv i f = pderiv α f := by
    rw [Finset.sum_eq_single α]
    · rw [pderiv_X_self, one_mul]
    · intro i _ hi
      rw [pderiv_X_of_ne hi, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ α) h
  have hc : ∀ i, pderiv α (X i * pderiv i f)
      = pderiv α (X i) * pderiv i f + X i * pderiv i (pderiv α f) := by
    intro i
    rw [pderiv_mul, pderiv_comm_aux α i f]
  unfold OMA.S_arxiv_1910_11723.Eop
  rw [map_sub, map_sum, pderiv_C_mul, Finset.sum_congr rfl (fun i _ => hc i),
    Finset.sum_add_distrib, hs]
  ring

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11723.main := by
  intro n k A B α f
  constructor
  · rw [pderiv_mul, pderiv_uSum_aux, pderiv_Eop_aux]
    ring
  · rw [pderiv_mul, pderiv_uSum_aux]
    ring
