import OMAStatements.S_arxiv_1809_01279
import Mathlib

open OMA.S_arxiv_1809_01279 Polynomial

/-- Huang, Mukhin, Vicedo and Young, Lemma 6.1. Each site contributes one
linear factor to the correction whenever its two multiplicities have positive sum. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01279.main := by
  classical
  intro n d z _ s i j hadj w hsupport
  dsimp only
  have hji : j ≠ i := by
    rintro rfl
    omega
  constructor
  · intro hs
    funext a
    simp [reflectedWeights, hs, weightPolynomial]
  · intro hs
    have hle (k : Fin n) : shift (w i k) (w j k) ≤ w i k := by
      by_cases hz : w i k = 0
      · simp [shift, hz, hsupport hs k hz]
      · unfold shift
        split <;> omega
    refine ⟨?_, ?_, ?_⟩
    · simp [weightPolynomial, reflectedWeights, hs, pow_add, Finset.prod_mul_distrib]
    · unfold weightPolynomial
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k _
      simp [reflectedWeights, hs, hji, ← pow_add,
        Nat.sub_add_cancel (hle k)]
    · intro a hai haj
      simp [weightPolynomial, reflectedWeights, hs, hai, haj]
