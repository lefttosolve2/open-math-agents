import OMAStatements.S_arxiv_1809_01279
import Mathlib

-- Proof of pending statement arxiv-1809.01279 (pull request 142378), verified faithful against
-- Huang, Mukhin, Vicedo, and Young, The solutions of gl(M|N) Bethe ansatz equation and
-- rational pseudodifferential operators, Lemma 6.1.

open OMA.S_arxiv_1809_01279 Polynomial
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01279.main := by
  intro n d z _ s i j hij w hzero
  dsimp only
  have hij_ne : i ≠ j := fun h => by subst h; omega
  constructor
  · intro heq
    funext a
    unfold weightPolynomial reflectedWeights
    simp [heq]
  · intro hne
    have hz := hzero hne
    refine ⟨?_, ?_, ?_⟩
    · unfold weightPolynomial reflectedWeights
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [if_neg hne, if_pos rfl, pow_add]
    · unfold weightPolynomial reflectedWeights
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [if_neg hne, if_neg hij_ne.symm, if_pos rfl, ← pow_add]
      congr 1
      dsimp only
      unfold shift
      by_cases hsum : w i k + w j k = 0
      · simp only [hsum, ↓reduceIte]; omega
      · have hwi : 1 ≤ w i k := by
          by_contra h0
          have hwi0 : w i k = 0 := by omega
          have hwj0 : w j k = 0 := hz k hwi0
          omega
        simp only [hsum, ↓reduceIte]; omega
    · intro a hai haj
      unfold weightPolynomial reflectedWeights
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [if_neg hne, if_neg hai, if_neg haj]
