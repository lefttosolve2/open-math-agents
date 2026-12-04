import OMAStatements.S_arxiv_1809_01279

open Polynomial OMA.S_arxiv_1809_01279

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01279.main := by
  intro n d z _ s i j hij w h0
  dsimp only
  have hne : i ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    omega
  constructor
  · intro heq
    funext a
    unfold weightPolynomial reflectedWeights
    simp [heq]
  · intro hneq
    refine ⟨?_, ?_, ?_⟩
    · unfold weightPolynomial reflectedWeights
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [hneq, pow_add]
    · unfold weightPolynomial reflectedWeights
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [if_neg hneq, if_neg hne.symm, if_pos rfl, ← pow_add]
      congr 1
      by_cases hwi : w i k = 0
      · have hwj : w j k = 0 := h0 hneq k hwi
        simp [shift, hwi, hwj]
      · have hsh : shift (w i k) (w j k) = 1 := by
          unfold shift
          rw [if_neg (by omega)]
        rw [hsh]
        simp only [↓reduceIte]
        omega
    · intro a hai haj
      unfold weightPolynomial reflectedWeights
      simp [hneq, hai, haj]
