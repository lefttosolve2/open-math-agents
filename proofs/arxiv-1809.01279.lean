import OMAStatements.S_arxiv_1809_01279

open OMA.S_arxiv_1809_01279

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01279.main := by
  intro n d z _ s i j hAdjacent w hSupport
  have hji : j ≠ i := by
    intro h
    subst j
    omega
  dsimp only
  constructor
  · intro hParity
    funext a
    simp only [weightPolynomial, reflectedWeights, if_pos hParity]
  · intro hParity
    have hExponent (k : Fin n) :
        w i k - shift (w i k) (w j k) + shift (w i k) (w j k) = w i k := by
      apply Nat.sub_add_cancel
      by_cases hw : w i k = 0
      · simp [shift, hw, hSupport hParity k hw]
      · unfold shift
        split <;> omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [weightPolynomial, reflectedWeights, if_neg hParity, if_true,
        pow_add, Finset.prod_mul_distrib]
    · simp only [weightPolynomial, reflectedWeights, if_neg hParity, if_neg hji,
        if_true]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun k _ => by rw [← pow_add, hExponent])
    · intro a hai haj
      simp only [weightPolynomial, reflectedWeights, if_neg hParity, if_neg hai, if_neg haj]
