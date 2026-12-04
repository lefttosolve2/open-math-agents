import OMAStatements.S_arxiv_1809_01279

open OMA.S_arxiv_1809_01279 Polynomial Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01279.main := by
  intro n d z _ s i j hj w hw
  dsimp only
  have hij : i ≠ j := by
    intro h
    rw [h] at hj
    omega
  constructor
  · intro h
    funext a
    change weightPolynomial z (reflectedWeights s i j w a) = weightPolynomial z (w a)
    unfold weightPolynomial
    apply prod_congr rfl
    intro k _
    rw [reflectedWeights, if_pos h]
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · unfold weightPolynomial
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro k _
      simp [reflectedWeights, h, pow_add]
    · unfold weightPolynomial
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro k _
      have hr : reflectedWeights s i j w j k = w i k - shift (w i k) (w j k) := by
        simp [reflectedWeights, h, Ne.symm hij]
      rw [hr, ← pow_add]
      have hsh : shift (w i k) (w j k) ≤ w i k := by
        by_cases hu : w i k = 0
        · simp [shift, hu, hw h k hu]
        · unfold shift
          split <;> omega
      rw [Nat.sub_add_cancel hsh]
    · intro a ha hb
      change weightPolynomial z (reflectedWeights s i j w a) = weightPolynomial z (w a)
      unfold weightPolynomial
      apply prod_congr rfl
      intro k _
      rw [reflectedWeights, if_neg h, if_neg ha, if_neg hb]
