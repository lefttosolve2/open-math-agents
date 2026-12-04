import OMAStatements.S_arxiv_1809_01279
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01279.main := by

  intro n d z hz s i j hij w hw
  intro T T' π
  refine ⟨?_, ?_⟩
  · intro h
    funext a
    simp [T', T, OMA.S_arxiv_1809_01279.weightPolynomial, OMA.S_arxiv_1809_01279.reflectedWeights, h]
  · intro h
    have hji : j ≠ i := by
      intro e
      rw [e] at hij
      omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [T', T, π, OMA.S_arxiv_1809_01279.weightPolynomial,
        OMA.S_arxiv_1809_01279.reflectedWeights, if_neg h, if_true, pow_add,
        Finset.prod_mul_distrib]
    · simp only [T', T, π, OMA.S_arxiv_1809_01279.weightPolynomial,
        OMA.S_arxiv_1809_01279.reflectedWeights, if_neg h, if_neg hji, if_true]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k _
      rw [← pow_add]
      congr 1
      have h1 := hw h k
      unfold OMA.S_arxiv_1809_01279.shift
      split_ifs with h0
      · omega
      · omega
    · intro a hai haj
      simp only [T', T, OMA.S_arxiv_1809_01279.weightPolynomial,
        OMA.S_arxiv_1809_01279.reflectedWeights, if_neg h, if_neg hai, if_neg haj]
