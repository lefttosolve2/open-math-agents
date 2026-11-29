import OMAStatements.S_oeis_a389219

open OMA.S_oeis_a389219

private theorem partitionSum (n : ℕ) (P : ℕ → Prop) :
    divisorSum n P + divisorSum n (fun d => ¬ P d) = ∑ d ∈ n.divisors, d := by
  classical
  unfold divisorSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : P d <;> simp [h]

theorem OMA.solution : type_of% @OMA.S_oeis_a389219.main := by
  intro h n ⟨he, hn⟩
  have hl := h n he
  unfold a388986 at hl
  have hu := partitionSum n (unitary n)
  have hs := partitionSum n Squarefree
  exact ⟨he, by omega⟩
