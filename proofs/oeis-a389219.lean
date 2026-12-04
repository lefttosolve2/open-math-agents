import OMAStatements.S_oeis_a389219

open OMA.S_oeis_a389219

theorem OMA.solution : type_of% @OMA.S_oeis_a389219.main := by
  classical
  intro h n hn
  have he (P : ℕ → Prop) :
      divisorSum n P + divisorSum n (fun d => ¬ P d) = ∑ d ∈ n.divisors, d := by
    unfold divisorSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : P d <;> simp [hd]
  obtain ⟨hn,hs⟩ := hn
  have hb := h n hn
  unfold a388986 at hb
  have h₁ := he (unitary n)
  have h₂ := he Squarefree
  exact ⟨hn, by omega⟩
