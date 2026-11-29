import OMAStatements.S_arxiv_2409_17454

open OMA.S_arxiv_2409_17454 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_17454.main := by
  intro G _ p i _ hG hS
  refine ⟨fun H => ⟨hG.to_subgroup H, fun a b => ?_⟩, fun a b => ?_⟩
  · rw [← OneMemClass.coe_eq_one, ← OneMemClass.coe_eq_one (x := a ^ p ^ i * b ^ p ^ i)]
    simp only [Subgroup.coe_mul, SubmonoidClass.coe_pow]
    exact hS a b
  · have hc : ∀ k : ℕ, (b⁻¹ * a * b) ^ k = b⁻¹ * a ^ k * b := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, pow_succ]; group
    simp only [OMA.S_arxiv_2409_17454.comm]
    rw [hS a⁻¹ (b⁻¹ * a * b), hc, inv_pow]
