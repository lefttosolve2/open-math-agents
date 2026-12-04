import OMAStatements.S_arxiv_1801_04636

namespace OMA.P_arxiv_1801_04636

open OMA.S_arxiv_1801_04636 Set Filter

theorem solution : ∀ {M : Type*} [TopologicalSpace M] [MulAction (Multiplicative ℤ) M]
    (K : Set M) (_ : IsCompact K) (_ : ∀ x ∈ K, ∀ n : ℤ, orbit n x ∈ K)
    (f : M → ℝ) (_ : Continuous f) (t : ℝ),
    lagrange (truncated K f t) f ⊆ lagrange K f ∩ Iic t ∧
    markov (truncated K f t) f ⊆ markov K f ∩ Iic t := by
  intro M _ _ K hK hinv f hf t
  constructor
  · rintro _ ⟨x, ⟨hxK, hxt⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    obtain ⟨m, hm⟩ : ∃ m : ℝ, ∀ y ∈ K, m ≤ f y := by
      rcases hK.exists_isMinOn ⟨x, hxK⟩ hf.continuousOn with ⟨y₀, hy₀, hmin⟩
      exact ⟨f y₀, fun y hy => hmin hy⟩
    have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => f (orbit (n : ℤ) x)) :=
      Filter.isCoboundedUnder_le_of_eventually_le atTop
        (Filter.Eventually.of_forall fun n => hm _ (hinv x hxK (n : ℤ)))
    exact Filter.limsup_le_of_le hcob (Filter.Eventually.of_forall fun n => hxt (n : ℤ))
  · rintro _ ⟨x, ⟨hxK, hxt⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    exact ciSup_le fun n => hxt n

end OMA.P_arxiv_1801_04636

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_04636.main := @OMA.P_arxiv_1801_04636.solution
