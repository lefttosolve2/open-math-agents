import OMAStatements.S_mo_498316

open OMA.S_mo_498316

theorem OMA.solution : type_of% @OMA.S_mo_498316.main := by
  intro α ι C hC hfin
  have hB : IsCompact {K : α × α → ℝ | ∀ p, K p ∈ Set.Icc (-1 : ℝ) 1} := by
    have h := isCompact_univ_pi (fun (_ : α × α) => (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)))
    have heq : Set.univ.pi (fun (_ : α × α) => Set.Icc (-1 : ℝ) 1) =
        {K : α × α → ℝ | ∀ p, K p ∈ Set.Icc (-1 : ℝ) 1} := by
      ext K
      exact Set.mem_univ_pi
    rw [← heq]
    exact h
  obtain ⟨K, hK1, hK2⟩ := hB.inter_iInter_nonempty C hC hfin
  exact ⟨K, hK1, Set.mem_iInter.mp hK2⟩
