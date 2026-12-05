import OMAStatements.S_arxiv_2309_16187

-- Problem: arxiv-2309.16187
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16187.main := by
  intro n hn
  have hsurj : Function.Surjective (OMA.S_arxiv_2309_16187.augmentation n) := by
    intro z
    refine ⟨Pi.single ⟨0, hn⟩ z, ?_⟩
    show ∑ i, (Pi.single (⟨0, hn⟩ : Fin n) z : Fin n → ℤ) i = z
    simp
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (OMA.S_arxiv_2309_16187.augmentation n))
  rw [(LinearMap.quotKerEquivRange (OMA.S_arxiv_2309_16187.augmentation n)).finrank_eq, LinearMap.range_eq_top.2 hsurj,
    finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
  have h2 : Module.finrank ℤ (LinearMap.ker (OMA.S_arxiv_2309_16187.augmentation n)) = n - 1 := by omega
  let b := Module.finBasisOfFinrankEq ℤ (LinearMap.ker (OMA.S_arxiv_2309_16187.augmentation n)) h2
  refine ⟨⟨b.dualBasis.equivFun⟩, ?_⟩
  rw [b.dualBasis.equivFun.finrank_eq, Module.finrank_fin_fun]
