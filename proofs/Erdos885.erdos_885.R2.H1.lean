import OMAReductions.R_Erdos885_erdos_885_R2

open Erdos885

/- The cases `k = 2, 3, 4` are the explicit witnesses already proved upstream.
`k = 1` is the one-element family `{12}`, whose factor differences include `1`. -/
theorem OMA.solution : OMA.R_Erdos885_erdos_885_R2.H1 := by
  intro k hk1 hk4
  interval_cases k
  · refine ⟨{12}, by simp, by decide, ?_⟩
    have hmem : 1 ∈ factorDifferenceSet 12 := ⟨3, 4, by norm_num, by norm_num⟩
    have hfin := factorDifferenceSet_finite (by decide : 1 ≤ 12)
    have hsub : ({1} : Set ℕ) ⊆ ⋂ n ∈ ({12} : Finset ℕ), factorDifferenceSet n := by
      simp [hmem]
    have hfinI : (⋂ n ∈ ({12} : Finset ℕ), factorDifferenceSet n).Finite := by
      simpa using hfin
    have hone : ({1} : Set ℕ).ncard = 1 := by simp
    exact hone ▸ Set.ncard_le_ncard hsub hfinI
  · exact erdos_885.variants.k_eq_2
  · exact erdos_885.variants.k_eq_3
  · exact erdos_885.variants.k_eq_4
