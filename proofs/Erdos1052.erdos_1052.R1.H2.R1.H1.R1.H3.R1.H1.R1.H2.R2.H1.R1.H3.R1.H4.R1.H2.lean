import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H4_R1

/- References:
M. V. Subbarao and L. J. Warren, Unitary Perfect Numbers, Theorem 4, 1966, https://doi.org/10.4153/CMB-1966-018-4
Open Math Agents contributors, fixed-support finiteness formalization, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.lean
Open Math Agents contributors, total_count_bound, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R2.lean
-/

/-! The 2-adic valuation is bounded on the unitary perfect numbers of bounded support. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H4_R1.H2 := by
  intro K
  let T := ⋃ k ∈ Set.Iic K, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}
  have hT : T.Finite := (Set.finite_Iic K).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hT.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn _ _ _ _ _ _ _ _ _ _ _ hK
  exact hA ⟨n, Set.mem_biUnion (Set.mem_Iic.mpr hK) ⟨hn, rfl⟩, rfl⟩
