import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3.H1 := by
  intro B p a b c₁ d hpB ha hb hc₁ hd hab hcd hline hpab hpcd
  have hpa : p ≠ a := fun h => hpB (h ▸ ha)
  have hpb : p ≠ b := fun h => hpB (h ▸ hb)
  have hpc : p ≠ c₁ := fun h => hpB (h ▸ hc₁)
  have hpd : p ≠ d := fun h => hpB (h ▸ hd)
  have hline_ap : line[ℝ, a, p] = line[ℝ, a, b] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a b) hpab hpa.symm
  have hline_bp : line[ℝ, b, p] = line[ℝ, a, b] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ a b) hpab hpb.symm
  have hac : a ≠ c₁ := fun h => by
    subst h
    have hcp : line[ℝ, a, p] = line[ℝ, a, d] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a d) hpcd hpa.symm
    exact hline (hline_ap.symm.trans hcp)
  have had : a ≠ d := fun h => by
    subst h
    have hdp : line[ℝ, a, p] = line[ℝ, c₁, a] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ c₁ a) hpcd hpa.symm
    exact hline (hline_ap.symm.trans hdp)
  have hbc : b ≠ c₁ := fun h => by
    subst h
    have hcp : line[ℝ, b, p] = line[ℝ, b, d] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ b d) hpcd hpb.symm
    exact hline (hline_bp.symm.trans hcp)
  have hbd : b ≠ d := fun h => by
    subst h
    have hdp : line[ℝ, b, p] = line[ℝ, c₁, b] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ c₁ b) hpcd hpb.symm
    exact hline (hline_bp.symm.trans hdp)
  simp [hab, hac, had, hbc, hbd, hcd]
