import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R1
-- Credit: @hambone230
-- H1 := ∀ (T m : ℕ) (E : Finset ℕ), E ⊆ range T → E.card + m < T → m < (range T \ E).card

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1.H1 := by
  intro T m E hsub hlt
  have hdisj : Disjoint (Finset.range T \ E) E := Finset.sdiff_disjoint
  have hunion : (Finset.range T \ E) ∪ E = Finset.range T := Finset.sdiff_union_of_subset hsub
  have hcard : (Finset.range T \ E).card + E.card = T := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  omega

