import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1

/-! Preserve unique intersections when retaining the first forty-three rows. -/

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro N h embed r s hrs p q hrp hsp hrq hsq
  have hne :
      Sum.elim Sum.inl (fun b => Sum.inr (Sum.inl b)) r ≠
      (Sum.elim Sum.inl (fun b => Sum.inr (Sum.inl b)) s :
        Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) := by
    intro heq
    apply hrs
    cases r with
    | inl a =>
      cases s with
      | inl a' => exact congrArg Sum.inl (Sum.inl.inj heq)
      | inr b => cases heq
    | inr b =>
      cases s with
      | inl a => cases heq
      | inr b' => exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj heq))
  obtain ⟨x, hx, hu⟩ := h _ _ hne
  exact (hu p ⟨hrp, hsp⟩).trans (hu q ⟨hrq, hsq⟩).symm
