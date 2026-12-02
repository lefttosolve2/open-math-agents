import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1_H1_R1

/-! The finite range is evaluated in the kernel. -/

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro n h4 h120 h3 hp h2
  have key : ∀ m ∈ Finset.Icc 4 120, m % 3 = 2 → ¬ (m - 1).Prime → m % 2 = 0 →
      OeisA103151.a m ≥ 1 := by decide +kernel
  exact key n (Finset.mem_Icc.2 ⟨h4, h120⟩) h3 hp h2
