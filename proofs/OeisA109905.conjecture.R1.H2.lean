import OMAReductions.R_OeisA109905_conjecture_R1

theorem OMA.solution : OMA.R_OeisA109905_conjecture_R1.H2 := by
  intro n hn hno
  refine ⟨by omega, ?_, ?_⟩
  · have hE : ((Finset.Icc 1 (n / 2)).image (fun k => k * (n - k) + 1)).filter Nat.Prime
        = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact hno k hk
    unfold OeisA109905.a
    first
      | (rw [hE]; rfl)
      | (simp only [hE, Finset.sup_empty]; rfl)
      | simp [hE]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
