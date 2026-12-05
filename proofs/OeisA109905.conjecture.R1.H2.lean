import OMAReductions.R_OeisA109905_conjecture_R1

theorem OMA.solution : OMA.R_OeisA109905_conjecture_R1.H2 := by
  intro n hn h
  refine ⟨by omega, ?_, ?_⟩
  · unfold OeisA109905.a
    have he : ((Finset.Icc 1 (n / 2)).image (fun k => k * (n - k) + 1)).filter Nat.Prime = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact h k hk
    rw [he]
    rfl
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
