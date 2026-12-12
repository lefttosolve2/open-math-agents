import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R3_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R3_H1_R1.H2 := by
  classical
  intro k N q hk c hColour
  have hBound (b : Fin q) :
      ((Finset.Icc 1 N).filter (fun x => c x = b)).card ≤ Erdos142.r k N := by
    apply le_csSup
    · refine ⟨(Finset.Icc 1 N).card, ?_⟩
      rintro n ⟨S, hS, _, rfl⟩
      exact Finset.card_le_card hS
    refine ⟨_, Finset.filter_subset _ _, ?_, rfl⟩
    rintro t ht ⟨a, d, hCard, hTerms⟩
    have hTerm (i : ℕ) (hi : i < k) : a + i * d ∈ t := by
      rw [hTerms]
      exact ⟨i, by exact_mod_cast hi, rfl⟩
    have hFirst := Finset.mem_filter.mp (ht (by simpa using hTerm 0 (by omega)))
    have hd : 0 < d := by
      by_contra! hz
      have he : t = {a} := by
        ext x
        rw [hTerms]
        simp [show d = 0 by omega, show ∃ n : ℕ, n < k from ⟨0, by omega⟩, eq_comm]
      rw [he] at hCard
      have hkOne : 1 = k := by exact_mod_cast (show (1 : ℕ∞) = k by simpa using hCard)
      omega
    have hLast := Finset.mem_filter.mp (ht (hTerm (k - 1) (by omega)))
    obtain ⟨i, hi, hne⟩ := hColour a d (Finset.mem_Icc.mp hFirst.1).1 hd
      (Finset.mem_Icc.mp hLast.1).2
    exact (hne ((Finset.mem_filter.mp (ht (hTerm i hi))).2.trans hFirst.2.symm)).elim
  simpa [Nat.card_Icc] using Finset.card_le_mul_card_image_of_maps_to
    (s := Finset.Icc 1 N) (f := c) (t := Finset.univ) (by simp)
    (Erdos142.r k N) (fun b _ => hBound b)
