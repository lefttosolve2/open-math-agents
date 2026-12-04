import OMAReductions.R_oeis_a092951_R1

-- Step oeis-a092951.R1.H2: hypothesis H2 of reduction oeis-a092951.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_oeis_a092951_R1.H2 := by
  intro s ⟨p, hps, hp⟩
  have hmem : p ∈ s.filter Nat.Prime := Finset.mem_filter.mpr ⟨hps, hp⟩
  have hle : id p ≤ (s.filter Nat.Prime).sup id := Finset.le_sup hmem
  have h2 := hp.two_le
  simp only [id] at hle
  omega
