import OMAReductions.R_Erdos972_erdos_972_R2

-- Step Erdos972.erdos_972.R2.H2
/-! Use the same set: `q ≤ α p < q + 1` means `⌊α p⌋₊ = q`, so `p` and `⌊α p⌋₊ = q` are both
prime, i.e. `p ∈ primeSet α`. -/

theorem OMA.solution : OMA.R_Erdos972_erdos_972_R2.H2 := by
  intro h α hα hirr
  obtain ⟨S, hS, hmem⟩ := h α hα hirr
  refine ⟨S, hS, fun pq hpq => ?_⟩
  obtain ⟨hp, hq, hle, hlt⟩ := hmem pq hpq
  have hfl : ⌊α * pq.1⌋₊ = pq.2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨hle, hlt⟩
  refine ⟨⟨hp, ?_⟩, hfl.symm⟩
  rw [hfl]
  exact hq
