import OMAReductions.R_mo_429783_R1

theorem OMA.solution : OMA.R_mo_429783_R1.H2 := by
  intro n
  let primeSum (m : ℕ) := ∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime, p
  have sum_eq (x : ℕ) : OMA.S_mo_429783.S x = primeSum x.sqrt := by
    unfold OMA.S_mo_429783.S primeSum
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_range_succ_iff]
    exact ⟨fun h => ⟨Nat.le_sqrt'.2 h.2.2, h.2.1⟩,
      fun h => ⟨h.1.trans (Nat.sqrt_le_self x), h.2, Nat.le_sqrt'.1 h.1⟩⟩
  have counts_subset :
      (((Finset.Icc 1 n).filter fun x => OMA.S_mo_429783.S x = x.primeCounting).image
        Nat.primeCounting) ⊆ (Finset.range (n.sqrt + 1)).image primeSum := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hx, hcoin⟩ := Finset.mem_filter.mp hx
    have hsqrt : x.sqrt ≤ n.sqrt := Nat.sqrt_le_sqrt (Finset.mem_Icc.mp hx).2
    exact Finset.mem_image.mpr
      ⟨x.sqrt, Finset.mem_range_succ_iff.mpr hsqrt, (sum_eq x).symm.trans hcoin⟩
  calc
    _ ≤ ((Finset.range (n.sqrt + 1)).image primeSum).card :=
      Finset.card_le_card counts_subset
    _ ≤ n.sqrt + 1 := by
      simpa only [Finset.card_range] using
        (Finset.card_image_le (s := Finset.range (n.sqrt + 1)) (f := primeSum))
