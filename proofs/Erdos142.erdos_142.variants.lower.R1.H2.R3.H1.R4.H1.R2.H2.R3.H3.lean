import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R3.H3 := by
  intro a d M S hd hfree
  have hf : Function.Injective (fun j : ℕ => a + d * j) := by
    intro j1 j2 h
    exact Nat.mul_left_cancel hd (Nat.add_left_cancel h)
  intro t ht hAP
  obtain ⟨b, e, ht_card, ht_eq⟩ := hAP
  let u : Set ℕ := (fun j : ℕ => a + d * j) '' t
  have hu_sub : u ⊆ (S : Set ℕ) := by
    rintro y ⟨j, hj, rfl⟩
    have hj' : j ∈ (Finset.Icc 1 M).filter (fun j => a + d * j ∈ S) := ht hj
    exact (Finset.mem_filter.mp hj').2
  have hu_card : ENat.card u = (4 : ℕ∞) := by
    rw [← ht_card]
    exact ENat.card_congr (Equiv.Set.image (fun j : ℕ => a + d * j) t hf).symm
  have hu_eq : u = {(a + d * b) + n • (d * e) | (n : ℕ) (_ : n < (4 : ℕ∞))} := by
    ext y
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [ht_eq] at hj
      rcases hj with ⟨n, hn, rfl⟩
      refine ⟨n, hn, ?_⟩
      simp only [smul_eq_mul]
      ring
    · rintro ⟨n, hn, rfl⟩
      refine ⟨b + n • e, ?_, ?_⟩
      · rw [ht_eq]
        exact ⟨n, hn, rfl⟩
      · simp only [smul_eq_mul]
        ring
  exact hfree u hu_sub ⟨a + d * b, d * e, hu_card, hu_eq⟩
