import OMAReductions.R_Erdos672_erdos_672_R1

-- Credit: @Oceanswave
/-! Explicit `Finset` arithmetic progression construction and prime-exponent transfer
for `Erdos672.erdos_672.R1.H1`. -/

theorem OMA.solution : OMA.R_Erdos672_erdos_672_R1.H1 := by
  rintro ⟨k, p, n, d, q, hk4, hp, hn, hd, hcop, hprod⟩
  refine ⟨k, hk4, p, hp.one_lt, ?_⟩
  intro hwith
  let s : Finset ℕ := (Finset.range k).image (fun i => n + i * d)
  have hinj : Function.Injective (fun i : ℕ => n + i * d) := by
    intro i j hij
    have hmul : i * d = j * d := Nat.add_left_cancel hij
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) hmul
  have hscard : s.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hap : Set.IsAPOfLengthWith (s : Set ℕ) (k : ℕ∞) n d := by
    refine ⟨?_, ?_⟩
    · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, hscard]
    · ext x
      simp only [s, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
        Set.mem_ofPred_eq, smul_eq_mul, Nat.cast_lt]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, hi, rfl⟩
  have hprod_s : ∏ x ∈ s, x = q ^ p := by
    rw [Finset.prod_image (fun x _ y _ h => hinj h)]
    exact hprod
  exact hwith s hscard n (by omega) d (by omega) hcop hap q hprod_s
