import OMAReductions.R_Erdos876_erdos_876_parts_i_R1

-- Credit: @Oceanswave
/-! Strictly-increasing sequence parametrization, `Nat.nth_count` enumeration identity,
and subset-sum-free transfer for `Erdos876.erdos_876.parts.i.R1.H1`. -/

open Filter
open scoped Classical

private lemma nth_range_eq_of_strictMono {a : ℕ → ℕ} (ha : StrictMono a) (n : ℕ) :
    Nat.nth (· ∈ Set.range a) n = a n := by
  have hcnt : Nat.count (· ∈ Set.range a) (a n) = n := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range (a n)).filter (· ∈ Set.range a) = (Finset.range n).image a := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Set.mem_range]
      constructor
      · rintro ⟨hxlt, k, rfl⟩
        exact ⟨k, ha.lt_iff_lt.mp hxlt, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨ha hk, k, rfl⟩
    rw [hset, Finset.card_image_of_injective _ ha.injective, Finset.card_range]
  conv_lhs => rw [← hcnt]
  exact Nat.nth_count (Set.mem_range_self n)

theorem OMA.solution : OMA.R_Erdos876_erdos_876_parts_i_R1.H1 := by
  rintro ⟨a, N, ha0, ha_mono, hfree, hgap⟩
  refine ⟨Set.range a, Set.infinite_range_of_injective ha_mono.injective, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, rfl⟩ := hx
    refine ⟨lt_of_lt_of_le (by omega : 0 < a 0) (ha_mono.monotone (Nat.zero_le k)), ?_⟩
    rintro ⟨t, ht, hsum⟩
    let s : Finset ℕ := (Finset.range k).filter fun i => a i ∈ t
    have himg : s.image a = t := by
      ext y
      simp only [Finset.mem_image, s, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨i, ⟨_, hai⟩, rfl⟩
        exact hai
      · intro hy
        obtain ⟨⟨i, rfl⟩, hlt⟩ := ht hy
        exact ⟨i, ⟨ha_mono.lt_iff_lt.mp hlt, hy⟩, rfl⟩
    have hsum_s : ∑ i ∈ s, a i = a k := by
      calc
        ∑ i ∈ s, a i = ∑ y ∈ s.image a, y :=
          (Finset.sum_image (f := id) (fun x _ y _ h => ha_mono.injective h)).symm
        _ = ∑ y ∈ t, y := by rw [himg]
        _ = a k := hsum.symm
    exact hfree k s (Finset.filter_subset _ _) hsum_s
  · rw [eventually_atTop]
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hkN : N ≤ k := by omega
    unfold Erdos876.gap
    simp only [Nat.add_sub_cancel]
    rw [nth_range_eq_of_strictMono ha_mono (k + 1), nth_range_eq_of_strictMono ha_mono k]
    have hlt := hgap k hkN
    omega
