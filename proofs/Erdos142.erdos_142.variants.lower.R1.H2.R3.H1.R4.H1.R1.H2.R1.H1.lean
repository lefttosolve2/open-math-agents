import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H2.R1
-- Credit: @joffewilliam

/-- A `k`-AP-free subset of `[1, N]` misses a point of every block of `k` consecutive integers. -/
lemma OMA.block_bound : ∀ (k N : ℕ) (S : Finset ℕ), 2 ≤ k → S ⊆ Finset.Icc 1 N →
    (S : Set ℕ).IsAPOfLengthFree k → k * S.card ≤ (k - 1) * (N + k - 1) := by
  classical
  intro k N S hk hS hfree
  have hk0 : 0 < k := by omega
  have hfib : ∀ b ∈ Finset.range ((N + k - 1) / k),
      (S.filter (fun x => (x - 1) / k = b)).card ≤ k - 1 := by
    intro b _
    have hsub : S.filter (fun x => (x - 1) / k = b) ⊆ Finset.Icc (b * k + 1) (b * k + k) := by
      intro x hx
      obtain ⟨hxS, hxb⟩ := Finset.mem_filter.1 hx
      have hx1 := (Finset.mem_Icc.1 (hS hxS)).1
      have h1 := Nat.div_add_mod (x - 1) k
      have h2 := Nat.mod_lt (x - 1) hk0
      rw [hxb, Nat.mul_comm] at h1
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hcard : (Finset.Icc (b * k + 1) (b * k + k)).card = k := by
      rw [Nat.card_Icc]; omega
    by_contra hlt
    have heq : S.filter (fun x => (x - 1) / k = b) = Finset.Icc (b * k + 1) (b * k + k) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hfull : Finset.Icc (b * k + 1) (b * k + k) ⊆ S := by
      rw [← heq]; exact Finset.filter_subset _ _
    have hAP : ((Finset.Icc (b * k + 1) (b * k + k) : Finset ℕ) : Set ℕ).IsAPOfLength (k : ℕ∞) := by
      refine ⟨b * k + 1, 1, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, hcard]
      · ext x
        constructor
        · intro hx
          have hx' : b * k + 1 ≤ x ∧ x ≤ b * k + k := by simpa using hx
          refine ⟨x - (b * k + 1), ?_, ?_⟩
          · exact_mod_cast (by omega : x - (b * k + 1) < k)
          · simp only [smul_eq_mul, mul_one]; omega
        · rintro ⟨j, hj, rfl⟩
          have hj' : j < k := by exact_mod_cast hj
          simp only [Finset.coe_Icc, Set.mem_Icc, smul_eq_mul, mul_one]
          omega
    have hle := hfree _ (Finset.coe_subset.2 hfull) hAP
    have : k ≤ 1 := by exact_mod_cast hle
    omega
  have hmaps : ∀ x ∈ S, (x - 1) / k ∈ Finset.range ((N + k - 1) / k) := by
    intro x hx
    have hx' := Finset.mem_Icc.1 (hS hx)
    rw [Finset.mem_range]
    have : (N + k - 1) / k = (N - 1) / k + 1 := by
      rw [show N + k - 1 = (N - 1) + k by omega, Nat.add_div_right _ hk0]
    rw [this]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  have h1 := Finset.card_le_mul_card_image_of_maps_to hmaps (k - 1) hfib
  rw [Finset.card_range] at h1
  have h2 : k * ((N + k - 1) / k) ≤ N + k - 1 := Nat.mul_div_le _ _
  calc k * S.card ≤ k * ((k - 1) * ((N + k - 1) / k)) := Nat.mul_le_mul_left _ h1
    _ = (k - 1) * (k * ((N + k - 1) / k)) := by ring
    _ ≤ (k - 1) * (N + k - 1) := Nat.mul_le_mul_left _ h2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1.H1 := by
  intro N S hS hfree
  have h := OMA.block_bound 4 N S (by omega) hS (by simpa using hfree)
  rw [show (4 : ℕ) - 1 = 3 from rfl, show N + 4 - 1 = N + 3 by omega] at h
  exact h
