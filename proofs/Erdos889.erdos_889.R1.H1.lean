import OMAReductions.R_Erdos889_erdos_889_R1

-- Step Erdos889.erdos_889.R1.H1: hypothesis H1 of reduction Erdos889.erdos_889.R1
-- Credit: @josusanmartin
-- A prime p > k dividing n + k cannot divide n + i for i < k, since it would divide k - i; so the count in the hypothesis is a lower bound for v n k, hence for v₀ n.

open Filter Topology

theorem OMA.solution : OMA.R_Erdos889_erdos_889_R1.H1 := by
  intro h
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro M
  obtain ⟨N₀, hN⟩ := h (M + 1)
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  obtain ⟨k, hk⟩ := hN n hn
  have hsub : (n + k).primeFactors.filter (fun p => k < p) ⊆
      (n + k).primeFactors.filter (fun p => ∀ i ∈ Finset.range k, ¬ p ∣ n + i) := by
    intro p hp
    obtain ⟨hpf, hkp⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpf, ?_⟩
    intro i hi hdvd
    have hik := Finset.mem_range.mp hi
    have hpk : p ∣ n + k := Nat.dvd_of_mem_primeFactors hpf
    have hd : p ∣ (n + k) - (n + i) := Nat.dvd_sub hpk hdvd
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  have hv : M + 1 ≤ Erdos889.v n k := hk.trans (Finset.card_le_card hsub)
  have hsup : (Erdos889.v n k : ℕ∞) ≤ Erdos889.v₀ n := le_iSup (fun k => (Erdos889.v n k : ℕ∞)) k
  have hlt : (M : ℕ∞) < (Erdos889.v n k : ℕ∞) := by exact_mod_cast hv
  exact lt_of_lt_of_le hlt hsup
