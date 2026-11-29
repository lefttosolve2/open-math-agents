import OMAReductions.R_Erdos932_erdos_932_R1

-- Credit: @Oceanswave
/-! Max-prime-factor and cardinality-2 unfolding bridge (`Erdos932.erdos_932.R1.H1`). -/

open scoped Classical

private lemma maxPrimeFac_lt_of_dvd {m g : ℕ} (hm : 1 < m)
    (h : ∀ q : ℕ, q.Prime → q ∣ m → q < g) : m.maxPrimeFac < g :=
  h m.maxPrimeFac (Nat.prime_maxPrimeFac_of_one_lt m hm) Nat.maxPrimeFac_dvd

theorem OMA.solution : OMA.R_Erdos932_erdos_932_R1.H1 := by
  intro h2
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨r, hrN, m1, m2, hlt1, h12, hlt2, hfac1, hfac2⟩ := h2 (N + 1)
  have hpr_ge2 : 2 ≤ r.nth Nat.Prime := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r).two_le
  have hm1_gt1 : 1 < m1 := by omega
  have hm2_gt1 : 1 < m2 := by omega
  let S : Finset ℕ := (Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime)).filter
    (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)
  have hm1S : m1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlt1, h12.trans hlt2⟩, maxPrimeFac_lt_of_dvd hm1_gt1 hfac1⟩
  have hm2S : m2 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlt1.trans h12, hlt2⟩, maxPrimeFac_lt_of_dvd hm2_gt1 hfac2⟩
  have hcard : 2 ≤ S.card := by
    have hsub : ({m1, m2} : Finset ℕ) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hm1S
      · rw [Finset.mem_singleton.mp hx2]; exact hm2S
    have h2 : ({m1, m2} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
    exact h2 ▸ Finset.card_le_card hsub
  exact ⟨r, hcard, by omega⟩
