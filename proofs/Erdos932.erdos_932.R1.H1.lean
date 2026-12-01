import OMAReductions.R_Erdos932_erdos_932_R1

-- Step Erdos932.erdos_932.R1.H1
-- Credit: @xor2k

open scoped Classical

theorem OMA.solution : OMA.R_Erdos932_erdos_932_R1.H1 := by
  intro h
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨r, hr, m1, m2, hm1, hm12, hm2, hq1, hq2⟩ := h (N + 1)
  have hpr_prime : (r.nth Nat.Prime).Prime := Nat.prime_nth_prime r
  have hpr_ge2 : 2 ≤ r.nth Nat.Prime := hpr_prime.two_le
  have hm1_gt1 : 1 < m1 := by omega
  have hm2_gt1 : 1 < m2 := by omega
  have hmax1 : m1.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime := by
    have hprime : m1.maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt m1 hm1_gt1
    exact hq1 m1.maxPrimeFac hprime Nat.maxPrimeFac_dvd
  have hmax2 : m2.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime := by
    have hprime : m2.maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt m2 hm2_gt1
    exact hq2 m2.maxPrimeFac hprime Nat.maxPrimeFac_dvd
  refine ⟨r, ?_, by omega⟩
  set S := (Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime)).filter
    (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)
  have h1S : m1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hm1, by omega⟩, hmax1⟩
  have h2S : m2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, hm2⟩, hmax2⟩
  have hsub : ({m1, m2} : Finset ℕ) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact h1S
    · rw [Finset.mem_singleton.mp hx2]; exact h2S
  have hcard : ({m1, m2} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  exact hcard ▸ Finset.card_le_card hsub
