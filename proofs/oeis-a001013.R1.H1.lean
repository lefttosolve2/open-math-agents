import OMAReductions.R_oeis_a001013_R1
open Multiset

/-! Append the predecessor's factorial. If the index were prime, it would have
to divide one of the smaller factorials. -/

theorem OMA.solution : OMA.R_oeis_a001013_R1.H1 := by
  intro k hk
  constructor
  · rintro ⟨s, hs, hprod⟩
    refine ⟨(k - 1) ::ₘ s, ?_, ?_⟩
    · intro j hj
      rcases mem_cons.1 hj with rfl | hj
      · omega
      · refine ⟨hs j hj, ?_⟩
        have hd : j.factorial ∣ k :=
          hprod ▸ dvd_prod (mem_map_of_mem _ hj)
        by_contra! h
        exact (Nat.lt_factorial_self hk).not_ge
          ((Nat.factorial_le h).trans (Nat.le_of_dvd (by omega) hd))
    · rw [map_cons, prod_cons, hprod, mul_comm]
      exact Nat.mul_factorial_pred (by omega)
  · rintro ⟨s, hs, hprod⟩ hp
    have hd : k ∣ (s.map Nat.factorial).prod :=
      hprod.symm ▸ Nat.dvd_factorial (by omega) le_rfl
    obtain ⟨j, hj, hdvd⟩ := hp.prime.exists_mem_multiset_map_dvd hd
    exact (not_le_of_gt (hs j hj).2) (hp.dvd_factorial.1 hdvd)
