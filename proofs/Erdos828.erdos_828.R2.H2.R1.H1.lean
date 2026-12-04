import OMAReductions.R_Erdos828_erdos_828_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos828_erdos_828_R2_H2_R1.H1 := by
  intro h a ha hneg
  obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat hneg.le
  subst hk
  have hkodd : Odd k := by
    have h1 : Odd (k : ℤ) := odd_neg.mp ha
    exact (Int.odd_coe_nat k).mp h1
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hN, hkn, hodd, hd⟩ := h k hkodd (N + 1)
  refine ⟨n, ?_, by omega⟩
  refine Set.mem_setOf.mpr ⟨hodd, ?_⟩
  have e : (n : ℤ) + -(k : ℤ) = ((n - k : ℕ) : ℤ) := by
    rw [Nat.cast_sub hkn]
    ring
  rw [e]
  exact Int.natCast_dvd_natCast.mpr hd
