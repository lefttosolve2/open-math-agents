import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R1_H2_R1_H2_R2

-- Step Erdos542.erdos_542.variants.only_two.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos542.erdos_542.variants.only_two.R1.H2.R1.H2.R2
-- Credit: @para1lel

-- The largest power of two up to n/2 can be adjoined to any all-odd family
-- in this interval. Thus the all-odd case cannot occur after saturation.
theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_only_two_R1_H2_R1_H2_R2.H1 := by
  intro n C hC _ hsmall _ _ hsat hodd
  obtain ⟨a, ha, ha2⟩ := hsmall
  have hn : 36 ≤ n := (Nat.mul_le_mul (Finset.mem_Icc.mp (hC ha)).1
    (Finset.mem_Icc.mp (hC ha)).1).trans ha2
  let k := Nat.log 2 (n / 2)
  have hk : 0 < k := Nat.log_pos (by decide) (by omega)
  have upper : 2 ^ k ≤ n / 2 := Nat.pow_log_le_self 2 (by omega)
  have lower : n / 2 < 2 ^ k * 2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have hx : 2 ^ k ∈ Finset.Icc 6 (n / 2) := Finset.mem_Icc.mpr ⟨by omega, upper⟩
  obtain ⟨c, hc, h⟩ := hsat _ hx (fun h => hodd _ h (dvd_pow_self 2 hk.ne'))
  have cop := Nat.prime_two.coprime_iff_not_dvd.mpr (hodd c hc)
  rw [(cop.pow_left k).lcm_eq_mul] at h
  have := (Nat.mul_le_mul_left (2 ^ k) (Finset.mem_Icc.mp (hC hc)).1).trans h
  omega

