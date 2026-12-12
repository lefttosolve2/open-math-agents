import OMAReductions.R_oeis_a235390_R1

theorem OMA.solution : OMA.R_oeis_a235390_R1.H2 := by
  intro k m hk he hm
  let s := ∑ j ∈ Finset.range m, k ^ j
  let d := Nat.gcd s (k ^ m + 1)
  have hplus : d ∣ k ^ m + 1 := Nat.gcd_dvd_right _ _
  have hminus : d ∣ k ^ m - 1 := by
    rw [← geom_sum_mul_of_one_le (by omega : 1 ≤ k) m]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left s (k ^ m + 1)) _
  have hpow : 0 < k ^ m := pow_pos (by omega) _
  have htwo : d ∣ 2 := by
    have h := Nat.dvd_sub hplus hminus
    rwa [show k ^ m + 1 - (k ^ m - 1) = 2 by omega] at h
  have hodd : Odd (k ^ m + 1) := by
    obtain ⟨r, hr⟩ := he.pow_of_ne_zero hm.ne'
    exact ⟨r, by rw [hr, two_mul]⟩
  exact Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_left.mpr hodd) htwo hplus
