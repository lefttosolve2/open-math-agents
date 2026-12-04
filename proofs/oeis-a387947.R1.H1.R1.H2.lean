import OMAReductions.R_oeis_a387947_R1_H1_R1

/- Squares of multiples of an odd prime `p` agree modulo `p ^ 2`. Conversely, if
`0 < r - s < p ^ 2`, then `r - s` cannot be divisible by `p ^ 2`, so `p` divides
both `r - 1` and `s - 1`. -/
theorem OMA.solution : OMA.R_oeis_a387947_R1_H1_R1.H2 := by
  intro p r s hp hp2 hr hs hsr hrle
  have hp2ne : p ≠ 2 := by omega
  have hpodd : Odd p := hp.odd_of_ne_two hp2ne
  have hr2 : 2 ≤ r := hr.two_le
  have hs2 : 2 ≤ s := hs.two_le
  have hsle : s ≤ r := le_of_lt hsr
  have hsqle : (s - 1) ^ 2 ≤ (r - 1) ^ 2 :=
    Nat.pow_le_pow_left (show s - 1 ≤ r - 1 by omega) 2
  have hdiff_pos : 0 < r - s := by omega
  have hdiff_lt : r - s < p ^ 2 := by
    have hle : r - s ≤ p ^ 2 - 2 := by
      have h1 : r - s ≤ p ^ 2 - s := Nat.sub_le_sub_right hrle s
      have h2 : p ^ 2 - s ≤ p ^ 2 - 2 := Nat.sub_le_sub_left hs2 (p ^ 2)
      exact h1.trans h2
    have hlt : p ^ 2 - 2 < p ^ 2 := Nat.sub_lt (by positivity) (by decide)
    exact lt_of_le_of_lt hle hlt
  have hsum_pos : 0 < r + s - 2 := by omega
  have hsum_lt : r + s - 2 < 2 * p ^ 2 := by
    have hle : r + s ≤ 2 * p ^ 2 - 1 := by omega
    omega
  have hpoly : (r - 1) ^ 2 - (s - 1) ^ 2 = (r - s) * (r + s - 2) := by
    have h1 : r - 1 = (s - 1) + (r - s) := by omega
    have hy : (s - 1) ^ 2 ≤ ((s - 1) + (r - s)) ^ 2 := by
      simpa [h1] using hsqle
    have hsq : ((s - 1) + (r - s)) ^ 2 - (s - 1) ^ 2 =
        (r - s) * (2 * (s - 1) + (r - s)) := by
      rw [Nat.sub_eq_iff_eq_add hy]
      ring
    have hlin : 2 * (s - 1) + (r - s) = r + s - 2 := by omega
    simpa [h1, hlin] using hsq
  constructor
  · intro hcong
    have hdvd : p ^ 2 ∣ (r - s) * (r + s - 2) := by
      have hz := hcong.symm.dvd
      rw [← Nat.cast_sub hsqle, Int.natCast_dvd_natCast] at hz
      rwa [hpoly] at hz
    if hdiv : p ∣ r - s then {
      have hsqnot : ¬ p ^ 2 ∣ r - s := fun h =>
        not_le_of_gt hdiff_lt (Nat.le_of_dvd hdiff_pos h)
      obtain ⟨t, ht⟩ := hdiv
      have saved : p ∣ r - s := by
        rw [ht]
        exact dvd_mul_right _ _
      have hpt : ¬ p ∣ t := by
        intro h
        obtain ⟨u, hu⟩ := h
        apply hsqnot
        have : r - s = p ^ 2 * u := by
          rw [ht, hu]
          ring
        rw [this]
        exact dvd_mul_right _ _
      have hcancel : p ∣ t * (r + s - 2) := by
        have hmul : p * p ∣ p * (t * (r + s - 2)) := by
          simpa [ht, pow_two, mul_comm, mul_left_comm, mul_assoc] using hdvd
        exact (mul_dvd_mul_iff_left hp.ne_zero).mp hmul
      have hsum : p ∣ r + s - 2 := (hp.dvd_mul.mp hcancel).resolve_left hpt
      have h2r : (r - s) + (r + s - 2) = 2 * (r - 1) := by omega
      have h2s : (r + s - 2) - (r - s) = 2 * (s - 1) := by omega
      have hadd : p ∣ (r - s) + (r + s - 2) := dvd_add saved hsum
      have hsubd : p ∣ (r + s - 2) - (r - s) := Nat.dvd_sub hsum saved
      have hpr : p ∣ 2 * (r - 1) := by rwa [h2r] at hadd
      have hps1 : p ∣ 2 * (s - 1) := by rwa [h2s] at hsubd
      have hcop : p.Coprime 2 := hpodd.coprime_two_right
      have hr1 : p ∣ r - 1 := hcop.dvd_of_dvd_mul_left hpr
      have hs1 : p ∣ s - 1 := hcop.dvd_of_dvd_mul_left hps1
      refine ⟨?_, ?_⟩
      · exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ r)).mpr hr1).symm
      · exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ s)).mpr hs1).symm
    } else {
      have hcop : Nat.Coprime (r - s) (p ^ 2) :=
        ((hp.coprime_iff_not_dvd.2 hdiv).symm).pow_right _
      have hsum : p ^ 2 ∣ r + s - 2 := by
        obtain ⟨k, hk⟩ := hdvd
        have hrs_k : r - s ∣ k := by
          have hrs_prod : r - s ∣ p ^ 2 * k := by
            rw [← hk]
            exact dvd_mul_right _ _
          exact hcop.dvd_of_dvd_mul_left hrs_prod
        obtain ⟨m, hm⟩ := hrs_k
        have hmul : (r - s) * (r + s - 2) = (r - s) * (p ^ 2 * m) := by
          calc
            (r - s) * (r + s - 2) = p ^ 2 * k := hk
            _ = p ^ 2 * ((r - s) * m) := by rw [hm]
            _ = (r - s) * (p ^ 2 * m) := by ring
        exact ⟨m, Nat.mul_left_cancel hdiff_pos hmul⟩
      obtain ⟨k, hk⟩ := hsum
      have hkpos : 0 < k := Nat.pos_of_mul_pos_left (by simpa [hk] using hsum_pos : 0 < p ^ 2 * k)
      have hklt : k < 2 := by
        have : p ^ 2 * k < p ^ 2 * 2 := by
          simpa [hk, mul_assoc, mul_left_comm, mul_comm] using hsum_lt
        exact Nat.lt_of_mul_lt_mul_left this
      have hk1 : k = 1 := by omega
      have hpair : r + s = p ^ 2 + 2 := by
        have : r + s - 2 = p ^ 2 := by simpa [hk1] using hk
        omega
      have hodd : Odd (r + s) := by
        rw [hpair]
        exact (hpodd.pow).add_even even_two
      rcases Nat.even_or_odd r with hrE | hrO
      · have hr2 : r = 2 := (hr.even_iff).1 hrE
        omega
      · rcases Nat.even_or_odd s with hsE | hsO
        · have hs2 : s = 2 := (hs.even_iff).1 hsE
          have hrpow : r = p ^ 2 := by omega
          exfalso
          exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (hrpow ▸ hr)
        · exfalso
          rcases hrO with ⟨a, ha⟩
          rcases hsO with ⟨b, hb⟩
          have hev : Even (r + s) := ⟨a + b + 1, by omega⟩
          exact Nat.not_odd_iff_even.mpr hev hodd
    }
  · rintro ⟨hr1, hs1⟩
    have hr0 : p ∣ r - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ r)).mp hr1.symm
    have hs0 : p ∣ s - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ s)).mp hs1.symm
    obtain ⟨a, ha⟩ := hr0
    obtain ⟨b, hb⟩ := hs0
    have hr2 : (r - 1) ^ 2 ≡ 0 [MOD p ^ 2] := by
      rw [ha]
      exact Nat.modEq_zero_iff_dvd.mpr ⟨a ^ 2, by ring⟩
    have hs2 : (s - 1) ^ 2 ≡ 0 [MOD p ^ 2] := by
      rw [hb]
      exact Nat.modEq_zero_iff_dvd.mpr ⟨b ^ 2, by ring⟩
    exact hr2.trans hs2.symm
