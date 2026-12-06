import OMAStatements.S_mo_458806

theorem OMA.solution : type_of% @OMA.S_mo_458806.main := by
  intro z
  constructor
  · intro h
    have hne0 : z ≠ 0 := by
      rintro rfl
      exact h 2 Nat.prime_two (dvd_zero _)
    have h1 : z.natAbs = 1 := by
      by_contra hne1
      have hm_prime : z.natAbs.minFac.Prime := Nat.minFac_prime hne1
      have hdvd : (z.natAbs.minFac : ℤ) ∣ z := Int.natCast_dvd.mpr (Nat.minFac_dvd z.natAbs)
      exact h z.natAbs.minFac hm_prime hdvd
    rcases Int.natAbs_eq z with hz | hz
    · left; omega
    · right; omega
  · rintro (rfl | rfl) p hp hdvd
    · exact hp.not_dvd_one (Int.ofNat_dvd.mp hdvd)
    · exact hp.not_dvd_one (Int.ofNat_dvd.mp (dvd_neg.mp hdvd))
