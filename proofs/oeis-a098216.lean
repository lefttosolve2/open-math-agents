import OMAStatements.S_oeis_a098216

open OMA.S_oeis_a098216 in
theorem OMA.solution : type_of% @OMA.S_oeis_a098216.main := by
  intro goldbachH k hk rep
  obtain ⟨j, hj⟩ := hk
  constructor
  · constructor
    · rintro ⟨p, q, hp, hq, hsum⟩
      have := hp.two_le
      have := hq.two_le
      omega
    · intro hk1
      exact goldbachH (k + 1) (by omega) ⟨j + 1, by omega⟩
  · intro p q hp hq hsum hne
    have hφ := Nat.totient_mul (hp.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)))
    rw [Nat.totient_prime hp, Nat.totient_prime hq] at hφ
    have cancel (a b : ℕ) : (a + 1) * (b + 1) - a * b = a + b + 1 := by
      rw [Nat.succ_mul, Nat.mul_succ]
      omega
    have hp1 := Nat.sub_add_cancel hp.one_le
    have hq1 := Nat.sub_add_cancel hq.one_le
    have h := cancel (p - 1) (q - 1)
    rw [hp1, hq1, ← hφ] at h
    have value : p * q - (p * q).totient = k := by omega
    exact ⟨value, Nat.mul_pos hp.pos hq.pos, Nat.not_prime_mul hp.ne_one hq.ne_one, value ▸ rep⟩
