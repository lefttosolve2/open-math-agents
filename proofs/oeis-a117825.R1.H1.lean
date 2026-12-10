import OMAReductions.R_oeis_a117825_R1

theorem OMA.solution : OMA.R_oeis_a117825_R1.H1 := by
  intro h q hh hd hq hqh hqd
  let δ := OMA.S_oeis_a117825.dist h
  change 1 < δ at hd
  change q ∣ δ at hqd
  let D : Set ℕ := {k | (h + k).Prime ∨ (k ≤ h ∧ (h - k).Prime)}
  have occupied : D.Nonempty := by
    obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes h
    refine ⟨p - h, Or.inl ?_⟩
    rwa [Nat.add_sub_of_le hp]
  have nearest : (h + δ).Prime ∨ (δ ≤ h ∧ (h - δ).Prime) :=
    Nat.sInf_mem occupied
  have qle : q ≤ h := Nat.le_of_dvd hh hqh
  rcases nearest with above | ⟨inside, below⟩
  · have eqn : q = h + δ :=
      (Nat.dvd_prime_two_le above hq.two_le).mp (dvd_add hqh hqd)
    omega
  · have eqn : q = h - δ :=
      (Nat.dvd_prime_two_le below hq.two_le).mp (Nat.dvd_sub hqh hqd)
    have twice : 2 * q ≤ h := by
      obtain ⟨k, hk⟩ := hqh
      have hk2 : 2 ≤ k := by
        by_contra! hk2
        interval_cases k <;> simp at hk <;> omega
      rw [hk, Nat.mul_comm 2 q]
      exact Nat.mul_le_mul_left _ hk2
    obtain ⟨p, prime, larger, limit⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
    have ple : p ≤ h := limit.trans twice
    have member : h - p ∈ D := Or.inr ⟨Nat.sub_le _ _, by simpa [Nat.sub_sub_self ple] using prime⟩
    have smaller : δ ≤ h - p := Nat.sInf_le member
    omega

