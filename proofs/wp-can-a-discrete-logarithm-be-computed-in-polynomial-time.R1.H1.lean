import OMAReductions.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1

theorem OMA.solution :
    OMA.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1.H1 := by
  rintro ⟨f, hf, hspec⟩
  refine ⟨f, hf, ?_⟩
  intro p g h hp hgp hhp hord hh0
  haveI := Fact.mk hp
  have hpow : (g : ZMod p) ^ (p - 1) = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one _
  have hh1 : 1 ≤ h := by
    rcases Nat.eq_zero_or_pos h with h0 | h1
    · subst h0
      simp at hh0
    · exact h1
  rcases hp.eq_two_or_odd' with rfl | hodd
  · have ho : orderOf (g : ZMod 2) = 1 := by omega
    have hg1 : (g : ZMod 2) = 1 := orderOf_eq_one_iff.mp ho
    have : h = 1 := by omega
    subst this
    rw [hg1, one_pow, Nat.cast_one]
  · have hp3 : 3 ≤ p := by
      rcases hodd with ⟨k, hk⟩
      have := hp.two_le
      omega
    have hg2 : 2 ≤ g := by
      by_contra hlt
      have hlt' : g < 2 := by omega
      interval_cases g
      · rw [Nat.cast_zero, zero_pow (by omega)] at hpow
        exact zero_ne_one hpow
      · rw [Nat.cast_one, orderOf_one] at hord
        omega
    have hluc : ∀ q : ℕ, q.Prime → q ∣ (p - 1) → ¬ g ^ ((p - 1) / q) ≡ 1 [MOD p] := by
      intro q hq hqd hmod
      have h1 : (g : ZMod p) ^ ((p - 1) / q) = 1 := by
        have := (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod
        simpa using this
      have h2 := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at h2
      have hq2 := hq.two_le
      have hpos : 0 < (p - 1) / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqd) (by omega)
      have hlt : (p - 1) / q < p - 1 := Nat.div_lt_self (by omega) (by omega)
      have := Nat.le_of_dvd hpos h2
      omega
    have hx := hspec p g h hp hodd hg2 hgp hh1 hhp hluc
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 hx
    simpa using this
