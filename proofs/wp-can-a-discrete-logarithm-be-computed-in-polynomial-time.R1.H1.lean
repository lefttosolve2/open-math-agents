import OMAReductions.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1

theorem OMA.solution : OMA.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1.H1 := by
  rintro ⟨f, hf_poly, hf⟩
  refine ⟨f, hf_poly, ?_⟩
  intro p g h hp hg hh hord hh0
  have : Fact p.Prime := ⟨hp⟩
  have hh_pos : 1 ≤ h := by
    by_contra hlt
    have hh_eq : h = 0 := by omega
    subst hh_eq
    exact hh0 (by simp)
  have hg_ne0 : g ≠ 0 := by
    intro hg0
    subst hg0
    rw [Nat.cast_zero] at hord
    have h0 : orderOf (0 : ZMod p) = 0 := by
      rw [orderOf_eq_zero_iff']
      intro n hn
      rw [zero_pow hn.ne']
      exact zero_ne_one
    have hp2 : 2 ≤ p := hp.two_le
    omega
  by_cases hp2 : p = 2
  · subst hp2
    have hh1 : h = 1 := by omega
    have hg1 : g = 1 := by omega
    subst hh1
    subst hg1
    simp
  · have hodd : Odd p := hp.odd_of_ne_two hp2
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hg_ne1 : g ≠ 1 := by
      intro hg1
      subst hg1
      rw [Nat.cast_one, orderOf_one] at hord
      omega
    have hg2 : 2 ≤ g := by omega
    have hlucas : ∀ q : ℕ, q.Prime → q ∣ (p - 1) → ¬ g ^ ((p - 1) / q) ≡ 1 [MOD p] := by
      intro q hq hqdvd hmod
      have hpow : (g : ZMod p) ^ ((p - 1) / q) = 1 := by
        have hcast : ((g ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
          (ZMod.natCast_eq_natCast_iff _ _ p).2 hmod
        simpa using hcast
      have hdvd : orderOf (g : ZMod p) ∣ (p - 1) / q := orderOf_dvd_of_pow_eq_one hpow
      rw [hord] at hdvd
      have hq_pos : 0 < (p - 1) / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) hq.pos
      have hle : p - 1 ≤ (p - 1) / q := Nat.le_of_dvd hq_pos hdvd
      have hlt : (p - 1) / q < p - 1 := Nat.div_lt_self (by omega) hq.one_lt
      omega
    have hres := hf p g h hp hodd hg2 hg hh_pos hh hlucas
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ p).2 hres
    simpa using hcast
