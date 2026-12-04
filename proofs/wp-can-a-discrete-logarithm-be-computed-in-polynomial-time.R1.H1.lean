import OMAReductions.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1

/-!
Bridge for the discrete-logarithm reduction: the same polynomial-time machine `f` that solves
the odd-prime, Lucas-criterion, `Nat.ModEq` form also solves the original `ZMod p` form.
For `p = 2` the only generator is `g = 1` and the only target is `h = 1`, so any output works.
For odd `p`, a generator of order `p - 1` satisfies `2 ≤ g`, and no `g ^ ((p - 1) / q)` with
`q` prime can be `1` (else the order would divide a smaller positive number); the congruence
conclusion converts to equality in `ZMod p`.
-/

open OMA.S_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time

namespace OMABridgeDLogR1H1

theorem bridge : OMA.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1.H1 := by
  intro hH2
  obtain ⟨f, hf, hspec⟩ := hH2
  refine ⟨f, hf, ?_⟩
  intro p g h hp hg hh hord hh0
  rcases hp.eq_two_or_odd' with rfl | hodd
  · interval_cases g <;> interval_cases h
    · exact absurd rfl hh0
    · exfalso
      rw [orderOf_eq_one_iff] at hord
      exact absurd hord (by decide)
    · exact absurd rfl hh0
    · simp
  · have : Fact p.Prime := ⟨hp⟩
    have hp3 : 3 ≤ p := by
      rcases hodd with ⟨k, hk⟩
      have := hp.two_le
      omega
    have hpow : (g : ZMod p) ^ (p - 1) = 1 := by
      rw [← hord]; exact pow_orderOf_eq_one _
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [Nat.cast_zero, zero_pow (by omega)] at hpow
      exact zero_ne_one hpow
    have hg1 : g ≠ 1 := by
      rintro rfl
      rw [Nat.cast_one, orderOf_one] at hord
      omega
    have hh1 : h ≠ 0 := by
      rintro rfl
      exact hh0 Nat.cast_zero
    have key := hspec p g h hp hodd (by omega) hg (by omega) hh ?_
    · have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr key
      push_cast at this
      exact this
    · intro q hq hqd hmod
      have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      push_cast at h1
      have hdvd := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hdvd
      have hpos : 0 < (p - 1) / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqd) hq.pos
      have hlt : (p - 1) / q < p - 1 := Nat.div_lt_self (by omega) hq.one_lt
      have := Nat.le_of_dvd hpos hdvd
      omega

end OMABridgeDLogR1H1

theorem OMA.solution : OMA.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1.H1 :=
  OMABridgeDLogR1H1.bridge
