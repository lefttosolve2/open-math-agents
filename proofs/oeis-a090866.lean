import OMAStatements.S_oeis_a090866

/-!
# OEIS A090866: if infinitely many primes `p = 4r + 1` with `r` prime exist, then 2 is a
primitive root of infinitely many primes

Written with Claude Code (AI-assisted).

The mathematics is Chebyshev's classical observation, recorded by Jonathan Sondow in the OEIS
entry A090866: 2 is a primitive root of every prime `p = 4r + 1` with `r` prime.

Paper proof. Let `p = 4r + 1` with `p`, `r` prime. `r = 2` gives `p = 9`, so `r` is odd and
`p % 8 = 5`; hence 2 is not a square mod `p` and by Euler's criterion `2 ^ (2r) ≠ 1`. The order
`d` of 2 divides `4r` but not `2r`. If `r ∣ d` then `d = r k` with `k ∣ 4`, and `k = 1, 2` are
excluded, so `d = 4r`. Otherwise `d ∣ 4`, `d = 1, 2` are excluded, and `d = 4` gives `p ∣ 15`,
which is impossible for `p % 8 = 5` unless `p = 5`, `r = 1`.
-/

-- Problem oeis-a090866
-- Credit: @timlantin

namespace OMA.P090866

open OMA.S_oeis_a090866

theorem order_two (p : ℕ) (h : IsTerm p) : orderOf (2 : ZMod p) = p - 1 := by
  obtain ⟨hp, h4, hr⟩ := h
  generalize hrdef : (p - 1) / 4 = r at hr
  have hpr : p = 4 * r + 1 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have hrodd : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with h2 | h2
    · exfalso
      subst h2
      subst hpr
      revert hp
      norm_num
    · exact h2
  have hp8 : p % 8 = 5 := by omega
  have hp2 : p ≠ 2 := by omega
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h1
    have := Nat.le_of_dvd (by norm_num) h1
    have := hp.two_le
    omega
  have hns : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]
    omega
  have hpow : (2 : ZMod p) ^ (2 * r) ≠ 1 := by
    intro h1
    apply hns
    rw [ZMod.euler_criterion p h20]
    have : p / 2 = 2 * r := by omega
    rw [this]
    exact h1
  have hd4 : orderOf (2 : ZMod p) ∣ 4 * r := by
    have := ZMod.orderOf_dvd_card_sub_one h20
    have h3 : p - 1 = 4 * r := by omega
    rwa [h3] at this
  have hnd : ¬ orderOf (2 : ZMod p) ∣ 2 * r := by
    intro hdv
    exact hpow (orderOf_dvd_iff_pow_eq_one.mp hdv)
  have hne4 : orderOf (2 : ZMod p) ≠ 4 := by
    intro h4o
    have h16 : (2 : ZMod p) ^ 4 = 1 := by
      rw [← h4o]
      exact pow_orderOf_eq_one _
    have h15 : ((15 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination h16
    rw [ZMod.natCast_eq_zero_iff] at h15
    have hle := Nat.le_of_dvd (by norm_num) h15
    have hcases : r = 1 ∨ r = 3 := by omega
    rcases hcases with h1 | h1
    · subst h1
      exact Nat.not_prime_one hr
    · subst h1
      subst hpr
      omega
  generalize orderOf (2 : ZMod p) = d at hd4 hnd hne4 ⊢
  rcases Nat.coprime_or_dvd_of_prime hr d with hc | hdv
  · have hd : d ∣ 4 := (Nat.Coprime.dvd_of_dvd_mul_right hc.symm hd4)
    have hle := Nat.le_of_dvd (by norm_num) hd
    have hpos := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    exfalso
    rcases hcases with h1 | h1 | h1 | h1
    · subst h1; exact hnd (one_dvd _)
    · subst h1; exact hnd (Dvd.intro _ rfl)
    · subst h1; revert hd; norm_num
    · exact hne4 h1
  · obtain ⟨k, rfl⟩ := hdv
    have hk : k ∣ 4 := by
      apply Nat.dvd_of_mul_dvd_mul_left hr.pos
      rwa [mul_comm r 4]
    have hle := Nat.le_of_dvd (by norm_num) hk
    have hpos := Nat.pos_of_dvd_of_pos hk (by norm_num)
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hcases with h1 | h1 | h1 | h1
    · subst h1; exact absurd (Dvd.intro_left 2 (by ring)) hnd
    · subst h1; exact absurd (Dvd.intro_left 1 (by ring)) hnd
    · subst h1; revert hk; norm_num
    · subst h1; omega

end OMA.P090866

theorem OMA.solution : type_of% @OMA.S_oeis_a090866.main := by
  intro hinf
  refine hinf.mono ?_
  intro p hp
  exact ⟨hp.1, OMA.P090866.order_two p hp⟩
