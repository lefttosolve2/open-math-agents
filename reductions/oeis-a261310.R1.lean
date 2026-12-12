import OMAStatements.S_oeis_a261310

-- Reduction oeis-a261310.R1 of A261310: a(n+1) = abs(a(n) - gcd(a(n), 10n+9)), a(1) = 1.
-- Credit: @para1lel
-- The rolling value 10(n+a(n))+9 is constant during a unit decrement.
-- A composite rolling value can persist safely as long as its least prime
-- divisor is at most a(n). This reduction proves safety at resets and during
-- unit decrements, leaving only the two kinds of nonunit gcd step.
-- The rolling-value observation and phase structure were noted by @Hasler
-- on OEIS A261310 and in the 2026-12-09 fleet note in the problem brief.

namespace OMA.R_oeis_a261310_R1

open OMA.S_oeis_a261310

private theorem reset {n : ℕ} (hn : 1 ≤ n) (hz : a n = 0) :
    a (n + 1) = 10 * n + 9 := by
  simp only [a.eq_2, if_neg (show n ≠ 0 by omega), hz, Nat.gcd_zero_left, Nat.cast_zero, zero_sub,
    Int.natAbs_neg, Int.natAbs_natCast]

private theorem decrease {n : ℕ} (hn : 1 ≤ n) (hv : 0 < a n) :
    a (n + 1) = a n - (a n).gcd (10 * n + 9) := by
  rw [a, if_neg (show n ≠ 0 by omega), ← Int.natCast_sub (Nat.gcd_le_left _ hv),
    Int.natAbs_natCast]

private theorem gcd_rolling (n v : ℕ) :
    v.gcd (10 * n + 9) = v.gcd (10 * (n + v) + 9) := by
  rw [show 10 * (n + v) + 9 = 10 * n + 9 + 10 * v by omega,
    Nat.gcd_add_mul_right_right]

private theorem factor_within {c v : ℕ} (hc : 0 < c) (hnp : ¬ c.Prime)
    (hs : c ≤ v ^ 2) : c.minFac ≤ v := by
  by_contra! h
  exact (not_lt_of_ge ((Nat.minFac_sq_le_self hc hnp).trans hs))
    (Nat.pow_lt_pow_left h (by decide))

private theorem reset_safe {n : ℕ} (hn : 1 ≤ n) (hz : a n = 0)
    (hc : ¬ (10 * (n + 1 + a (n + 1)) + 9).Prime) :
    (10 * (n + 1 + a (n + 1)) + 9).minFac ≤ a (n + 1) := by
  rw [reset hn hz] at hc ⊢
  let d := 10 * n + 9
  have hd : 19 ≤ d := by dsimp [d]; omega
  have he : 10 * (n + 1 + (10 * n + 9)) + 9 = 11 * d + 10 := by dsimp [d]; omega
  rw [he] at hc ⊢
  change (11 * d + 10).minFac ≤ d
  apply factor_within (by omega) hc
  have hmul := Nat.mul_le_mul_right d hd
  rw [pow_two]
  omega

private theorem unit_safe {n : ℕ} (hn : 1 ≤ n) (hv : 0 < a n)
    (hg : (a n).gcd (10 * n + 9) = 1)
    (h : ¬ (10 * (n + a n) + 9).Prime → (10 * (n + a n) + 9).minFac ≤ a n)
    (hc : ¬ (10 * (n + 1 + a (n + 1)) + 9).Prime) :
    (10 * (n + 1 + a (n + 1)) + 9).minFac ≤ a (n + 1) := by
  have hstep : a (n + 1) = a n - 1 := by rw [decrease hn hv, hg]
  have he : 10 * (n + 1 + a (n + 1)) + 9 = 10 * (n + a n) + 9 := by omega
  rw [he] at hc ⊢
  have hle := h hc
  let c := 10 * (n + a n) + 9
  change c.minFac ≤ a n at hle
  have hnEq : a n ≠ c.minFac := by
    intro heq
    have hd := Nat.minFac_dvd c
    rw [← heq] at hd
    have hg' : (a n).gcd c = 1 := (gcd_rolling n (a n)).symm.trans hg
    have hval : a n = 1 := (Nat.gcd_eq_left_iff_dvd.mpr hd).symm.trans hg'
    have hp := Nat.minFac_prime (show c ≠ 1 by dsimp [c]; omega)
    have htwo := hp.two_le
    omega
  change c.minFac ≤ a (n + 1)
  omega

/-- A nonunit gcd jump that reaches zero produces a prime rolling value. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1 < a n → (a n).gcd (10 * n + 9) = a n → (10 * n + 19).Prime

/-- When a nonunit gcd jump leaves a positive remainder, a composite rolling value
still has a prime divisor at most that remainder. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let g := (a n).gcd (10 * n + 9)
    1 < g → g < a n → (10 * (n + a n) + 9).minFac ≤ a n →
    let c := 10 * (n + 1 + (a n - g)) + 9
    ¬ c.Prime → (a n - g) ^ 2 < c → c.minFac ≤ a n - g

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261310.main := by
  intro hkill hjump
  have safe : ∀ n : ℕ, 1 ≤ n → ¬ (10 * (n + a n) + 9).Prime →
      (10 * (n + a n) + 9).minFac ≤ a n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num [a, Nat.prime_def_minFac]
    | succ n hn ih =>
        intro hc
        by_cases hz : a n = 0
        · exact reset_safe hn hz hc
        have hv : 0 < a n := Nat.pos_of_ne_zero hz
        let g := (a n).gcd (10 * n + 9)
        have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hv
        have hgle : g ≤ a n := Nat.gcd_le_left _ hv
        by_cases hg : g = 1
        · exact unit_safe hn hv hg ih hc
        have hgt : 1 < g := by omega
        have hstep : a (n + 1) = a n - g := decrease hn hv
        by_cases heq : g = a n
        · exfalso
          apply hc
          rw [hstep, heq, Nat.sub_self, Nat.add_zero,
            show 10 * (n + 1) + 9 = 10 * n + 19 by omega]
          exact hkill n hn (by omega) heq
        have hlt : g < a n := by omega
        have hc' : ¬ (10 * (n + a n) + 9).Prime := by
          intro hp
          have hd : g ∣ 10 * (n + a n) + 9 := by
            change (a n).gcd (10 * n + 9) ∣ 10 * (n + a n) + 9
            rw [gcd_rolling n (a n)]
            exact Nat.gcd_dvd_right _ _
          rcases hp.eq_one_or_self_of_dvd g hd with h | h <;> omega
        let c := 10 * (n + 1 + (a n - g)) + 9
        rw [hstep] at hc ⊢
        change c.minFac ≤ a n - g
        by_cases hsmall : (a n - g) ^ 2 < c
        · exact hjump n hn hgt hlt (ih hc') hc hsmall
        · exact factor_within (by dsimp [c]; omega) hc (Nat.le_of_not_gt hsmall)
  intro n hn hz
  by_contra hc
  have h := safe n hn (by simpa [hz] using hc)
  have hp := Nat.minFac_prime (show 10 * (n + a n) + 9 ≠ 1 by omega)
  have := hp.two_le
  omega

end OMA.R_oeis_a261310_R1
