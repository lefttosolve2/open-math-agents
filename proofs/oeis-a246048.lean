import OMAStatements.S_oeis_a246048
import Mathlib

-- Problem: A246048, no prime power n satisfies n!^n (2n)! | (n^2)!.
-- Upstream: formal-conjectures statements/oeis-a246048.lean (declaration OMA.S_oeis_a246048.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Proof: by Legendre's formula (p-1) v_p(m!) = m - s_p(m). For n = p^(k+1) the digit sums of
-- n and n^2 are 1 and that of 2n is at most 2, so (p-1) v_p(n!^n (2n)!) >= n^2 + n - 2, which
-- exceeds (p-1) v_p((n^2)!) = n^2 - 1.

open OMA.S_oeis_a246048 Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a246048.main := by
  intro p k hp h
  haveI := Fact.mk hp
  unfold isTerm at h
  set n := p ^ (k + 1) with hn
  have hn2 : 2 ≤ n := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  have hv : padicValNat p (n.factorial ^ n * (2 * n).factorial) ≤
      padicValNat p ((n ^ 2).factorial) :=
    (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp (dvd_trans pow_padicValNat_dvd h)
  rw [padicValNat.mul (pow_ne_zero _ (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    padicValNat.pow] at hv
  have hm := Nat.mul_le_mul_left (p - 1) hv
  rw [Nat.mul_add, mul_left_comm (p - 1) n] at hm
  have digits_mul (j c : ℕ) (hc : 0 < c) : (digits p (p ^ j * c)).sum = (digits p c).sum := by
    simp [digits_base_pow_mul hp.one_lt hc]
  have digits_pow (j : ℕ) : (digits p (p ^ j)).sum = 1 := by
    simpa [digits_of_lt p 1 (by decide) hp.one_lt] using digits_mul j 1 (by decide)
  have s2 : (digits p (2 * n)).sum ≤ 2 := by
    rw [hn, mul_comm, digits_mul _ 2 (by decide)]
    exact digit_sum_le p 2
  have e (m : ℕ) : (p - 1) * padicValNat p m.factorial + (digits p m).sum = m := by
    have := sub_one_mul_padicValNat_factorial (p := p) m
    have := digit_sum_le p m
    omega
  have e1 := e n
  have e3 := e (n ^ 2)
  rw [show (digits p n).sum = 1 from digits_pow _] at e1
  rw [show (digits p (n ^ 2)).sum = 1 by rw [hn, ← pow_mul, digits_pow]] at e3
  have en := congrArg (n * ·) e1
  nlinarith only [en, e (2 * n), e3, hm, s2, hn2]
