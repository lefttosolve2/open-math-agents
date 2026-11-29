import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1
import Mathlib

/-! Twin of step `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H1.R1.H2` (the same `H2` statement in
reduction #81797); this is the proof our fleet wrote for that twin, with the target changed.

A prime `q > 3` with `ordCompl[2] (1 + q) = 1` has `q + 1 = 2 ^ k` with `k = (1 + q).factorization 2`.
Then `k ≥ 3`, so `8 ∣ q + 1`; `q` and `q + 1 = 2 ^ k` are prime to 3, so `q ≡ 1 [MOD 3]`; together
`q % 24 = 7`. Since `2 ^ k ≡ 1 [MOD q]`, `2 ^ a + 1 ≡ 2 ^ (a % k) + 1 [MOD q]`, and
`0 < 2 ^ (a % k) + 1 ≤ 2 ^ (k - 1) + 1 < q`, so `q` divides no `2 ^ a + 1`. -/

namespace MersenneSeed

/-- A prime `q > 3` with `q + 1 = 2 ^ k` has `3 ≤ k`, `q % 24 = 7`, and divides no `2 ^ a + 1`. -/
theorem mersenne_facts (q k a : ℕ) (hq : q.Prime) (h3 : 3 < q) (hk : q + 1 = 2 ^ k) :
    7 ≤ q ∧ q % 24 = 7 ∧ ¬ q ∣ 2 ^ a + 1 := by
  have hk3 : 3 ≤ k := by
    by_contra h
    have : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h8 : 8 ∣ q + 1 := by
    rw [hk]
    exact (pow_dvd_pow 2 hk3 : 2 ^ 3 ∣ 2 ^ k)
  have hnot3 : ¬ 3 ∣ q + 1 := by
    rw [hk]
    intro h
    have := (Nat.prime_three.dvd_of_dvd_pow h)
    omega
  have hq3 : ¬ 3 ∣ q := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 h
    omega
  obtain ⟨c, hc⟩ := h8
  have hm1 : (q + 1) % 3 ≠ 0 := fun h => hnot3 (Nat.dvd_of_mod_eq_zero h)
  have hm2 : q % 3 ≠ 0 := fun h => hq3 (Nat.dvd_of_mod_eq_zero h)
  have h8' : q % 8 = 7 := by omega
  have h3' : q % 3 = 1 := by omega
  have e1 : q % 24 % 8 = q % 8 := Nat.mod_mod_of_dvd q (by norm_num)
  have e2 : q % 24 % 3 = q % 3 := Nat.mod_mod_of_dvd q (by norm_num)
  have e3 : q % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have h24 : q % 24 = 7 := by
    generalize q % 24 = r at e1 e2 e3
    interval_cases r <;> omega
  refine ⟨by omega, h24, ?_⟩
  intro hdvd
  -- `2 ^ k ≡ 1 [MOD q]`, so `2 ^ a + 1 ≡ 2 ^ (a % k) + 1 [MOD q]`.
  have hk1 : 2 ^ k ≡ 1 [MOD q] := by
    rw [← hk]
    exact Nat.add_modEq_left
  have hred : 2 ^ a + 1 ≡ 2 ^ (a % k) + 1 [MOD q] := by
    have ha : a = k * (a / k) + a % k := (Nat.div_add_mod a k).symm
    have hpow : (2 ^ k) ^ (a / k) ≡ 1 ^ (a / k) [MOD q] := hk1.pow _
    rw [one_pow] at hpow
    have hmul : (2 ^ k) ^ (a / k) * 2 ^ (a % k) ≡ 1 * 2 ^ (a % k) [MOD q] :=
      hpow.mul_right _
    rw [one_mul, ← pow_mul, ← pow_add, ← ha] at hmul
    exact hmul.add_right 1
  have hs : q ∣ 2 ^ (a % k) + 1 := (hred.dvd_iff (dvd_refl q)).1 hdvd
  have hlt : a % k < k := Nat.mod_lt _ (by omega)
  have hsmall : 2 ^ (a % k) * 2 ≤ 2 ^ k := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) hlt
  have hle := Nat.le_of_dvd (by positivity) hs
  omega

end MersenneSeed

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1.H2 := by
  intro q a hq h3 hm
  have hself := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [hm, mul_one] at hself
  exact MersenneSeed.mersenne_facts q ((1 + q).factorization 2) a hq h3 (by omega)
