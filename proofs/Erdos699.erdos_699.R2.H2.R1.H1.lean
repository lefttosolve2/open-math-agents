import OMAReductions.R_Erdos699_erdos_699_R2_H2_R1

-- Step Erdos699.erdos_699.R2.H2.R1.H1: hypothesis H1 of reduction Erdos699.erdos_699.R2.H2.R1
-- H1 := ∀ n j : ℕ, 4 ≤ j → j ≤ n / 2 → (n / 2 - 1).primeFactors.card ≤ 2 → 3 ∣ n.choose 3 →
--   ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)
-- Proof ported from the author's local Erdős 699 project (Erdos699I3ThreeFactor.lean
-- and its dependency chain), which proves the two-prime i=3 slice unconditionally.

import Mathlib
set_option maxRecDepth 2000000 in
section

/- ===== from Erdos699Partial ===== -/

/-!
Partial results for Erdős 699. This file does not prove the bounty target.
The main result covers i = 3 when 16 does not divide n.choose 3.
-/

namespace Erdos699Partial

/-- A divisor of one binomial coefficient, coprime to another, transfers
to a binomial coefficient with a smaller upper argument. -/
theorem divisor_transfer {n i j d : ℕ} (hij : i ≤ j)
    (hd : d ∣ n.choose i) (hc : d.Coprime (n.choose j)) : d ∣ j.choose i := by
  apply hc.dvd_mul_left.mp
  rw [Nat.choose_mul hij]
  exact dvd_mul_of_dvd_left hd _

/-- The same divisor transfers to both complementary upper arguments. -/
theorem divisor_transfer_both {n i j d : ℕ} (hij : i ≤ j) (hik : i ≤ n - j)
    (hjn : j ≤ n) (hd : d ∣ n.choose i) (hc : d.Coprime (n.choose j)) :
    d ∣ (j.choose i).gcd ((n - j).choose i) := by
  apply Nat.dvd_gcd (divisor_transfer hij hd hc)
  apply divisor_transfer hik hd
  rwa [Nat.choose_symm hjn]

theorem six_mul_choose_three (n : ℕ) :
    6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  simpa [Nat.descFactorial_succ, Nat.factorial, mul_comm, mul_left_comm, mul_assoc]
    using h.symm

/-- Doubling the upper argument increases a third binomial coefficient
by strictly more than a factor of eight. -/
theorem eight_mul_choose_three_lt {n j : ℕ} (hj : 3 ≤ j) (hjn : 2 * j ≤ n) :
    8 * j.choose 3 < n.choose 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
  have h1 := six_mul_choose_three (2 * (k + 3))
  have h2 := six_mul_choose_three (k + 3)
  rw [show 2 * (k + 3) - 1 = 2 * k + 5 by omega,
    show 2 * (k + 3) - 2 = 2 * k + 4 by omega] at h1
  rw [show k + 3 - 1 = k + 2 by omega,
    show k + 3 - 2 = k + 1 by omega] at h2
  have hs : 8 * (k + 3).choose 3 < (2 * (k + 3)).choose 3 := by
    nlinarith
  exact hs.trans_le (Nat.choose_le_choose 3 hjn)

/-- An odd divisor larger than j.choose 3 forces an eligible common prime. -/
theorem common_prime_of_large_odd_divisor {n j v : ℕ}
    (hj : 3 ≤ j) (hv : Odd v) (hvn : v ∣ n.choose 3)
    (hlarge : j.choose 3 < v) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  have hnc : ¬v.Coprime (n.choose j) := by
    intro hc
    have hle := Nat.le_of_dvd (Nat.choose_pos hj) (divisor_transfer hj hvn hc)
    omega
  obtain ⟨p, hp, hpv, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hp2 : p ≠ 2 := by
    intro heq
    subst p
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hv.coprime_two_left) hpv
  exact ⟨p, hp, by have := hp.two_le; omega, Nat.dvd_gcd (hpv.trans hvn) hpj⟩

/-- A cofactor at most eight gives the size condition in the preceding lemma. -/
theorem i3_of_small_cofactor {n j d v : ℕ} (hj : 3 < j) (hjn : j ≤ n / 2)
    (hd : d ≤ 8) (hv : Odd v) (heq : n.choose 3 = d * v) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  have hsize := eight_mul_choose_three_lt (by omega : 3 ≤ j) (by omega : 2 * j ≤ n)
  apply common_prime_of_large_odd_divisor (by omega) hv
    (by rw [heq]; exact dvd_mul_left v d)
  by_contra h
  have hle : d * v ≤ 8 * j.choose 3 := Nat.mul_le_mul hd (by omega)
  omega

/-- The i = 3 case of Erdős 699 outside the multiples of 16 in n.choose 3. -/
theorem i3_of_not_sixteen_dvd {n j : ℕ} (hj : 3 < j) (hjn : j ≤ n / 2)
    (h16 : ¬16 ∣ n.choose 3) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  obtain ⟨k, v, hv, heq⟩ := Nat.exists_eq_two_pow_mul_odd
    (Nat.ne_of_gt (Nat.choose_pos (by omega : 3 ≤ n)))
  have hk : k ≤ 3 := by
    by_contra h
    have h4k : 4 ≤ k := by omega
    apply h16
    rw [heq]
    exact dvd_mul_of_dvd_left (show 16 ∣ 2 ^ k from pow_dvd_pow 2 h4k) _
  exact i3_of_small_cofactor hj hjn
    (show 2 ^ k ≤ 8 from (Nat.pow_le_pow_right (by decide : 0 < 2) hk)) hv heq

end Erdos699Partial

/- ===== from Erdos699CentralBand ===== -/

/-!
Formalization of the `i = 3` central-band theorem from V3R1T4S PR #464:
for `n ≥ 65536`, `4 ≤ j ≤ n / 2`, and `2 ^ 36 * (n - 2 * j) ^ 6 ≤ n ^ 5`,
an odd prime divides both `n.choose 3` and `n.choose j`.

Our proof avoids Lucas's theorem and prime-power factorizations by combining
`divisor_transfer_both` from `Erdos699Partial` with exact polynomial eliminations.
We also prove the exact `n = 2 * j` center theorem for all `n ≥ 8` and the
disjointness bound `11 ≤ t` showing that the central band is disjoint from
all low-`v₂` (`4 ≤ t ≤ 10`, in particular the `t ∈ {4, 5}` genus-1) families.
-/

namespace Erdos699Partial

/-- An odd divisor of `n * (n - 1) * (n - 2)` divides `3 * v`, where `v` is the
cofactor in `n.choose 3 = 2 ^ t * v`. -/
theorem odd_dvd_three_mul_of_choose_three {n t v m : ℕ}
    (heq : n.choose 3 = 2 ^ t * v) (hm : Odd m)
    (hdvd : m ∣ n * (n - 1) * (n - 2)) : m ∣ 3 * v := by
  have h6 := six_mul_choose_three n
  have hmul : n * (n - 1) * (n - 2) = 2 ^ (t + 1) * (3 * v) := by
    rw [← h6, heq]; ring
  rw [hmul] at hdvd
  have hcop : m.Coprime (2 ^ (t + 1)) := hm.coprime_two_right.pow_right (t + 1)
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Cancelling a factor of 2 in `ℤ` when dividing by an odd natural number. -/
theorem int_odd_dvd_of_dvd_two_mul {m : ℕ} {x : ℤ} (hm : Odd m)
    (h : (m : ℤ) ∣ 2 * x) : (m : ℤ) ∣ x := by
  rw [← Int.natAbs_dvd_natAbs] at h ⊢
  rw [Int.natAbs_mul] at h
  have h2 : m ∣ 2 * x.natAbs := by simpa using h
  have h3 : m ∣ x.natAbs := hm.coprime_two_right.dvd_of_dvd_mul_left h2
  simpa using h3

/-- Divisibility of `j.choose 3` transfers to the integer cubic polynomial. -/
theorem int_three_mul_dvd_cubic {j v : ℕ} (hj : 3 ≤ j) (hv : v ∣ j.choose 3) :
    (3 * (v : ℤ)) ∣ (j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) - 2) := by
  have h6 := six_mul_choose_three j
  have hd : 3 * v ∣ j * (j - 1) * (j - 2) := by
    rw [← h6]
    exact (mul_dvd_mul_left 3 hv).trans ⟨2, by ring⟩
  have hcast : ((3 * v : ℕ) : ℤ) ∣ ((j * (j - 1) * (j - 2) : ℕ) : ℤ) :=
    Int.ofNat_dvd.mpr hd
  obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 2 := ⟨j - 2, by omega⟩
  rw [show j0 + 2 - 1 = j0 + 1 by omega, show j0 + 2 - 2 = j0 by omega] at hcast
  have heq : (((j0 + 2) * (j0 + 1) * j0 : ℕ) : ℤ) =
      ((j0 + 2 : ℕ) : ℤ) * (((j0 + 2 : ℕ) : ℤ) - 1) * (((j0 + 2 : ℕ) : ℤ) - 2) := by
    push_cast; ring
  rw [heq] at hcast
  simpa using hcast

/-- Polynomial specialization of the two-sided cubic divisibilities modulo `N`, `N - 1`, `N - 2`. -/
theorem cubic_mod_relations {M N J : ℤ}
    (hj : M ∣ J * (J - 1) * (J - 2))
    (hk : M ∣ (N - J) * (N - J - 1) * (N - J - 2)) :
    (M ∣ N → M ∣ 6 * (N - 2 * J) ^ 2) ∧
    (M ∣ N - 1 → M ∣ 3 * ((N - 2 * J) ^ 2 - 1)) ∧
    (M ∣ N - 2 → M ∣ (N - 2 * J) * ((N - 2 * J) ^ 2 - 4)) := by
  have hsum : M ∣ 4 * (J * (J - 1) * (J - 2)) + 4 * ((N - J) * (N - J - 1) * (N - J - 2)) :=
    dvd_add (dvd_mul_of_dvd_right hj 4) (dvd_mul_of_dvd_right hk 4)
  refine ⟨?_, ?_, ?_⟩
  · intro hN
    have hid : 6 * (N - 2 * J) ^ 2 =
        N * ((N - 2) * (N - 4) + 3 * (N - 2 * J) ^ 2) -
        (4 * (J * (J - 1) * (J - 2)) + 4 * ((N - J) * (N - J - 1) * (N - J - 2))) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_left hN _) hsum
  · intro hN1
    have hid : 3 * ((N - 2 * J) ^ 2 - 1) =
        (N - 1) * ((N - 1) ^ 2 - 3 * (N - 1) - 1 + 3 * (N - 2 * J) ^ 2) -
        (4 * (J * (J - 1) * (J - 2)) + 4 * ((N - J) * (N - J - 1) * (N - J - 2))) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_left hN1 _) hsum
  · intro hN2
    have hid : (N - 2 * J) * ((N - 2 * J) ^ 2 - 4) =
        (N - 2) * ((N - 2) ^ 2 - 3 * (N - 2) * (N - 2 * J) + 3 * (N - 2 * J) ^ 2 - 4) -
        8 * (J * (J - 1) * (J - 2)) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_left hN2 _) (dvd_mul_of_dvd_right hj 8)

/-- Combined modular divisibilities for any odd divisor `m` of `n * (n - 1) * (n - 2)`. -/
theorem odd_factor_mod_relations {n j t v m : ℕ}
    (hj : 3 ≤ j) (hjn : 2 * j ≤ n) (heq : n.choose 3 = 2 ^ t * v)
    (hvj : v ∣ j.choose 3) (hvk : v ∣ (n - j).choose 3)
    (hm : Odd m) (hmdvd : m ∣ n * (n - 1) * (n - 2)) :
    ((m : ℤ) ∣ (n : ℤ) → (m : ℤ) ∣ 6 * ((n : ℤ) - 2 * (j : ℤ)) ^ 2) ∧
    ((m : ℤ) ∣ (n : ℤ) - 1 → (m : ℤ) ∣ 3 * (((n : ℤ) - 2 * (j : ℤ)) ^ 2 - 1)) ∧
    ((m : ℤ) ∣ (n : ℤ) - 2 → (m : ℤ) ∣ ((n : ℤ) - 2 * (j : ℤ)) * (((n : ℤ) - 2 * (j : ℤ)) ^ 2 - 4)) := by
  have hm3v : (m : ℤ) ∣ 3 * (v : ℤ) := by
    simpa using Int.ofNat_dvd.mpr (odd_dvd_three_mul_of_choose_three heq hm hmdvd)
  have hcubj := hm3v.trans (int_three_mul_dvd_cubic hj hvj)
  have hcubk0 := hm3v.trans (int_three_mul_dvd_cubic (by omega : 3 ≤ n - j) hvk)
  have hcast : ((n - j : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) := by omega
  rw [hcast] at hcubk0
  exact cubic_mod_relations hcubj hcubk0

/-- The `i = 3`, `n = 2 * j` center case for all `j ≥ 4`. -/
theorem i3_even_center {n j : ℕ} (hj : 4 ≤ j) (hcenter : n = 2 * j := by omega) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  by_contra hno
  obtain ⟨t, v, hv, heq⟩ := Nat.exists_eq_two_pow_mul_odd
    (Nat.ne_of_gt (Nat.choose_pos (by omega : 3 ≤ n)))
  have hcop : v.Coprime (n.choose j) := by
    by_contra hnc
    obtain ⟨p, hp, hpv, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hp2 : p ≠ 2 := by
      intro heq2; subst heq2
      exact (Nat.prime_two.coprime_iff_not_dvd.mp hv.coprime_two_left) hpv
    exact hno ⟨p, hp, by have := hp.two_le; omega,
      Nat.dvd_gcd (hpv.trans (heq ▸ dvd_mul_left v _)) hpj⟩
  have hdvd := divisor_transfer_both (n := n) (i := 3) (j := j) (d := v)
    (by omega) (by omega) (by omega) (heq ▸ dvd_mul_left v _) hcop
  have hvj : v ∣ j.choose 3 := hdvd.trans (Nat.gcd_dvd_left _ _)
  have hvk : v ∣ (n - j).choose 3 := hdvd.trans (Nat.gcd_dvd_right _ _)
  have hn1_odd : Odd (n - 1) := Nat.odd_iff.mpr (by omega)
  have hrel := odd_factor_mod_relations (by omega) (by omega) heq hvj hvk hn1_odd
    ⟨n * (n - 2), by ring⟩
  obtain ⟨k, hk⟩ := hrel.2.1 ⟨1, by omega⟩
  have hN1 : (n - 1 : ℕ) * k.natAbs = 3 := by
    have h1 : (((n - 1 : ℕ) : ℤ) * k).natAbs =
        (3 * (((n : ℤ) - 2 * (j : ℤ)) ^ 2 - 1)).natAbs := by rw [hk]
    rw [Int.natAbs_mul, Int.natAbs_natCast, show (n : ℤ) - 2 * (j : ℤ) = 0 by omega] at h1
    simpa using h1
  rcases Nat.eq_zero_or_pos k.natAbs with h0 | hpos
  · rw [h0, mul_zero] at hN1; omega
  · have : 7 * 1 ≤ (n - 1) * k.natAbs := Nat.mul_le_mul (by omega) hpos
    omega

end Erdos699Partial

/- ===== from Erdos699I3Sixteen ===== -/

/-!
Local follow-up to `Erdos699Partial` for the remaining case i = 3, 16 ∣ C(n,3).
This file does NOT prove the bounty target and does not close that case.  It proves
(1) the residue classes of n forced by `16 ∣ C(n,3)`, and (2) an exact structure
statement that any counterexample in that case must satisfy.
-/

namespace Erdos699Partial

/-- `16 ∣ C(n,3)` forces `n % 32 ∈ {0,1,2,16,18}` (for `n ≥ 3`). -/
theorem sixteen_dvd_choose_three_residue {n : ℕ} (hn : 3 ≤ n) (h : 16 ∣ n.choose 3) :
    n % 32 = 0 ∨ n % 32 = 1 ∨ n % 32 = 2 ∨ n % 32 = 16 ∨ n % 32 = 18 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h6 := six_mul_choose_three (k + 2)
  rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] at h6
  have h32 : (k + 2) * (k + 1) * k % 32 = 0 := by omega
  have key : (k + 2) * (k + 1) * k % 32 =
      ((k % 32 + 2) * (k % 32 + 1) * (k % 32)) % 32 := by
    simp [Nat.mul_mod, Nat.add_mod]
  rw [key] at h32
  have hr : k % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have hn32 : (k + 2) % 32 = (k % 32 + 2) % 32 := by omega
  generalize k % 32 = r at *
  interval_cases r <;> omega

end Erdos699Partial

/- ===== from Erdos699I3Reduction ===== -/

/-!
Unconditional structural reductions and low-valuation (`v₂(C(n,3)) ≤ 10`) closure
for the `i = 3` case of Erdős problem 699.

Main results proved in this file without `sorry`, `admit`, new axioms, or `native_decide`:

1. `i3_sum_diff_identities`:
   Exact polynomial identities combining both forced conditions `2^t C(j,3) = c C(n,3)`
   and `2^t C(n-j,3) = c' C(n,3)`:
   - `(T - c - cp) * N * (N - 1) = 3 * T * J * (N - J)`
   - `N * ((2 * T + c + cp) * (N - 2 * J) - 3 * (cp - c) * (N - 2)) = 6 * T * (N - 2 * J)`.

2. `erdos_699_i3_of_not_four_dvd`:
   Unconditional proof of Erdős 699 for `i = 3` whenever `¬ (4 ∣ n)` (all `n` odd and
   all `n ≡ 2 (mod 4)`), for all `n` and `j` with `1 ≤ 3 < j ≤ n / 2`.
   In particular, residue classes `1, 2, 18 (mod 32)` from `sixteen_dvd_choose_three_residue`
   are completely eliminated for all `n`.

3. `i3_four_dvd_reduction`:
   Exact 0-dimensional Diophantine reduction for `4 ∣ n` and any fixed `t = v₂(C(n,3)) ≥ 4`:
   writing `K = 2^(t-1)`, we have `n = 2 * K * u` with `u` odd, `3 * j = a * u` with
   `1 ≤ a < 3 * K`, and positive integers `M0, m ≥ 1` such that
   `(2 * K * u - 1) * M0 = a * (6 * K - a)` and `(K * u - 1) * m = (3 * K - a) * M0`,
   with `4 * u * (K * u - 1) < 27 * K ^ 2`.

4. `no_counterexample_i3_not_dvd_2048`:
   Complete unconditional proof of Erdős 699 for `i = 3` whenever `¬ (2048 ∣ n.choose 3)`
   (i.e. `v₂(C(n,3)) ≤ 10`), closing all `t ∈ {4, 5}` ("genus-1") families and all
   `6 ≤ t ≤ 10` families up to the threshold `t = 11` of the PR #464 central band.

5. `i3_counterexample_requires_2048_and_outside_band`:
   Any counterexample `(n, j)` for `i = 3` with `n ≥ 65536` and `4 ≤ j ≤ n / 2` must satisfy
   `4 ∣ n`, `2048 ∣ n.choose 3`, and `n ^ 5 < 2 ^ 36 * (n - 2 * j) ^ 6`.
-/

namespace Erdos699Partial

/-- Cubic polynomial evaluation on `ℤ` agrees with six times the binomial coefficient. -/
lemma int_cubic_eq_six_mul_choose_three (n : ℕ) (hn : 3 ≤ n := by omega) :
    (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) = 6 * (n.choose 3 : ℤ) := by
  obtain ⟨n0, rfl⟩ : ∃ n0, n = n0 + 2 := ⟨n - 2, by omega⟩
  have h6 := six_mul_choose_three (n0 + 2)
  rw [show n0 + 2 - 1 = n0 + 1 by omega, show n0 + 2 - 2 = n0 by omega] at h6
  have hcast := congrArg (Nat.cast : ℕ → ℤ) h6
  push_cast at hcast ⊢
  linear_combination -hcast

/-- Iterated Euclid's lemma in `ℤ` for powers of `2` against an odd integer `M`. -/
lemma int_odd_dvd_of_dvd_two_pow_mul {M X : ℤ} (k : ℕ) {m : ℕ} (hm : Odd m) (hmM : (m : ℤ) = M)
    (h : M ∣ (2 : ℤ) ^ k * X) : M ∣ X := by
  subst hmM
  induction' k with k ih generalizing X
  · simpa using h
  · apply ih
    apply int_odd_dvd_of_dvd_two_mul hm
    have hpow : (2 : ℤ) ^ (k + 1) * X = 2 * ((2 : ℤ) ^ k * X) := by ring
    rwa [← hpow]

/-- Exact sum (Vandermonde) and difference identities for `i = 3` counterexample candidates. -/
lemma i3_sum_diff_identities {N J T c cp : ℤ} (hN : 3 ≤ N)
    (hc : T * J * (J - 1) * (J - 2) = c * N * (N - 1) * (N - 2))
    (hcp : T * (N - J) * (N - J - 1) * (N - J - 2) = cp * N * (N - 1) * (N - 2)) :
    (T - c - cp) * N * (N - 1) = 3 * T * J * (N - J) ∧
    N * ((2 * T + c + cp) * (N - 2 * J) - 3 * (cp - c) * (N - 2)) = 6 * T * (N - 2 * J) := by
  have h1 : (N - 2) * ((T - c - cp) * N * (N - 1) - 3 * T * J * (N - J)) = 0 := by
    linear_combination hc + hcp
  have h2 : (N - 1) * (N - 2) *
      (N * ((2 * T + c + cp) * (N - 2 * J) - 3 * (cp - c) * (N - 2)) - 6 * T * (N - 2 * J)) = 0 := by
    linear_combination -(N - 2 * J) * (hc + hcp) + 3 * (N - 2) * (hcp - hc)
  have hne1 : N - 2 ≠ 0 := by omega
  have hne2 : (N - 1) * (N - 2) ≠ 0 := by nlinarith
  refine ⟨?_, ?_⟩
  · rcases mul_eq_zero.mp h1 with h | h
    · exact False.elim (hne1 h)
    · linarith
  · rcases mul_eq_zero.mp h2 with h | h
    · exact False.elim (hne2 h)
    · linarith

/-- Elimination of any `i = 3` counterexample satisfying `N ∣ 3 * (N - 2 * J)` and `2 * J < N`. -/
lemma elim_dvd_three_mul_sub {n j t : ℕ} {c cp : ℤ} (hj : 4 ≤ j) (hjn : 2 * j < n)
    (hc : (2 : ℤ) ^ t * (j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) - 2) =
      c * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2))
    (hEq1 : ((2 : ℤ) ^ t - c - cp) * (n : ℤ) * ((n : ℤ) - 1) =
      3 * (2 : ℤ) ^ t * (j : ℤ) * ((n : ℤ) - (j : ℤ)))
    (hdvd : (n : ℤ) ∣ 3 * ((n : ℤ) - 2 * (j : ℤ))) : False := by
  let N : ℤ := (n : ℤ)
  let J : ℤ := (j : ℤ)
  let T : ℤ := (2 : ℤ) ^ t
  obtain ⟨q, hq⟩ := hdvd
  have hq_ge : 1 ≤ q := by
    by_contra hle
    have : q ≤ 0 := by omega
    nlinarith
  have hq_le : q ≤ 2 := by
    by_contra hgt
    have : 3 ≤ q := by omega
    nlinarith
  have hJ_ne : J ≠ 0 := by omega
  rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl
  · have hN3J : N = 3 * J := by linarith
    rcases (show j % 2 = 1 ∨ j % 2 = 0 by omega) with hjodd | hjeven
    · have hm_odd : Odd (3 * j - 2) := Nat.odd_iff.mpr (by omega)
      have hm_cast : ((3 * j - 2 : ℕ) : ℤ) = 3 * J - 2 := by omega
      have hid : J * ((3 * J - 2) * (27 * c * (3 * J - 1) - T * (3 * J - 7)) -
          (2 : ℤ) ^ (t + 2) * 1) = 0 := by
        have hc' : T * J * (J - 1) * (J - 2) = c * (3 * J) * (3 * J - 1) * (3 * J - 2) := by
          simpa [N, J, T, hN3J] using hc
        have hpow : (2 : ℤ) ^ (t + 2) * 1 = 4 * T := by dsimp [T]; ring
        rw [hpow]
        linear_combination -9 * hc'
      have hdvd_pow : 3 * J - 2 ∣ (2 : ℤ) ^ (t + 2) * 1 := by
        rcases mul_eq_zero.mp hid with h | h
        · exact False.elim (hJ_ne h)
        · refine ⟨27 * c * (3 * J - 1) - T * (3 * J - 7), ?_⟩
          linarith
      have hdvd1 := int_odd_dvd_of_dvd_two_pow_mul (t + 2) hm_odd hm_cast hdvd_pow
      have hle1 := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hdvd1
      omega
    · have hm_odd : Odd (3 * j - 1) := Nat.odd_iff.mpr (by omega)
      have hm_cast : ((3 * j - 1 : ℕ) : ℤ) = 3 * J - 1 := by omega
      have hid : J * ((3 * J - 1) * (T - 3 * c - 3 * cp) - (2 : ℤ) ^ (t + 1) * 1) = 0 := by
        have hEq1' : (T - c - cp) * (3 * J) * (3 * J - 1) = 3 * T * J * (3 * J - J) := by
          simpa [N, J, T, hN3J] using hEq1
        have hpow : (2 : ℤ) ^ (t + 1) * 1 = 2 * T := by dsimp [T]; ring
        rw [hpow]
        linear_combination hEq1'
      have hdvd_pow : 3 * J - 1 ∣ (2 : ℤ) ^ (t + 1) * 1 := by
        rcases mul_eq_zero.mp hid with h | h
        · exact False.elim (hJ_ne h)
        · refine ⟨T - 3 * c - 3 * cp, ?_⟩
          linarith
      have hdvd1 := int_odd_dvd_of_dvd_two_pow_mul (t + 1) hm_odd hm_cast hdvd_pow
      have hle1 := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hdvd1
      omega
  · have hN6J : N = 6 * J := by linarith
    have hm_odd : Odd (6 * j - 1) := Nat.odd_iff.mpr (by omega)
    have hm_cast : ((6 * j - 1 : ℕ) : ℤ) = 6 * J - 1 := by omega
    have hid : J * ((6 * J - 1) * (7 * T - 12 * c - 12 * cp) - (2 : ℤ) ^ t * 5) = 0 := by
      have hEq1' : (T - c - cp) * (6 * J) * (6 * J - 1) = 3 * T * J * (6 * J - J) := by
        simpa [N, J, T, hN6J] using hEq1
      change J * ((6 * J - 1) * (7 * T - 12 * c - 12 * cp) - T * 5) = 0
      linear_combination 2 * hEq1'
    have hdvd_pow : 6 * J - 1 ∣ (2 : ℤ) ^ t * 5 := by
      rcases mul_eq_zero.mp hid with h | h
      · exact False.elim (hJ_ne h)
      · refine ⟨7 * T - 12 * c - 12 * cp, ?_⟩
        linarith
    have hdvd5 := int_odd_dvd_of_dvd_two_pow_mul t hm_odd hm_cast hdvd_pow
    have hle5 := Int.le_of_dvd (by decide : (0 : ℤ) < 5) hdvd5
    omega

/-- Unconditional elimination of all `i = 3` cases with `¬ (4 ∣ n)`:
for all `n, j` with `4 ≤ j ≤ n / 2` and `¬ (4 ∣ n)`, an odd prime divides `gcd(C(n,3), C(n,j))`. -/
theorem erdos_699_i3_of_not_four_dvd {n j : ℕ} (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hnot4 : ¬ (4 ∣ n)) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  rcases eq_or_lt_of_le (by omega : 2 * j ≤ n) with heq | hlt
  · exact i3_even_center hj heq.symm
  · by_contra hno
    obtain ⟨t, v, hv, heq⟩ := Nat.exists_eq_two_pow_mul_odd
      (Nat.ne_of_gt (Nat.choose_pos (by omega : 3 ≤ n)))
    have hcop : v.Coprime (n.choose j) := by
      by_contra hnc
      obtain ⟨p, hp, hpv, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      have hp2 : p ≠ 2 := by
        intro heq2
        subst heq2
        exact (Nat.prime_two.coprime_iff_not_dvd.mp hv.coprime_two_left) hpv
      exact hno ⟨p, hp, by have := hp.two_le; omega,
        Nat.dvd_gcd (hpv.trans (heq ▸ dvd_mul_left v _)) hpj⟩
    have hdvd := divisor_transfer_both (n := n) (i := 3) (j := j) (d := v)
      (by omega) (by omega) (by omega) (heq ▸ dvd_mul_left v _) hcop
    obtain ⟨c, hc_nat⟩ := hdvd.trans (Nat.gcd_dvd_left _ _)
    obtain ⟨cp, hcp_nat⟩ := hdvd.trans (Nat.gcd_dvd_right _ _)
    let N : ℤ := (n : ℤ)
    let J : ℤ := (j : ℤ)
    let T : ℤ := (2 : ℤ) ^ t
    have h3 : N * (N - 1) * (N - 2) = 6 * (n.choose 3 : ℤ) :=
      int_cubic_eq_six_mul_choose_three n
    have h4 : J * (J - 1) * (J - 2) = 6 * (j.choose 3 : ℤ) :=
      int_cubic_eq_six_mul_choose_three j
    have h4k : (N - J) * (N - J - 1) * (N - J - 2) = 6 * ((n - j).choose 3 : ℤ) := by
      have hcast := int_cubic_eq_six_mul_choose_three (n - j)
      have : ((n - j : ℕ) : ℤ) = N - J := by omega
      rwa [this] at hcast
    have h1 : (n.choose 3 : ℤ) = T * (v : ℤ) := by
      have h := congrArg (Nat.cast : ℕ → ℤ) heq; push_cast at h ⊢; exact h
    have h2 : (j.choose 3 : ℤ) = (v : ℤ) * (c : ℤ) := by
      have h := congrArg (Nat.cast : ℕ → ℤ) hc_nat; push_cast at h ⊢; exact h
    have h2k : ((n - j).choose 3 : ℤ) = (v : ℤ) * (cp : ℤ) := by
      have h := congrArg (Nat.cast : ℕ → ℤ) hcp_nat; push_cast at h ⊢; exact h
    have hc : T * J * (J - 1) * (J - 2) = (c : ℤ) * N * (N - 1) * (N - 2) := by
      linear_combination T * h4 - (c : ℤ) * h3 + 6 * T * h2 - 6 * (c : ℤ) * h1
    have hcp : T * (N - J) * (N - J - 1) * (N - J - 2) = (cp : ℤ) * N * (N - 1) * (N - 2) := by
      linear_combination T * h4k - (cp : ℤ) * h3 + 6 * T * h2k - 6 * (cp : ℤ) * h1
    obtain ⟨hEq1, hEq2⟩ := i3_sum_diff_identities (by omega : 3 ≤ N) hc hcp
    rcases (show n % 2 = 1 ∨ n % 4 = 2 by omega) with hodd | hmod2
    · have hn_odd : Odd n := Nat.odd_iff.mpr hodd
      have hdvd_pow : N ∣ (2 : ℤ) ^ (t + 1) * (3 * (N - 2 * J)) := by
        refine ⟨(2 * T + (c : ℤ) + (cp : ℤ)) * (N - 2 * J) - 3 * ((cp : ℤ) - (c : ℤ)) * (N - 2), ?_⟩
        have hpow : (2 : ℤ) ^ (t + 1) * (3 * (N - 2 * J)) = 6 * T * (N - 2 * J) := by
          dsimp [T]; ring
        rw [hpow, ← hEq2]
      have hdvd3 := int_odd_dvd_of_dvd_two_pow_mul (t + 1) hn_odd rfl hdvd_pow
      exact elim_dvd_three_mul_sub hj hlt hc hEq1 hdvd3
    · have hnh_odd : Odd (n / 2) := Nat.odd_iff.mpr (by omega)
      let M : ℤ := ((n / 2 : ℕ) : ℤ)
      have hNM : N = 2 * M := by omega
      have hdvd_pow : M ∣ (2 : ℤ) ^ (t + 1) * (3 * (M - J)) := by
        refine ⟨(2 * T + (c : ℤ) + (cp : ℤ)) * (N - 2 * J) - 3 * ((cp : ℤ) - (c : ℤ)) * (N - 2), ?_⟩
        have hpow : (2 : ℤ) ^ (t + 1) = 2 * T := by
          dsimp [T]; rw [pow_succ', mul_comm]
        have h2 : 2 * (M * ((2 * T + (c : ℤ) + (cp : ℤ)) * (N - 2 * J) - 3 * ((cp : ℤ) - (c : ℤ)) * (N - 2))) =
            2 * ((2 : ℤ) ^ (t + 1) * (3 * (M - J))) := by
          calc 2 * (M * ((2 * T + (c : ℤ) + (cp : ℤ)) * (N - 2 * J) - 3 * ((cp : ℤ) - (c : ℤ)) * (N - 2)))
              = (2 * M) * ((2 * T + (c : ℤ) + (cp : ℤ)) * (N - 2 * J) - 3 * ((cp : ℤ) - (c : ℤ)) * (N - 2)) := by ring
            _ = N * ((2 * T + (c : ℤ) + (cp : ℤ)) * (N - 2 * J) - 3 * ((cp : ℤ) - (c : ℤ)) * (N - 2)) := by rw [← hNM]
            _ = 6 * T * (N - 2 * J) := hEq2
            _ = 6 * T * (2 * M - 2 * J) := by rw [hNM]
            _ = 2 * ((2 * T) * (3 * (M - J))) := by ring
            _ = 2 * ((2 : ℤ) ^ (t + 1) * (3 * (M - J))) := by rw [← hpow]
        exact mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h2.symm
      have hdvdM := int_odd_dvd_of_dvd_two_pow_mul (t + 1) hnh_odd rfl hdvd_pow
      have hdvd3 : N ∣ 3 * (N - 2 * J) := by
        obtain ⟨q, hq⟩ := hdvdM
        refine ⟨q, ?_⟩
        linear_combination 2 * hq + (3 - q) * hNM
      exact elim_dvd_three_mul_sub hj hlt hc hEq1 hdvd3

end Erdos699Partial

/- ===== from Erdos699I3PrimePower ===== -/

/-!
The `i = 3` case of Erdős 699 when `n / 2 - 1` is an odd prime power.
This is a conditional family of the original conjecture, not its full solution.
-/

/- ===== from Erdos699I3Split ===== -/

/-! Constraints on how the odd prime powers in `n / 2 - 1` can split between
the factors `j`, `j-1`, and `j-2` in an `i = 3` counterexample. -/

namespace Erdos699Partial

/-- Both complementary cubic divisibilities forced by a counterexample. -/
lemma i3_counterexample_transfers {n j : ℕ} (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    ∃ t v : ℕ, Odd v ∧ n.choose 3 = 2 ^ t * v ∧
      v ∣ j.choose 3 ∧ v ∣ (n - j).choose 3 := by
  obtain ⟨t, v, hv, heq⟩ := Nat.exists_eq_two_pow_mul_odd
    (Nat.ne_of_gt (Nat.choose_pos (by omega : 3 ≤ n)))
  have hcop : v.Coprime (n.choose j) := by
    by_contra hnc
    obtain ⟨p, hp, hpv, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hp2 : p ≠ 2 := by
      intro hp2
      subst p
      exact (Nat.prime_two.coprime_iff_not_dvd.mp hv.coprime_two_left) hpv
    exact hno ⟨p, hp, by have := hp.two_le; omega,
      Nat.dvd_gcd (hpv.trans (heq ▸ dvd_mul_left v _)) hpj⟩
  have hdvd := divisor_transfer_both (n := n) (i := 3) (j := j) (d := v)
    (by omega) (by omega) (by omega) (heq ▸ dvd_mul_left v _) hcop
  exact ⟨t, v, hv, heq, hdvd.trans (Nat.gcd_dvd_left _ _),
    hdvd.trans (Nat.gcd_dvd_right _ _)⟩

/-- Counterexamples give a cubic congruence modulo `q` and a quadratic
congruence modulo the coprime neighbor `2q+1`. -/
theorem i3_counterexample_half_moduli {n j q : ℕ}
    (hn : n = 2 * (q + 1)) (hq : Odd q) (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    q ∣ j * (j - 1) * (j - 2) ∧ 2 * q + 1 ∣ 3 * j * (j - 1) := by
  obtain ⟨t, v, hv, heq, hvj, hvk⟩ := i3_counterexample_transfers hj hjn hno
  have hq3v : q ∣ 3 * v := odd_dvd_three_mul_of_choose_three heq hq
    (dvd_mul_of_dvd_right (show q ∣ n - 2 from ⟨2, by omega⟩) _)
  have hj1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
  have hj2 : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
  have hcub : (q : ℤ) ∣ (j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) - 2) :=
    (Int.ofNat_dvd.mpr hq3v).trans (int_three_mul_dvd_cubic (by omega) hvj)
  have hqdiv : q ∣ j * (j - 1) * (j - 2) := by
    apply Int.ofNat_dvd.mp
    push_cast
    rwa [hj1, hj2]
  have hmodd : Odd (2 * q + 1) := Nat.odd_iff.mpr (by omega)
  have hm : 2 * q + 1 ∣ n * (n - 1) * (n - 2) := by
    have hn1 : n - 1 = 2 * q + 1 := by omega
    rw [← hn1]
    exact dvd_mul_of_dvd_left (dvd_mul_left (n - 1) n) _
  have hmself : ((2 * q + 1 : ℕ) : ℤ) ∣ (n : ℤ) - 1 := ⟨1, by omega⟩
  have hrel := (odd_factor_mod_relations (by omega) (by omega)
    heq hvj hvk hmodd hm).2.1 hmself
  have hid : 4 * (3 * (j : ℤ) * ((j : ℤ) - 1)) =
      3 * (((n : ℤ) - 2 * (j : ℤ)) ^ 2 - 1) -
      ((n : ℤ) - 1) * (3 * ((n : ℤ) + 1 - 4 * (j : ℤ))) := by ring
  have h4 : ((2 * q + 1 : ℕ) : ℤ) ∣ 4 * (3 * (j : ℤ) * ((j : ℤ) - 1)) := by
    rw [hid]
    exact dvd_sub hrel (dvd_mul_of_dvd_left hmself _)
  rw [show 4 * (3 * (j : ℤ) * ((j : ℤ) - 1)) =
    2 * (2 * (3 * (j : ℤ) * ((j : ℤ) - 1))) by ring] at h4
  have hpair := int_odd_dvd_of_dvd_two_mul hmodd
    (int_odd_dvd_of_dvd_two_mul hmodd h4)
  refine ⟨hqdiv, Int.ofNat_dvd.mp ?_⟩
  push_cast
  rwa [hj1]

/-- The first two factors alone cannot absorb the odd modulus `q`. -/
lemma odd_pair_divisibility_impossible {q j : ℕ} (hq : Odd q)
    (hj : 4 ≤ j) (hjq : j ≤ q) (hqdvd : q ∣ j * (j - 1))
    (hmdvd : 2 * q + 1 ∣ 3 * j * (j - 1)) : False := by
  have hcop : q.Coprime (2 * q + 1) := by
    simpa only [add_comm] using
      (Nat.coprime_add_mul_right_right q 1 2).mpr (Nat.coprime_one_right q)
  have hq3 : q ∣ 3 * j * (j - 1) := by
    simpa only [mul_assoc] using dvd_mul_of_dvd_right hqdvd 3
  have hprod := hcop.mul_dvd_of_dvd_of_dvd hq3 hmdvd
  have hodd : Odd (q * (2 * q + 1)) := hq.mul (Nat.odd_iff.mpr (by omega))
  have htwo : 2 ∣ 3 * j * (j - 1) := by
    simpa only [mul_assoc] using dvd_mul_of_dvd_right (Nat.even_mul_pred_self j).two_dvd 3
  have htwoprod := hodd.coprime_two_left.mul_dvd_of_dvd_of_dvd htwo hprod
  have hpos : 0 < 3 * j * (j - 1) := by
    have : 0 < j - 1 := by omega
    positivity
  have hle := Nat.le_of_dvd hpos htwoprod
  have hquad : j * (j - 1) ≤ q * (q - 1) :=
    Nat.mul_le_mul hjq (Nat.sub_le_sub_right hjq 1)
  have hqsub : q - 1 + 1 = q := by omega
  nlinarith

/-- Every counterexample forces a prime power of `n/2-1` outside `j(j-1)`. -/
theorem i3_counterexample_half_sub_one_not_dvd_pair {n j : ℕ}
    (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    ¬ (n / 2 - 1) ∣ j * (j - 1) := by
  have hn4 : 4 ∣ n := by
    by_contra hn4
    exact hno (erdos_699_i3_of_not_four_dvd hj hjn hn4)
  have hq : Odd (n / 2 - 1) := Nat.odd_iff.mpr (by omega)
  have hn : n = 2 * (n / 2 - 1 + 1) := by omega
  have hjq : j ≤ n / 2 - 1 := by
    by_contra hgt
    exact hno (i3_even_center hj)
  have hmod := i3_counterexample_half_moduli hn hq hj hjn hno
  intro hdvd
  exact odd_pair_divisibility_impossible hq hj hjq hdvd hmod.2

end Erdos699Partial

/- ===== from Erdos699I3ModEight ===== -/

/-! A modulo-eight exclusion for the zeroth/second factor assignment in
the `i = 3` case. The full Erdős 699 conjecture remains open. -/

namespace Erdos699Partial

/-- The zeroth/second assignment forces an exact quadratic equation. -/
lemma pair_zero_two_quadratic {Q J C : ℤ} (hQ : 5 ≤ Q) (hJ : 4 ≤ J)
    (hJQ : J ≤ Q) (hC : J * (J - 2) = Q * C)
    (hM : 2 * Q + 1 ∣ 3 * J * (J - 1)) :
    3 * (Q + 1 - J) ^ 2 = Q ^ 2 + 5 * Q + 3 := by
  have hCle : C ≤ J := by
    by_contra hgt
    have hmul := mul_lt_mul_of_pos_left (show J < C by omega) (by omega : 0 < Q)
    have hprod := mul_le_mul_of_nonneg_left (show J - 2 ≤ Q by omega) (by omega : 0 ≤ J)
    nlinarith
  have hFpos : 0 < 2 * J - C := by omega
  have hFle : 2 * J - C ≤ Q + 2 := by
    by_contra hgt
    have hmul := mul_lt_mul_of_pos_left (show Q + 2 < 2 * J - C by omega) (by omega : 0 < Q)
    nlinarith [sq_nonneg (Q - J)]
  obtain ⟨b, hb⟩ := hM
  have hdiv : 2 * Q + 1 ∣ 3 * (2 * J - C) := by
    refine ⟨2 * b - 3 * C, ?_⟩
    linear_combination 2 * hb - 6 * hC
  obtain ⟨k, hk⟩ := hdiv
  have hkpos : 0 < k := by
    have hprod : 0 < (2 * Q + 1) * k := by rw [← hk]; omega
    exact pos_of_mul_pos_right hprod (by omega)
  have hklt : k < 2 := by
    by_contra hgt
    have hmul := mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) (by omega : 0 ≤ 2 * Q + 1)
    nlinarith
  have hk1 : k = 1 := by omega
  rw [hk1, mul_one] at hk
  linear_combination -Q * hk + 3 * hC

/-- Three times a square cannot equal the indicated polynomial at `Q ≡ 7 mod 8`. -/
lemma no_three_square_mod_eight {Q D : ℤ} (hQ : Q % 8 = 7)
    (heq : 3 * D ^ 2 = Q ^ 2 + 5 * Q + 3) : False := by
  have hmod := congrArg (fun x : ℤ => x % 8) heq
  norm_num [sq, Int.add_emod, Int.mul_emod, hQ] at hmod
  have h0 : 0 ≤ D % 8 := Int.emod_nonneg _ (by decide)
  have hlt : D % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  generalize D % 8 = d at *
  interval_cases d <;> norm_num at hmod

/-- No exception for the prime three remains when `q ≡ 7 mod 8`. -/
theorem pair_zero_two_impossible_mod_eight {q j : ℕ} (hq : q % 8 = 7)
    (hj : 4 ≤ j) (hjq : j ≤ q) (hqdvd : q ∣ j * (j - 2))
    (hmdvd : 2 * q + 1 ∣ 3 * j * (j - 1)) : False := by
  obtain ⟨c, hc⟩ := hqdvd
  have hj1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
  have hj2 : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
  have hC : (j : ℤ) * ((j : ℤ) - 2) = (q : ℤ) * (c : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hc
    push_cast at h
    rwa [hj2] at h
  have hM : 2 * (q : ℤ) + 1 ∣ 3 * (j : ℤ) * ((j : ℤ) - 1) := by
    have h := Int.ofNat_dvd.mpr hmdvd
    push_cast at h
    rwa [hj1] at h
  have heq := pair_zero_two_quadratic (by omega : 5 ≤ (q : ℤ))
    (by omega : 4 ≤ (j : ℤ)) (by omega : (j : ℤ) ≤ (q : ℤ)) hC hM
  exact no_three_square_mod_eight (by exact_mod_cast hq) heq

/-- All remaining counterexamples have `n/2-1 ≡ 7 mod 8`. -/
theorem i3_counterexample_half_mod_eight {n j : ℕ} (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    (n / 2 - 1) % 8 = 7 := by
  have h4 : 4 ∣ n := by
    by_contra h4
    exact hno (erdos_699_i3_of_not_four_dvd hj hjn h4)
  have h16 : 16 ∣ n.choose 3 := by
    by_contra h16
    exact hno (i3_of_not_sixteen_dvd (by omega) hjn h16)
  have hres := sixteen_dvd_choose_three_residue (by omega) h16
  omega

/-- Every counterexample excludes absorption by `j(j-2)`, including `3 ∣ n-1`. -/
theorem i3_counterexample_half_sub_one_not_dvd_zero_two {n j : ℕ}
    (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    ¬ (n / 2 - 1) ∣ j * (j - 2) := by
  have hq8 := i3_counterexample_half_mod_eight hj hjn hno
  have hqodd : Odd (n / 2 - 1) := Nat.odd_iff.mpr (by omega)
  have h4 : 4 ∣ n := by
    by_contra h4
    exact hno (erdos_699_i3_of_not_four_dvd hj hjn h4)
  have hn : n = 2 * (n / 2 - 1 + 1) := by omega
  have hjq : j ≤ n / 2 - 1 := by
    by_contra hgt
    exact hno (i3_even_center hj)
  have hmod := i3_counterexample_half_moduli hn hqodd hj hjn hno
  intro hdiv
  exact pair_zero_two_impossible_mod_eight hq8 hj hjq hdiv hmod.2

end Erdos699Partial

/- ===== from Erdos699I3LastPair ===== -/

/-! Retain the odd-divisor condition in the last-two-factor assignment.
These are partial results for `i = 3`, not a solution of the full conjecture. -/

namespace Erdos699Partial

/-- The last-two-factor assignment has only two possible small multipliers. -/
lemma pair_one_two_multipliers {Q J C : ℤ} (hQ : 5 ≤ Q) (hodd : Odd Q)
    (hJ : 4 ≤ J) (hJQ : J ≤ Q) (hC : (J - 1) * (J - 2) = Q * C)
    (hM : 2 * Q + 1 ∣ 3 * J * (J - 1)) :
    3 * (4 * J - 4 - C) = 2 * (2 * Q + 1) ∨
      3 * (4 * J - 4 - C) = 4 * (2 * Q + 1) := by
  have hCpos : 0 < C := by
    have hp : 0 < Q * C := by
      rw [← hC]
      exact mul_pos (by omega) (by omega)
    exact pos_of_mul_pos_right hp (by omega)
  have hCle : C ≤ J - 2 := by
    by_contra hgt
    have hm := mul_lt_mul_of_pos_left (show J - 2 < C by omega) (by omega : 0 < Q)
    have hprod := mul_le_mul_of_nonneg_right (show J - 1 ≤ Q by omega) (by omega : 0 ≤ J - 2)
    nlinarith
  have hQnot2 : ¬ (2 : ℤ) ∣ Q := by
    rintro ⟨a, ha⟩
    obtain ⟨b, hb⟩ := hodd
    omega
  have hp2 : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have hC2 : (2 : ℤ) ∣ C := by
    apply (hp2.dvd_or_dvd ?_).resolve_left hQnot2
    rw [← hC]
    simpa only [show J - 1 - 1 = J - 2 by ring] using (Int.even_mul_pred_self (J - 1)).two_dvd
  obtain ⟨d, hd⟩ := hC2
  obtain ⟨b, hb⟩ := hM
  have hdiv : 2 * Q + 1 ∣ 3 * (4 * J - 4 - C) := by
    refine ⟨2 * b - 3 * C, ?_⟩
    linear_combination 2 * hb - 6 * hC
  obtain ⟨k, hk⟩ := hdiv
  have hFpos : 0 < 4 * J - 4 - C := by omega
  have hkpos : 0 < k := by
    have hp : 0 < (2 * Q + 1) * k := by rw [← hk]; omega
    exact pos_of_mul_pos_right hp (by omega)
  have hklt : k < 6 := by
    by_contra hgt
    have hm := mul_le_mul_of_nonneg_left (show 6 ≤ k by omega) (by omega : 0 ≤ 2 * Q + 1)
    nlinarith
  have hk2 : (2 : ℤ) ∣ k := by
    have hprod : (2 : ℤ) ∣ (2 * Q + 1) * k := by
      rw [← hk]
      refine ⟨3 * (2 * J - 2 - d), ?_⟩
      rw [hd]
      ring
    apply (hp2.dvd_or_dvd hprod).resolve_left
    rintro ⟨a, ha⟩
    omega
  obtain ⟨a, ha⟩ := hk2
  rcases (show k = 2 ∨ k = 4 by omega) with hk2 | hk4
  · left
    simpa only [hk2, mul_comm] using hk
  · right
    simpa only [hk4, mul_comm] using hk

/-- If no pair can absorb an odd divisor of a cubic, its support has size at least three. -/
lemma odd_cubic_pair_exclusions_three_primes {q j : ℕ} (hq : Odd q) (hj : 4 ≤ j)
    (hdiv : q ∣ j * (j - 1) * (j - 2))
    (h01 : ¬ q ∣ j * (j - 1)) (h02 : ¬ q ∣ j * (j - 2))
    (h12 : ¬ q ∣ (j - 1) * (j - 2)) : 3 ≤ q.primeFactors.card := by
  have hcp0 : ¬ q.Coprime j := by
    intro hcop
    exact h12 (hcop.dvd_of_dvd_mul_left (by simpa only [mul_assoc] using hdiv))
  have hcp1 : ¬ q.Coprime (j - 1) := by
    intro hcop
    exact h02 (hcop.dvd_of_dvd_mul_left (by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hdiv))
  have hcp2 : ¬ q.Coprime (j - 2) := fun hcop => h01 (hcop.dvd_of_dvd_mul_right hdiv)
  obtain ⟨a, ha, haq, haj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcp0
  obtain ⟨b, hb, hbq, hbj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcp1
  obtain ⟨c, hc, hcq, hcj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcp2
  have ha3 : 3 ≤ a := by
    have h2 : a ≠ 2 := by rintro rfl; exact hq.not_two_dvd_nat haq
    have := ha.two_le
    omega
  have hab : a ≠ b := by
    intro h
    have hd : a ∣ 1 := by
      have hd := Nat.dvd_sub haj (h ▸ hbj)
      rwa [show j - (j - 1) = 1 by omega] at hd
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega
  have hac : a ≠ c := by
    intro h
    have hd : a ∣ 2 := by
      have hd := Nat.dvd_sub haj (h ▸ hcj)
      rwa [show j - (j - 2) = 2 by omega] at hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hbc : b ≠ c := by
    intro h
    have hd : b ∣ 1 := by
      have hd := Nat.dvd_sub hbj (h ▸ hcj)
      rwa [show j - 1 - (j - 2) = 1 by omega] at hd
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    have := hb.two_le
    omega
  have hq0 : q ≠ 0 := by have := hq.pos; omega
  have hmem_a := Nat.mem_primeFactors.mpr ⟨ha, haq, hq0⟩
  have hmem_b := Nat.mem_primeFactors.mpr ⟨hb, hbq, hq0⟩
  have hmem_c := Nat.mem_primeFactors.mpr ⟨hc, hcq, hq0⟩
  have hsubset : ({a, b, c} : Finset ℕ) ⊆ q.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hmem_a
    · exact hmem_b
    · exact hmem_c
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := by simp [hab, hac, hbc]
  have := Finset.card_le_card hsubset
  omega

/-- With at most two prime factors, only the last-two-factor assignment remains. -/
theorem i3_two_primes_force_last_pair {n j : ℕ} (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hcard : (n / 2 - 1).primeFactors.card ≤ 2)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    (n / 2 - 1) ∣ (j - 1) * (j - 2) := by
  by_contra h12
  have hq8 := i3_counterexample_half_mod_eight hj hjn hno
  have hq : Odd (n / 2 - 1) := Nat.odd_iff.mpr (by omega)
  have h4 : 4 ∣ n := by
    by_contra h4
    exact hno (erdos_699_i3_of_not_four_dvd hj hjn h4)
  have hn : n = 2 * (n / 2 - 1 + 1) := by omega
  have hmod := i3_counterexample_half_moduli hn hq hj hjn hno
  have h01 := i3_counterexample_half_sub_one_not_dvd_pair hj hjn hno
  have h02 := i3_counterexample_half_sub_one_not_dvd_zero_two hj hjn hno
  have := odd_cubic_pair_exclusions_three_primes hq hj hmod.1 h01 h02 h12
  omega

end Erdos699Partial

/- ===== from Erdos699I3ThreeFactor ===== -/

/-! Restore the factor of three in the neighbor modulus when it occurs
in `n.choose 3`. These are partial results; the full target remains open. -/

namespace Erdos699Partial

lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 2
  simpa [Nat.descFactorial_succ, Nat.factorial, mul_comm] using h.symm

/-- Once three occurs in the first binomial, every odd divisor of its
uncancelled cubic is coprime to the second binomial in a counterexample. -/
theorem i3_counterexample_odd_cubic_coprime {n j m : ℕ}
    (hj : 4 ≤ j) (hjn : j ≤ n / 2) (hm : Odd m)
    (hmc : m ∣ n * (n - 1) * (n - 2)) (h3 : 3 ∣ n.choose 3)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    m.Coprime (n.choose j) := by
  obtain ⟨t, v, _, heq⟩ := Nat.exists_eq_two_pow_mul_odd
    (Nat.ne_of_gt (Nat.choose_pos (by omega : 3 ≤ n)))
  have hm3v := odd_dvd_three_mul_of_choose_three heq hm hmc
  by_contra hnc
  obtain ⟨p, hp, hpm, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hm.coprime_two_left) hpm
  have hpge : 3 ≤ p := by have := hp.two_le; omega
  have hpn : p ∣ n.choose 3 := by
    rcases hp.dvd_mul.mp (hpm.trans hm3v) with hp3 | hpv
    · have hple := Nat.le_of_dvd (by decide : 0 < 3) hp3
      have heq3 : p = 3 := by omega
      simpa only [heq3] using h3
    · exact hpv.trans (heq ▸ dvd_mul_left v _)
  exact hno ⟨p, hp, hpge, Nat.dvd_gcd hpn hpj⟩

/-- The neighbor congruence loses no factor of three when three divides
the first binomial. This follows from divisor transfer at index two. -/
theorem i3_counterexample_full_neighbor {n j : ℕ}
    (hj : 4 ≤ j) (hjn : j ≤ n / 2) (hn : Even n) (h3 : 3 ∣ n.choose 3)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    n - 1 ∣ j * (j - 1) := by
  have hm : Odd (n - 1) := Nat.odd_iff.mpr (by
    obtain ⟨a, ha⟩ := hn
    omega)
  have hmc : n - 1 ∣ n * (n - 1) * (n - 2) :=
    dvd_mul_of_dvd_left (dvd_mul_left (n - 1) n) _
  have hc := i3_counterexample_odd_cubic_coprime hj hjn hm hmc h3 hno
  have hchoose : n - 1 ∣ n.choose 2 := by
    apply hm.coprime_two_right.dvd_of_dvd_mul_left
    rw [two_mul_choose_two]
    exact dvd_mul_left (n - 1) n
  have hsmall := divisor_transfer (by omega : 2 ≤ j) hchoose hc
  rw [← two_mul_choose_two]
  exact dvd_mul_of_dvd_right hsmall 2

/-- Neither small multiplier is possible if the full neighbor divides
the pair product. No Pell or integral-point classification is needed. -/
theorem last_pair_full_neighbor_impossible {q j : ℕ} (hq : Odd q)
    (hj : 4 ≤ j) (hjq : j ≤ q)
    (hqdvd : q ∣ (j - 1) * (j - 2)) (hmdvd : 2 * q + 1 ∣ j * (j - 1)) : False := by
  obtain ⟨c, hc⟩ := hqdvd
  have hj1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
  have hj2 : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
  have hC : ((j : ℤ) - 1) * ((j : ℤ) - 2) = (q : ℤ) * (c : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hc
    push_cast at h
    rwa [hj1, hj2] at h
  have hM : 2 * (q : ℤ) + 1 ∣ (j : ℤ) * ((j : ℤ) - 1) := by
    have h := Int.ofNat_dvd.mpr hmdvd
    push_cast at h
    rwa [hj1] at h
  obtain ⟨b, hb⟩ := hM
  have hF : 2 * (q : ℤ) + 1 ∣ 4 * (j : ℤ) - 4 - (c : ℤ) := by
    refine ⟨2 * b - c, ?_⟩
    linear_combination 2 * hb - 2 * hC
  obtain ⟨d, hd⟩ := hF
  have h3M : 2 * (q : ℤ) + 1 ∣ 3 * (j : ℤ) * ((j : ℤ) - 1) := by
    exact ⟨3 * b, by linear_combination 3 * hb⟩
  have hqpos : 5 ≤ q := by obtain ⟨a, ha⟩ := hq; omega
  have hmul := pair_one_two_multipliers (by omega : 5 ≤ (q : ℤ))
    (by exact_mod_cast hq) (by omega : 4 ≤ (j : ℤ)) (by omega) hC h3M
  have hmne : 2 * (q : ℤ) + 1 ≠ 0 := by omega
  rcases hmul with h2 | h4
  · have hcancel : (2 * (q : ℤ) + 1) * (3 * d) = (2 * (q : ℤ) + 1) * 2 := by
      linear_combination h2 - 3 * hd
    have := mul_left_cancel₀ hmne hcancel
    omega
  · have hcancel : (2 * (q : ℤ) + 1) * (3 * d) = (2 * (q : ℤ) + 1) * 4 := by
      linear_combination h4 - 3 * hd
    have := mul_left_cancel₀ hmne hcancel
    omega

/-- An unconditional result with no bound on `n`: the two-prime slice holds
whenever three divides the first binomial. -/
theorem i3_of_two_primes_three_dvd_choose {n j : ℕ}
    (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hcard : (n / 2 - 1).primeFactors.card ≤ 2) (h3 : 3 ∣ n.choose 3) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  by_contra hno
  have hq8 := i3_counterexample_half_mod_eight hj hjn hno
  have hq : Odd (n / 2 - 1) := Nat.odd_iff.mpr (by omega)
  have hn4 : 4 ∣ n := by
    by_contra hnot4
    exact hno (erdos_699_i3_of_not_four_dvd hj hjn hnot4)
  have hneven : Even n := by
    obtain ⟨s, hs⟩ := hn4
    exact ⟨2 * s, by omega⟩
  have hneighbor := i3_counterexample_full_neighbor hj hjn hneven h3 hno
  have hn1 : n - 1 = 2 * (n / 2 - 1) + 1 := by omega
  rw [hn1] at hneighbor
  have hjq : j ≤ n / 2 - 1 := by
    by_contra hgt
    exact hno (i3_even_center hj)
  exact last_pair_full_neighbor_impossible hq hj hjq
    (i3_two_primes_force_last_pair hj hjn hcard hno) hneighbor

end Erdos699Partial

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R2_H2_R1.H1 := by
  intro n j hj hjn hcard h3
  exact Erdos699Partial.i3_of_two_primes_three_dvd_choose hj hjn hcard h3
