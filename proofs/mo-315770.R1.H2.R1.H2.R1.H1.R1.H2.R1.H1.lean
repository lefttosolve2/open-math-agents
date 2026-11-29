import OMAReductions.R_mo_315770_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Proof of step mo-315770.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1 (MathOverflow 315770): n = 3 * 5 * c * d * e with primes
-- 5 < c < d < e and c = 79. The divisor sum is F 3 5 c d e (32 explicit terms), antitone in each prime, with
-- 0 < F < 2; a case tree over c, d, e (exact thresholds by rational arithmetic, rechecked by norm_num; prime ranges by
-- decide +kernel) shows F is never 1.

namespace OMA315770F12sH1

def F (a b c d e : ℕ) : ℚ :=
  1 / (1 + 1) + 1 / ((e : ℚ) + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) * (e : ℚ) + 1)
    + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) * (e : ℚ) + 1)
    + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) * (e : ℚ) + 1)
    + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1)

def H0 : ℚ :=
  1 / (1 + 1)

theorem lo0t1 (a b c d e : ℕ) (h : 1 ≤ H0) : 1 < F a b c d e := by
  have hpos : (0 : ℚ) < 1 / ((e : ℚ) + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) + 1)
    + 1 / ((c : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) + 1)
    + 1 / ((b : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1)
    + 1 / ((b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) + 1)
    + 1 / ((a : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1)
    + 1 / ((a : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) := by positivity
  unfold H0 at h
  unfold F
  linarith

def H1 (a : ℕ) : ℚ :=
  1 / (1 + 1) + 1 / ((a : ℚ) + 1)

theorem lo1t1 (a b c d e : ℕ) (h : 1 ≤ H1 a) : 1 < F a b c d e := by
  have hpos : (0 : ℚ) < 1 / ((e : ℚ) + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) + 1)
    + 1 / ((c : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) + 1)
    + 1 / ((b : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1)
    + 1 / ((b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) := by positivity
  unfold H1 at h
  unfold F
  linarith

def H2 (a b : ℕ) : ℚ :=
  1 / (1 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1)

theorem lo2t1 (a b c d e : ℕ) (h : 1 ≤ H2 a b) : 1 < F a b c d e := by
  have hpos : (0 : ℚ) < 1 / ((e : ℚ) + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) + 1)
    + 1 / ((c : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (e : ℚ) + 1)
    + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (e : ℚ) + 1)
    + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) := by positivity
  unfold H2 at h
  unfold F
  linarith

def H3 (a b c : ℕ) : ℚ :=
  1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1)
    + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1)

theorem lo3t1 (a b c d e : ℕ) (h : 1 ≤ H3 a b c) : 1 < F a b c d e := by
  have hpos : (0 : ℚ) < 1 / ((e : ℚ) + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (e : ℚ) + 1)
    + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1)
    + 1 / ((b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) := by positivity
  unfold H3 at h
  unfold F
  linarith

def H4 (a b c d : ℕ) : ℚ :=
  1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1)
    + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1)

theorem lo4t1 (a b c d e : ℕ) (h : 1 ≤ H4 a b c d) : 1 < F a b c d e := by
  have hpos : (0 : ℚ) < 1 / ((e : ℚ) + 1) + 1 / ((d : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) * (e : ℚ) + 1)
    + 1 / ((b : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) := by positivity
  unfold H4 at h
  unfold F
  linarith

theorem anti (a b c d e a' b' c' d' e' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) (hd : d' ≤ d) (he : e' ≤ e) :
    F a b c d e ≤ F a' b' c' d' e' := by
  unfold F
  gcongr

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (td : 2 < d) (te : 2 < e) (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nae : a ≠ e) (nbc : b ≠ c) (nbd : b ≠ d) (nbe : b ≠ e) (ncd : c ≠ d) (nce : c ≠ e) (nde : d ≠ e) :
    ∑ d ∈ ((a * b * c * d * e : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = F a b c d e := by
  have oa := ha.one_lt
  have ob := hb.one_lt
  have oc := hc.one_lt
  have od := hd.one_lt
  have oe := he.one_lt
  have cab : a.Coprime b := (Nat.coprime_primes ha hb).2 nab
  have cac : a.Coprime c := (Nat.coprime_primes ha hc).2 nac
  have cad : a.Coprime d := (Nat.coprime_primes ha hd).2 nad
  have cae : a.Coprime e := (Nat.coprime_primes ha he).2 nae
  have cbc : b.Coprime c := (Nat.coprime_primes hb hc).2 nbc
  have cbd : b.Coprime d := (Nat.coprime_primes hb hd).2 nbd
  have cbe : b.Coprime e := (Nat.coprime_primes hb he).2 nbe
  have ccd : c.Coprime d := (Nat.coprime_primes hc hd).2 ncd
  have cce : c.Coprime e := (Nat.coprime_primes hc he).2 nce
  have cde : d.Coprime e := (Nat.coprime_primes hd he).2 nde
  rw [sum_div_mul (Nat.Coprime.mul (Nat.Coprime.mul (Nat.Coprime.mul cae cbe) cce) cde), sum_div_mul (Nat.Coprime.mul (Nat.Coprime.mul cad cbd) ccd), sum_div_mul (Nat.Coprime.mul cac cbc), sum_div_mul cab]
  rw [ha.divisors, hb.divisors, hc.divisors, hd.divisors, he.divisors]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_pair (show (1 : ℕ) ≠ a by omega), Finset.sum_pair (show (1 : ℕ) ≠ b by omega), Finset.sum_pair (show (1 : ℕ) ≠ c by omega), Finset.sum_pair (show (1 : ℕ) ≠ d by omega), Finset.sum_pair (show (1 : ℕ) ≠ e by omega)]
  unfold F
  try simp only [Function.Embedding.coeFn_mk]
  push_cast
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P80_661 (v : ℕ) (hv : v.Prime) (h1 : 80 ≤ v) (h2 : v < 661) : v = 83 ∨ v = 89 ∨ v = 97 ∨ v = 101 ∨ v = 103 ∨ v = 107 ∨ v = 109 ∨ v = 113 ∨ v = 127 ∨ v = 131 ∨ v = 137 ∨ v = 139 ∨ v = 149 ∨ v = 151 ∨ v = 157 ∨ v = 163 ∨ v = 167 ∨ v = 173 ∨ v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 ∨ v = 263 ∨ v = 269 ∨ v = 271 ∨ v = 277 ∨ v = 281 ∨ v = 283 ∨ v = 293 ∨ v = 307 ∨ v = 311 ∨ v = 313 ∨ v = 317 ∨ v = 331 ∨ v = 337 ∨ v = 347 ∨ v = 349 ∨ v = 353 ∨ v = 359 ∨ v = 367 ∨ v = 373 ∨ v = 379 ∨ v = 383 ∨ v = 389 ∨ v = 397 ∨ v = 401 ∨ v = 409 ∨ v = 419 ∨ v = 421 ∨ v = 431 ∨ v = 433 ∨ v = 439 ∨ v = 443 ∨ v = 449 ∨ v = 457 ∨ v = 461 ∨ v = 463 ∨ v = 467 ∨ v = 479 ∨ v = 487 ∨ v = 491 ∨ v = 499 ∨ v = 503 ∨ v = 509 ∨ v = 521 ∨ v = 523 ∨ v = 541 ∨ v = 547 ∨ v = 557 ∨ v = 563 ∨ v = 569 ∨ v = 571 ∨ v = 577 ∨ v = 587 ∨ v = 593 ∨ v = 599 ∨ v = 601 ∨ v = 607 ∨ v = 613 ∨ v = 617 ∨ v = 619 ∨ v = 631 ∨ v = 641 ∨ v = 643 ∨ v = 647 ∨ v = 653 ∨ v = 659 := by
  have key : ∀ w, 80 ≤ w → w < 661 → (∃ m, m < 26 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 83 ∨ w = 89 ∨ w = 97 ∨ w = 101 ∨ w = 103 ∨ w = 107 ∨ w = 109 ∨ w = 113 ∨ w = 127 ∨ w = 131 ∨ w = 137 ∨ w = 139 ∨ w = 149 ∨ w = 151 ∨ w = 157 ∨ w = 163 ∨ w = 167 ∨ w = 173 ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 ∨ w = 263 ∨ w = 269 ∨ w = 271 ∨ w = 277 ∨ w = 281 ∨ w = 283 ∨ w = 293 ∨ w = 307 ∨ w = 311 ∨ w = 313 ∨ w = 317 ∨ w = 331 ∨ w = 337 ∨ w = 347 ∨ w = 349 ∨ w = 353 ∨ w = 359 ∨ w = 367 ∨ w = 373 ∨ w = 379 ∨ w = 383 ∨ w = 389 ∨ w = 397 ∨ w = 401 ∨ w = 409 ∨ w = 419 ∨ w = 421 ∨ w = 431 ∨ w = 433 ∨ w = 439 ∨ w = 443 ∨ w = 449 ∨ w = 457 ∨ w = 461 ∨ w = 463 ∨ w = 467 ∨ w = 479 ∨ w = 487 ∨ w = 491 ∨ w = 499 ∨ w = 503 ∨ w = 509 ∨ w = 521 ∨ w = 523 ∨ w = 541 ∨ w = 547 ∨ w = 557 ∨ w = 563 ∨ w = 569 ∨ w = 571 ∨ w = 577 ∨ w = 587 ∨ w = 593 ∨ w = 599 ∨ w = 601 ∨ w = 607 ∨ w = 613 ∨ w = 617 ∨ w = 619 ∨ w = 631 ∨ w = 641 ∨ w = 643 ∨ w = 647 ∨ w = 653 ∨ w = 659 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P661_1361 (v : ℕ) (hv : v.Prime) (h1 : 661 ≤ v) (h2 : v < 1361) : v = 661 ∨ v = 673 ∨ v = 677 ∨ v = 683 ∨ v = 691 ∨ v = 701 ∨ v = 709 ∨ v = 719 ∨ v = 727 ∨ v = 733 ∨ v = 739 ∨ v = 743 ∨ v = 751 ∨ v = 757 ∨ v = 761 ∨ v = 769 ∨ v = 773 ∨ v = 787 ∨ v = 797 ∨ v = 809 ∨ v = 811 ∨ v = 821 ∨ v = 823 ∨ v = 827 ∨ v = 829 ∨ v = 839 ∨ v = 853 ∨ v = 857 ∨ v = 859 ∨ v = 863 ∨ v = 877 ∨ v = 881 ∨ v = 883 ∨ v = 887 ∨ v = 907 ∨ v = 911 ∨ v = 919 ∨ v = 929 ∨ v = 937 ∨ v = 941 ∨ v = 947 ∨ v = 953 ∨ v = 967 ∨ v = 971 ∨ v = 977 ∨ v = 983 ∨ v = 991 ∨ v = 997 ∨ v = 1009 ∨ v = 1013 ∨ v = 1019 ∨ v = 1021 ∨ v = 1031 ∨ v = 1033 ∨ v = 1039 ∨ v = 1049 ∨ v = 1051 ∨ v = 1061 ∨ v = 1063 ∨ v = 1069 ∨ v = 1087 ∨ v = 1091 ∨ v = 1093 ∨ v = 1097 ∨ v = 1103 ∨ v = 1109 ∨ v = 1117 ∨ v = 1123 ∨ v = 1129 ∨ v = 1151 ∨ v = 1153 ∨ v = 1163 ∨ v = 1171 ∨ v = 1181 ∨ v = 1187 ∨ v = 1193 ∨ v = 1201 ∨ v = 1213 ∨ v = 1217 ∨ v = 1223 ∨ v = 1229 ∨ v = 1231 ∨ v = 1237 ∨ v = 1249 ∨ v = 1259 ∨ v = 1277 ∨ v = 1279 ∨ v = 1283 ∨ v = 1289 ∨ v = 1291 ∨ v = 1297 ∨ v = 1301 ∨ v = 1303 ∨ v = 1307 ∨ v = 1319 ∨ v = 1321 ∨ v = 1327 := by
  have key : ∀ w, 661 ≤ w → w < 1361 → (∃ m, m < 37 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 661 ∨ w = 673 ∨ w = 677 ∨ w = 683 ∨ w = 691 ∨ w = 701 ∨ w = 709 ∨ w = 719 ∨ w = 727 ∨ w = 733 ∨ w = 739 ∨ w = 743 ∨ w = 751 ∨ w = 757 ∨ w = 761 ∨ w = 769 ∨ w = 773 ∨ w = 787 ∨ w = 797 ∨ w = 809 ∨ w = 811 ∨ w = 821 ∨ w = 823 ∨ w = 827 ∨ w = 829 ∨ w = 839 ∨ w = 853 ∨ w = 857 ∨ w = 859 ∨ w = 863 ∨ w = 877 ∨ w = 881 ∨ w = 883 ∨ w = 887 ∨ w = 907 ∨ w = 911 ∨ w = 919 ∨ w = 929 ∨ w = 937 ∨ w = 941 ∨ w = 947 ∨ w = 953 ∨ w = 967 ∨ w = 971 ∨ w = 977 ∨ w = 983 ∨ w = 991 ∨ w = 997 ∨ w = 1009 ∨ w = 1013 ∨ w = 1019 ∨ w = 1021 ∨ w = 1031 ∨ w = 1033 ∨ w = 1039 ∨ w = 1049 ∨ w = 1051 ∨ w = 1061 ∨ w = 1063 ∨ w = 1069 ∨ w = 1087 ∨ w = 1091 ∨ w = 1093 ∨ w = 1097 ∨ w = 1103 ∨ w = 1109 ∨ w = 1117 ∨ w = 1123 ∨ w = 1129 ∨ w = 1151 ∨ w = 1153 ∨ w = 1163 ∨ w = 1171 ∨ w = 1181 ∨ w = 1187 ∨ w = 1193 ∨ w = 1201 ∨ w = 1213 ∨ w = 1217 ∨ w = 1223 ∨ w = 1229 ∨ w = 1231 ∨ w = 1237 ∨ w = 1249 ∨ w = 1259 ∨ w = 1277 ∨ w = 1279 ∨ w = 1283 ∨ w = 1289 ∨ w = 1291 ∨ w = 1297 ∨ w = 1301 ∨ w = 1303 ∨ w = 1307 ∨ w = 1319 ∨ w = 1321 ∨ w = 1327 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P1361_2083 (v : ℕ) (hv : v.Prime) (h1 : 1361 ≤ v) (h2 : v < 2083) : v = 1361 ∨ v = 1367 ∨ v = 1373 ∨ v = 1381 ∨ v = 1399 ∨ v = 1409 ∨ v = 1423 ∨ v = 1427 ∨ v = 1429 ∨ v = 1433 ∨ v = 1439 ∨ v = 1447 ∨ v = 1451 ∨ v = 1453 ∨ v = 1459 ∨ v = 1471 ∨ v = 1481 ∨ v = 1483 ∨ v = 1487 ∨ v = 1489 ∨ v = 1493 ∨ v = 1499 ∨ v = 1511 ∨ v = 1523 ∨ v = 1531 ∨ v = 1543 ∨ v = 1549 ∨ v = 1553 ∨ v = 1559 ∨ v = 1567 ∨ v = 1571 ∨ v = 1579 ∨ v = 1583 ∨ v = 1597 ∨ v = 1601 ∨ v = 1607 ∨ v = 1609 ∨ v = 1613 ∨ v = 1619 ∨ v = 1621 ∨ v = 1627 ∨ v = 1637 ∨ v = 1657 ∨ v = 1663 ∨ v = 1667 ∨ v = 1669 ∨ v = 1693 ∨ v = 1697 ∨ v = 1699 ∨ v = 1709 ∨ v = 1721 ∨ v = 1723 ∨ v = 1733 ∨ v = 1741 ∨ v = 1747 ∨ v = 1753 ∨ v = 1759 ∨ v = 1777 ∨ v = 1783 ∨ v = 1787 ∨ v = 1789 ∨ v = 1801 ∨ v = 1811 ∨ v = 1823 ∨ v = 1831 ∨ v = 1847 ∨ v = 1861 ∨ v = 1867 ∨ v = 1871 ∨ v = 1873 ∨ v = 1877 ∨ v = 1879 ∨ v = 1889 ∨ v = 1901 ∨ v = 1907 ∨ v = 1913 ∨ v = 1931 ∨ v = 1933 ∨ v = 1949 ∨ v = 1951 ∨ v = 1973 ∨ v = 1979 ∨ v = 1987 ∨ v = 1993 ∨ v = 1997 ∨ v = 1999 ∨ v = 2003 ∨ v = 2011 ∨ v = 2017 ∨ v = 2027 ∨ v = 2029 ∨ v = 2039 ∨ v = 2053 ∨ v = 2063 ∨ v = 2069 ∨ v = 2081 := by
  have key : ∀ w, 1361 ≤ w → w < 2083 → (∃ m, m < 46 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 1361 ∨ w = 1367 ∨ w = 1373 ∨ w = 1381 ∨ w = 1399 ∨ w = 1409 ∨ w = 1423 ∨ w = 1427 ∨ w = 1429 ∨ w = 1433 ∨ w = 1439 ∨ w = 1447 ∨ w = 1451 ∨ w = 1453 ∨ w = 1459 ∨ w = 1471 ∨ w = 1481 ∨ w = 1483 ∨ w = 1487 ∨ w = 1489 ∨ w = 1493 ∨ w = 1499 ∨ w = 1511 ∨ w = 1523 ∨ w = 1531 ∨ w = 1543 ∨ w = 1549 ∨ w = 1553 ∨ w = 1559 ∨ w = 1567 ∨ w = 1571 ∨ w = 1579 ∨ w = 1583 ∨ w = 1597 ∨ w = 1601 ∨ w = 1607 ∨ w = 1609 ∨ w = 1613 ∨ w = 1619 ∨ w = 1621 ∨ w = 1627 ∨ w = 1637 ∨ w = 1657 ∨ w = 1663 ∨ w = 1667 ∨ w = 1669 ∨ w = 1693 ∨ w = 1697 ∨ w = 1699 ∨ w = 1709 ∨ w = 1721 ∨ w = 1723 ∨ w = 1733 ∨ w = 1741 ∨ w = 1747 ∨ w = 1753 ∨ w = 1759 ∨ w = 1777 ∨ w = 1783 ∨ w = 1787 ∨ w = 1789 ∨ w = 1801 ∨ w = 1811 ∨ w = 1823 ∨ w = 1831 ∨ w = 1847 ∨ w = 1861 ∨ w = 1867 ∨ w = 1871 ∨ w = 1873 ∨ w = 1877 ∨ w = 1879 ∨ w = 1889 ∨ w = 1901 ∨ w = 1907 ∨ w = 1913 ∨ w = 1931 ∨ w = 1933 ∨ w = 1949 ∨ w = 1951 ∨ w = 1973 ∨ w = 1979 ∨ w = 1987 ∨ w = 1993 ∨ w = 1997 ∨ w = 1999 ∨ w = 2003 ∨ w = 2011 ∨ w = 2017 ∨ w = 2027 ∨ w = 2029 ∨ w = 2039 ∨ w = 2053 ∨ w = 2063 ∨ w = 2069 ∨ w = 2081 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P2083_2281 (v : ℕ) (hv : v.Prime) (h1 : 2083 ≤ v) (h2 : v < 2281) : v = 2083 ∨ v = 2087 ∨ v = 2089 ∨ v = 2099 ∨ v = 2111 ∨ v = 2113 ∨ v = 2129 ∨ v = 2131 ∨ v = 2137 ∨ v = 2141 ∨ v = 2143 ∨ v = 2153 ∨ v = 2161 ∨ v = 2179 ∨ v = 2203 ∨ v = 2207 ∨ v = 2213 ∨ v = 2221 ∨ v = 2237 ∨ v = 2239 ∨ v = 2243 ∨ v = 2251 ∨ v = 2267 ∨ v = 2269 ∨ v = 2273 := by
  have key : ∀ w, 2083 ≤ w → w < 2281 → (∃ m, m < 48 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 2083 ∨ w = 2087 ∨ w = 2089 ∨ w = 2099 ∨ w = 2111 ∨ w = 2113 ∨ w = 2129 ∨ w = 2131 ∨ w = 2137 ∨ w = 2141 ∨ w = 2143 ∨ w = 2153 ∨ w = 2161 ∨ w = 2179 ∨ w = 2203 ∨ w = 2207 ∨ w = 2213 ∨ w = 2221 ∨ w = 2237 ∨ w = 2239 ∨ w = 2243 ∨ w = 2251 ∨ w = 2267 ∨ w = 2269 ∨ w = 2273 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P2281_2417 (v : ℕ) (hv : v.Prime) (h1 : 2281 ≤ v) (h2 : v < 2417) : v = 2281 ∨ v = 2287 ∨ v = 2293 ∨ v = 2297 ∨ v = 2309 ∨ v = 2311 ∨ v = 2333 ∨ v = 2339 ∨ v = 2341 ∨ v = 2347 ∨ v = 2351 ∨ v = 2357 ∨ v = 2371 ∨ v = 2377 ∨ v = 2381 ∨ v = 2383 ∨ v = 2389 ∨ v = 2393 ∨ v = 2399 ∨ v = 2411 := by
  have key : ∀ w, 2281 ≤ w → w < 2417 → (∃ m, m < 50 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 2281 ∨ w = 2287 ∨ w = 2293 ∨ w = 2297 ∨ w = 2309 ∨ w = 2311 ∨ w = 2333 ∨ w = 2339 ∨ w = 2341 ∨ w = 2347 ∨ w = 2351 ∨ w = 2357 ∨ w = 2371 ∨ w = 2377 ∨ w = 2381 ∨ w = 2383 ∨ w = 2389 ∨ w = 2393 ∨ w = 2399 ∨ w = 2411 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P2417_2609 (v : ℕ) (hv : v.Prime) (h1 : 2417 ≤ v) (h2 : v < 2609) : v = 2417 ∨ v = 2423 ∨ v = 2437 ∨ v = 2441 ∨ v = 2447 ∨ v = 2459 ∨ v = 2467 ∨ v = 2473 ∨ v = 2477 ∨ v = 2503 ∨ v = 2521 ∨ v = 2531 ∨ v = 2539 ∨ v = 2543 ∨ v = 2549 ∨ v = 2551 ∨ v = 2557 ∨ v = 2579 ∨ v = 2591 ∨ v = 2593 := by
  have key : ∀ w, 2417 ≤ w → w < 2609 → (∃ m, m < 52 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 2417 ∨ w = 2423 ∨ w = 2437 ∨ w = 2441 ∨ w = 2447 ∨ w = 2459 ∨ w = 2467 ∨ w = 2473 ∨ w = 2477 ∨ w = 2503 ∨ w = 2521 ∨ w = 2531 ∨ w = 2539 ∨ w = 2543 ∨ w = 2549 ∨ w = 2551 ∨ w = 2557 ∨ w = 2579 ∨ w = 2591 ∨ w = 2593 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P2609_2731 (v : ℕ) (hv : v.Prime) (h1 : 2609 ≤ v) (h2 : v < 2731) : v = 2609 ∨ v = 2617 ∨ v = 2621 ∨ v = 2633 ∨ v = 2647 ∨ v = 2657 ∨ v = 2659 ∨ v = 2663 ∨ v = 2671 ∨ v = 2677 ∨ v = 2683 ∨ v = 2687 ∨ v = 2689 ∨ v = 2693 ∨ v = 2699 ∨ v = 2707 ∨ v = 2711 ∨ v = 2713 ∨ v = 2719 ∨ v = 2729 := by
  have key : ∀ w, 2609 ≤ w → w < 2731 → (∃ m, m < 53 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 2609 ∨ w = 2617 ∨ w = 2621 ∨ w = 2633 ∨ w = 2647 ∨ w = 2657 ∨ w = 2659 ∨ w = 2663 ∨ w = 2671 ∨ w = 2677 ∨ w = 2683 ∨ w = 2687 ∨ w = 2689 ∨ w = 2693 ∨ w = 2699 ∨ w = 2707 ∨ w = 2711 ∨ w = 2713 ∨ w = 2719 ∨ w = 2729 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P2731_2897 (v : ℕ) (hv : v.Prime) (h1 : 2731 ≤ v) (h2 : v < 2897) : v = 2731 ∨ v = 2741 ∨ v = 2749 ∨ v = 2753 ∨ v = 2767 ∨ v = 2777 ∨ v = 2789 ∨ v = 2791 ∨ v = 2797 ∨ v = 2801 ∨ v = 2803 ∨ v = 2819 ∨ v = 2833 ∨ v = 2837 ∨ v = 2843 ∨ v = 2851 ∨ v = 2857 ∨ v = 2861 ∨ v = 2879 ∨ v = 2887 := by
  have key : ∀ w, 2731 ≤ w → w < 2897 → (∃ m, m < 54 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 2731 ∨ w = 2741 ∨ w = 2749 ∨ w = 2753 ∨ w = 2767 ∨ w = 2777 ∨ w = 2789 ∨ w = 2791 ∨ w = 2797 ∨ w = 2801 ∨ w = 2803 ∨ w = 2819 ∨ w = 2833 ∨ w = 2837 ∨ w = 2843 ∨ w = 2851 ∨ w = 2857 ∨ w = 2861 ∨ w = 2879 ∨ w = 2887 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P2897_3067 (v : ℕ) (hv : v.Prime) (h1 : 2897 ≤ v) (h2 : v < 3067) : v = 2897 ∨ v = 2903 ∨ v = 2909 ∨ v = 2917 ∨ v = 2927 ∨ v = 2939 ∨ v = 2953 ∨ v = 2957 ∨ v = 2963 ∨ v = 2969 ∨ v = 2971 ∨ v = 2999 ∨ v = 3001 ∨ v = 3011 ∨ v = 3019 ∨ v = 3023 ∨ v = 3037 ∨ v = 3041 ∨ v = 3049 ∨ v = 3061 := by
  have key : ∀ w, 2897 ≤ w → w < 3067 → (∃ m, m < 56 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 2897 ∨ w = 2903 ∨ w = 2909 ∨ w = 2917 ∨ w = 2927 ∨ w = 2939 ∨ w = 2953 ∨ w = 2957 ∨ w = 2963 ∨ w = 2969 ∨ w = 2971 ∨ w = 2999 ∨ w = 3001 ∨ w = 3011 ∨ w = 3019 ∨ w = 3023 ∨ w = 3037 ∨ w = 3041 ∨ w = 3049 ∨ w = 3061 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P3067_3253 (v : ℕ) (hv : v.Prime) (h1 : 3067 ≤ v) (h2 : v < 3253) : v = 3067 ∨ v = 3079 ∨ v = 3083 ∨ v = 3089 ∨ v = 3109 ∨ v = 3119 ∨ v = 3121 ∨ v = 3137 ∨ v = 3163 ∨ v = 3167 ∨ v = 3169 ∨ v = 3181 ∨ v = 3187 ∨ v = 3191 ∨ v = 3203 ∨ v = 3209 ∨ v = 3217 ∨ v = 3221 ∨ v = 3229 ∨ v = 3251 := by
  have key : ∀ w, 3067 ≤ w → w < 3253 → (∃ m, m < 58 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 3067 ∨ w = 3079 ∨ w = 3083 ∨ w = 3089 ∨ w = 3109 ∨ w = 3119 ∨ w = 3121 ∨ w = 3137 ∨ w = 3163 ∨ w = 3167 ∨ w = 3169 ∨ w = 3181 ∨ w = 3187 ∨ w = 3191 ∨ w = 3203 ∨ w = 3209 ∨ w = 3217 ∨ w = 3221 ∨ w = 3229 ∨ w = 3251 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P3253_3407 (v : ℕ) (hv : v.Prime) (h1 : 3253 ≤ v) (h2 : v < 3407) : v = 3253 ∨ v = 3257 ∨ v = 3259 ∨ v = 3271 ∨ v = 3299 ∨ v = 3301 ∨ v = 3307 ∨ v = 3313 ∨ v = 3319 ∨ v = 3323 ∨ v = 3329 ∨ v = 3331 ∨ v = 3343 ∨ v = 3347 ∨ v = 3359 ∨ v = 3361 ∨ v = 3371 ∨ v = 3373 ∨ v = 3389 ∨ v = 3391 := by
  have key : ∀ w, 3253 ≤ w → w < 3407 → (∃ m, m < 59 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 3253 ∨ w = 3257 ∨ w = 3259 ∨ w = 3271 ∨ w = 3299 ∨ w = 3301 ∨ w = 3307 ∨ w = 3313 ∨ w = 3319 ∨ w = 3323 ∨ w = 3329 ∨ w = 3331 ∨ w = 3343 ∨ w = 3347 ∨ w = 3359 ∨ w = 3361 ∨ w = 3371 ∨ w = 3373 ∨ w = 3389 ∨ w = 3391 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P3407_3559 (v : ℕ) (hv : v.Prime) (h1 : 3407 ≤ v) (h2 : v < 3559) : v = 3407 ∨ v = 3413 ∨ v = 3433 ∨ v = 3449 ∨ v = 3457 ∨ v = 3461 ∨ v = 3463 ∨ v = 3467 ∨ v = 3469 ∨ v = 3491 ∨ v = 3499 ∨ v = 3511 ∨ v = 3517 ∨ v = 3527 ∨ v = 3529 ∨ v = 3533 ∨ v = 3539 ∨ v = 3541 ∨ v = 3547 ∨ v = 3557 := by
  have key : ∀ w, 3407 ≤ w → w < 3559 → (∃ m, m < 60 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 3407 ∨ w = 3413 ∨ w = 3433 ∨ w = 3449 ∨ w = 3457 ∨ w = 3461 ∨ w = 3463 ∨ w = 3467 ∨ w = 3469 ∨ w = 3491 ∨ w = 3499 ∨ w = 3511 ∨ w = 3517 ∨ w = 3527 ∨ w = 3529 ∨ w = 3533 ∨ w = 3539 ∨ w = 3541 ∨ w = 3547 ∨ w = 3557 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P3559_3719 (v : ℕ) (hv : v.Prime) (h1 : 3559 ≤ v) (h2 : v < 3719) : v = 3559 ∨ v = 3571 ∨ v = 3581 ∨ v = 3583 ∨ v = 3593 ∨ v = 3607 ∨ v = 3613 ∨ v = 3617 ∨ v = 3623 ∨ v = 3631 ∨ v = 3637 ∨ v = 3643 ∨ v = 3659 ∨ v = 3671 ∨ v = 3673 ∨ v = 3677 ∨ v = 3691 ∨ v = 3697 ∨ v = 3701 ∨ v = 3709 := by
  have key : ∀ w, 3559 ≤ w → w < 3719 → (∃ m, m < 61 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 3559 ∨ w = 3571 ∨ w = 3581 ∨ w = 3583 ∨ w = 3593 ∨ w = 3607 ∨ w = 3613 ∨ w = 3617 ∨ w = 3623 ∨ w = 3631 ∨ w = 3637 ∨ w = 3643 ∨ w = 3659 ∨ w = 3671 ∨ w = 3673 ∨ w = 3677 ∨ w = 3691 ∨ w = 3697 ∨ w = 3701 ∨ w = 3709 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P3719_3889 (v : ℕ) (hv : v.Prime) (h1 : 3719 ≤ v) (h2 : v < 3889) : v = 3719 ∨ v = 3727 ∨ v = 3733 ∨ v = 3739 ∨ v = 3761 ∨ v = 3767 ∨ v = 3769 ∨ v = 3779 ∨ v = 3793 ∨ v = 3797 ∨ v = 3803 ∨ v = 3821 ∨ v = 3823 ∨ v = 3833 ∨ v = 3847 ∨ v = 3851 ∨ v = 3853 ∨ v = 3863 ∨ v = 3877 ∨ v = 3881 := by
  have key : ∀ w, 3719 ≤ w → w < 3889 → (∃ m, m < 63 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 3719 ∨ w = 3727 ∨ w = 3733 ∨ w = 3739 ∨ w = 3761 ∨ w = 3767 ∨ w = 3769 ∨ w = 3779 ∨ w = 3793 ∨ w = 3797 ∨ w = 3803 ∨ w = 3821 ∨ w = 3823 ∨ w = 3833 ∨ w = 3847 ∨ w = 3851 ∨ w = 3853 ∨ w = 3863 ∨ w = 3877 ∨ w = 3881 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P3889_4051 (v : ℕ) (hv : v.Prime) (h1 : 3889 ≤ v) (h2 : v < 4051) : v = 3889 ∨ v = 3907 ∨ v = 3911 ∨ v = 3917 ∨ v = 3919 ∨ v = 3923 ∨ v = 3929 ∨ v = 3931 ∨ v = 3943 ∨ v = 3947 ∨ v = 3967 ∨ v = 3989 ∨ v = 4001 ∨ v = 4003 ∨ v = 4007 ∨ v = 4013 ∨ v = 4019 ∨ v = 4021 ∨ v = 4027 ∨ v = 4049 := by
  have key : ∀ w, 3889 ≤ w → w < 4051 → (∃ m, m < 64 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 3889 ∨ w = 3907 ∨ w = 3911 ∨ w = 3917 ∨ w = 3919 ∨ w = 3923 ∨ w = 3929 ∨ w = 3931 ∨ w = 3943 ∨ w = 3947 ∨ w = 3967 ∨ w = 3989 ∨ w = 4001 ∨ w = 4003 ∨ w = 4007 ∨ w = 4013 ∨ w = 4019 ∨ w = 4021 ∨ w = 4027 ∨ w = 4049 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P4051_4229 (v : ℕ) (hv : v.Prime) (h1 : 4051 ≤ v) (h2 : v < 4229) : v = 4051 ∨ v = 4057 ∨ v = 4073 ∨ v = 4079 ∨ v = 4091 ∨ v = 4093 ∨ v = 4099 ∨ v = 4111 ∨ v = 4127 ∨ v = 4129 ∨ v = 4133 ∨ v = 4139 ∨ v = 4153 ∨ v = 4157 ∨ v = 4159 ∨ v = 4177 ∨ v = 4201 ∨ v = 4211 ∨ v = 4217 ∨ v = 4219 := by
  have key : ∀ w, 4051 ≤ w → w < 4229 → (∃ m, m < 66 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 4051 ∨ w = 4057 ∨ w = 4073 ∨ w = 4079 ∨ w = 4091 ∨ w = 4093 ∨ w = 4099 ∨ w = 4111 ∨ w = 4127 ∨ w = 4129 ∨ w = 4133 ∨ w = 4139 ∨ w = 4153 ∨ w = 4157 ∨ w = 4159 ∨ w = 4177 ∨ w = 4201 ∨ w = 4211 ∨ w = 4217 ∨ w = 4219 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P4229_4245 (v : ℕ) (hv : v.Prime) (h1 : 4229 ≤ v) (h2 : v < 4245) : v = 4229 ∨ v = 4231 ∨ v = 4241 ∨ v = 4243 := by
  have key : ∀ w, 4229 ≤ w → w < 4245 → (∃ m, m < 66 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 4229 ∨ w = 4231 ∨ w = 4241 ∨ w = 4243 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
theorem t1 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (ea : a = 3) (eb : b = 5) (ec : c = 79) (hlo : 80 ≤ d) (h : d < 661) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P80_661 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ne_of_gt (lo4t1 3 5 79 83 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 89 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 97 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 101 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 103 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 107 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 109 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 113 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 127 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 131 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 137 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 139 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 149 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 151 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 157 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 163 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 167 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 173 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 179 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 181 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 191 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 193 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 197 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 199 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 211 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 223 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 227 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 229 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 233 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 239 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 241 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 251 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 257 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 263 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 269 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 271 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 277 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 281 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 283 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 293 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 307 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 311 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 313 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 317 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 331 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 337 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 347 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 349 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 353 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 359 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 367 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 373 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 379 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 383 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 389 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 397 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 401 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 409 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 419 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 421 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 431 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 433 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 439 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 443 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 449 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 457 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 461 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 463 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 467 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 479 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 487 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 491 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 499 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 503 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 509 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 521 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 523 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 541 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 547 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 557 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 563 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 569 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 571 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 577 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 587 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 593 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 599 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 601 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 607 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 613 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 617 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 619 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 631 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 641 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 643 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 647 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 653 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 659 e (by norm_num [H4]))

set_option maxHeartbeats 0 in
theorem t2 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (ea : a = 3) (eb : b = 5) (ec : c = 79) (hlo : 661 ≤ d) (h : d < 1361) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P661_1361 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ne_of_gt (lo4t1 3 5 79 661 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 673 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 677 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 683 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 691 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 701 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 709 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 719 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 727 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 733 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 739 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 743 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 751 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 757 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 761 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 769 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 773 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 787 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 797 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 809 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 811 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 821 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 823 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 827 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 829 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 839 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 853 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 857 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 859 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 863 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 877 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 881 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 883 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 887 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 907 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 911 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 919 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 929 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 937 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 941 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 947 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 953 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 967 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 971 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 977 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 983 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 991 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 997 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1009 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1013 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1019 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1021 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1031 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1033 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1039 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1049 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1051 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1061 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1063 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1069 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1087 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1091 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1093 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1097 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1103 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1109 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1117 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1123 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1129 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1151 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1153 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1163 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1171 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1181 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1187 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1193 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1201 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1213 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1217 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1223 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1229 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1231 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1237 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1249 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1259 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1277 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1279 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1283 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1289 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1291 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1297 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1301 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1303 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1307 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1319 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1321 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1327 e (by norm_num [H4]))

set_option maxHeartbeats 0 in
theorem t3 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (ea : a = 3) (eb : b = 5) (ec : c = 79) (hlo : 1361 ≤ d) (h : d < 2083) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P1361_2083 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ne_of_gt (lo4t1 3 5 79 1361 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1367 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1373 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1381 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1399 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1409 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1423 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1427 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1429 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1433 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1439 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1447 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1451 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1453 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1459 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1471 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1481 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1483 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1487 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1489 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1493 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1499 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1511 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1523 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1531 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1543 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1549 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1553 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1559 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1567 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1571 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1579 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1583 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1597 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1601 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1607 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1609 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1613 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1619 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1621 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1627 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1637 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1657 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1663 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1667 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1669 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1693 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1697 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1699 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1709 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1721 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1723 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1733 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1741 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1747 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1753 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1759 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1777 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1783 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1787 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1789 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1801 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1811 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1823 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1831 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1847 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1861 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1867 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1871 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1873 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1877 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1879 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1889 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1901 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1907 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1913 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1931 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1933 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1949 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1951 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1973 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1979 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1987 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1993 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1997 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 1999 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 2003 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 2011 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 2017 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 2027 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 2029 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 2039 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 2053 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 2063 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 2069 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 2081 e (by norm_num [H4]))

set_option maxHeartbeats 0 in
theorem t4 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (ea : a = 3) (eb : b = 5) (ec : c = 79) (hlo : 2083 ≤ d) (h : d < 2281) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P2083_2281 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ne_of_gt (lo4t1 3 5 79 2083 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 2087 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 2089 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 2099 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 2111 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 79 2113 e (by norm_num [H4]))
  · rcases le_or_gt e 662948 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2129 662948 3 5 79 2129 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2129 e 3 5 79 2129 662949 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 513151 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2131 513151 3 5 79 2131 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2131 e 3 5 79 2131 513152 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 306298 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2137 306298 3 5 79 2137 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2137 e 3 5 79 2137 306299 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 241658 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2141 241658 3 5 79 2141 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2141 e 3 5 79 2141 241659 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 218651 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2143 218651 3 5 79 2143 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2143 e 3 5 79 2143 218652 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 148402 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2153 148402 3 5 79 2153 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2153 e 3 5 79 2153 148403 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 118259 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2161 118259 3 5 79 2161 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2161 e 3 5 79 2161 118260 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 81470 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2179 81470 3 5 79 2179 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2179 e 3 5 79 2179 81471 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 57908 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2203 57908 3 5 79 2203 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2203 e 3 5 79 2203 57909 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 55277 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2207 55277 3 5 79 2207 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2207 e 3 5 79 2207 55278 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 51765 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2213 51765 3 5 79 2213 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2213 e 3 5 79 2213 51766 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 47747 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2221 47747 3 5 79 2221 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2221 e 3 5 79 2221 47748 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 41389 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2237 41389 3 5 79 2237 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2237 e 3 5 79 2237 41390 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 40717 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2239 40717 3 5 79 2239 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2239 e 3 5 79 2239 40718 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 39439 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2243 39439 3 5 79 2243 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2243 e 3 5 79 2243 39440 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 37122 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2251 37122 3 5 79 2251 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2251 e 3 5 79 2251 37123 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 33255 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2267 33255 3 5 79 2267 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2267 e 3 5 79 2267 33256 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 32831 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2269 32831 3 5 79 2269 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2269 e 3 5 79 2269 32832 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 32016 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2273 32016 3 5 79 2273 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2273 e 3 5 79 2273 32017 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t5 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (ea : a = 3) (eb : b = 5) (ec : c = 79) (hlo : 2281 ≤ d) (h : d < 2417) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P2281_2417 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 30510 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2281 30510 3 5 79 2281 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2281 e 3 5 79 2281 30511 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 29477 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2287 29477 3 5 79 2287 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2287 e 3 5 79 2287 29478 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 28516 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2293 28516 3 5 79 2293 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2293 e 3 5 79 2293 28517 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 27912 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2297 27912 3 5 79 2297 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2297 e 3 5 79 2297 27913 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 26256 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2309 26256 3 5 79 2309 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2309 e 3 5 79 2309 26257 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 26000 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2311 26000 3 5 79 2311 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2311 e 3 5 79 2311 26001 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 23508 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2333 23508 3 5 79 2333 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2333 e 3 5 79 2333 23509 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 22916 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2339 22916 3 5 79 2339 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2339 e 3 5 79 2339 22917 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 22726 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2341 22726 3 5 79 2341 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2341 e 3 5 79 2341 22727 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 22177 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2347 22177 3 5 79 2347 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2347 e 3 5 79 2347 22178 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 21826 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2351 21826 3 5 79 2351 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2351 e 3 5 79 2351 21827 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 21322 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2357 21322 3 5 79 2357 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2357 e 3 5 79 2357 21323 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 20242 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2371 20242 3 5 79 2371 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2371 e 3 5 79 2371 20243 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 19815 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2377 19815 3 5 79 2377 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2377 e 3 5 79 2377 19816 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 19542 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2381 19542 3 5 79 2381 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2381 e 3 5 79 2381 19543 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 19408 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2383 19408 3 5 79 2383 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2383 e 3 5 79 2383 19409 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 19020 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2389 19020 3 5 79 2389 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2389 e 3 5 79 2389 19021 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 18770 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2393 18770 3 5 79 2393 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2393 e 3 5 79 2393 18771 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 18409 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2399 18409 3 5 79 2399 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2399 e 3 5 79 2399 18410 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 17733 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2411 17733 3 5 79 2411 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2411 e 3 5 79 2411 17734 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t6 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (ea : a = 3) (eb : b = 5) (ec : c = 79) (hlo : 2417 ≤ d) (h : d < 2609) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P2417_2609 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 17415 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2417 17415 3 5 79 2417 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2417 e 3 5 79 2417 17416 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 17110 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2423 17110 3 5 79 2423 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2423 e 3 5 79 2423 17111 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 16443 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2437 16443 3 5 79 2437 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2437 e 3 5 79 2437 16444 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 16264 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2441 16264 3 5 79 2441 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2441 e 3 5 79 2441 16265 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 16002 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2447 16002 3 5 79 2447 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2447 e 3 5 79 2447 16003 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 15508 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2459 15508 3 5 79 2459 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2459 e 3 5 79 2459 15509 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 15197 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2467 15197 3 5 79 2467 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2467 e 3 5 79 2467 15198 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 14974 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2473 14974 3 5 79 2473 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2473 e 3 5 79 2473 14975 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 14829 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2477 14829 3 5 79 2477 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2477 e 3 5 79 2477 14830 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 13961 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2503 13961 3 5 79 2503 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2503 e 3 5 79 2503 13962 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 13427 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2521 13427 3 5 79 2521 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2521 e 3 5 79 2521 13428 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 13150 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2531 13150 3 5 79 2531 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2531 e 3 5 79 2531 13151 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 12939 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2539 12939 3 5 79 2539 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2539 e 3 5 79 2539 12940 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 12836 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2543 12836 3 5 79 2543 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2543 e 3 5 79 2543 12837 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 12685 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2549 12685 3 5 79 2549 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2549 e 3 5 79 2549 12686 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 12636 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2551 12636 3 5 79 2551 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2551 e 3 5 79 2551 12637 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 12491 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2557 12491 3 5 79 2557 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2557 e 3 5 79 2557 12492 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 11992 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2579 11992 3 5 79 2579 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2579 e 3 5 79 2579 11993 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 11739 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2591 11739 3 5 79 2591 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2591 e 3 5 79 2591 11740 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 11698 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2593 11698 3 5 79 2593 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2593 e 3 5 79 2593 11699 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t7 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (ea : a = 3) (eb : b = 5) (ec : c = 79) (hlo : 2609 ≤ d) (h : d < 2731) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P2609_2731 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 11383 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2609 11383 3 5 79 2609 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2609 e 3 5 79 2609 11384 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 11234 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2617 11234 3 5 79 2617 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2617 e 3 5 79 2617 11235 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 11161 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2621 11161 3 5 79 2621 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2621 e 3 5 79 2621 11162 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 10948 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2633 10948 3 5 79 2633 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2633 e 3 5 79 2633 10949 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 10713 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2647 10713 3 5 79 2647 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2647 e 3 5 79 2647 10714 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 10552 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2657 10552 3 5 79 2657 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2657 e 3 5 79 2657 10553 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 10521 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2659 10521 3 5 79 2659 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2659 e 3 5 79 2659 10522 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 10459 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2663 10459 3 5 79 2663 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2663 e 3 5 79 2663 10460 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 10337 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2671 10337 3 5 79 2671 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2671 e 3 5 79 2671 10338 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 10248 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2677 10248 3 5 79 2677 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2677 e 3 5 79 2677 10249 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 10161 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2683 10161 3 5 79 2683 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2683 e 3 5 79 2683 10162 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 10104 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2687 10104 3 5 79 2687 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2687 e 3 5 79 2687 10105 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 10076 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2689 10076 3 5 79 2689 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2689 e 3 5 79 2689 10077 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 10020 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2693 10020 3 5 79 2693 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2693 e 3 5 79 2693 10021 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 9938 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2699 9938 3 5 79 2699 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2699 e 3 5 79 2699 9939 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 9831 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2707 9831 3 5 79 2707 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2707 e 3 5 79 2707 9832 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 9779 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2711 9779 3 5 79 2711 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2711 e 3 5 79 2711 9780 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 9753 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2713 9753 3 5 79 2713 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2713 e 3 5 79 2713 9754 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 9676 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2719 9676 3 5 79 2719 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2719 e 3 5 79 2719 9677 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 9552 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2729 9552 3 5 79 2729 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2729 e 3 5 79 2729 9553 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t8 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (ea : a = 3) (eb : b = 5) (ec : c = 79) (hlo : 2731 ≤ d) (h : d < 2897) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P2731_2897 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 9527 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2731 9527 3 5 79 2731 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2731 e 3 5 79 2731 9528 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 9408 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2741 9408 3 5 79 2741 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2741 e 3 5 79 2741 9409 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 9315 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2749 9315 3 5 79 2749 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2749 e 3 5 79 2749 9316 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 9269 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2753 9269 3 5 79 2753 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2753 e 3 5 79 2753 9270 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 9114 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2767 9114 3 5 79 2767 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2767 e 3 5 79 2767 9115 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 9007 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2777 9007 3 5 79 2777 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2777 e 3 5 79 2777 9008 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 8883 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2789 8883 3 5 79 2789 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2789 e 3 5 79 2789 8884 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 8863 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2791 8863 3 5 79 2791 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2791 e 3 5 79 2791 8864 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 8803 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2797 8803 3 5 79 2797 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2797 e 3 5 79 2797 8804 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 8764 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2801 8764 3 5 79 2801 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2801 e 3 5 79 2801 8765 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 8744 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2803 8744 3 5 79 2803 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2803 e 3 5 79 2803 8745 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 8592 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2819 8592 3 5 79 2819 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2819 e 3 5 79 2819 8593 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 8465 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2833 8465 3 5 79 2833 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2833 e 3 5 79 2833 8466 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 8429 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2837 8429 3 5 79 2837 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2837 e 3 5 79 2837 8430 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 8377 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2843 8377 3 5 79 2843 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2843 e 3 5 79 2843 8378 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 8308 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2851 8308 3 5 79 2851 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2851 e 3 5 79 2851 8309 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 8258 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2857 8258 3 5 79 2857 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2857 e 3 5 79 2857 8259 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 8224 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2861 8224 3 5 79 2861 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2861 e 3 5 79 2861 8225 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 8079 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2879 8079 3 5 79 2879 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2879 e 3 5 79 2879 8080 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 8017 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2887 8017 3 5 79 2887 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2887 e 3 5 79 2887 8018 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t9 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (ea : a = 3) (eb : b = 5) (ec : c = 79) (hlo : 2897 ≤ d) (h : d < 3067) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P2897_3067 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 7941 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2897 7941 3 5 79 2897 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2897 e 3 5 79 2897 7942 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 7896 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2903 7896 3 5 79 2903 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2903 e 3 5 79 2903 7897 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 7852 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2909 7852 3 5 79 2909 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2909 e 3 5 79 2909 7853 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 7794 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2917 7794 3 5 79 2917 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2917 e 3 5 79 2917 7795 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 7724 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2927 7724 3 5 79 2927 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2927 e 3 5 79 2927 7725 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 7642 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2939 7642 3 5 79 2939 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2939 e 3 5 79 2939 7643 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 7549 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2953 7549 3 5 79 2953 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2953 e 3 5 79 2953 7550 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 7523 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2957 7523 3 5 79 2957 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2957 e 3 5 79 2957 7524 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 7484 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2963 7484 3 5 79 2963 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2963 e 3 5 79 2963 7485 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 7446 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2969 7446 3 5 79 2969 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2969 e 3 5 79 2969 7447 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 7433 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2971 7433 3 5 79 2971 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2971 e 3 5 79 2971 7434 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 7264 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 2999 7264 3 5 79 2999 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 2999 e 3 5 79 2999 7265 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 7252 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3001 7252 3 5 79 3001 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3001 e 3 5 79 3001 7253 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 7194 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3011 7194 3 5 79 3011 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3011 e 3 5 79 3011 7195 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 7149 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3019 7149 3 5 79 3019 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3019 e 3 5 79 3019 7150 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 7127 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3023 7127 3 5 79 3023 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3023 e 3 5 79 3023 7128 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 7050 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3037 7050 3 5 79 3037 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3037 e 3 5 79 3037 7051 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 7029 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3041 7029 3 5 79 3041 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3041 e 3 5 79 3041 7030 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6986 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3049 6986 3 5 79 3049 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3049 e 3 5 79 3049 6987 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6924 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3061 6924 3 5 79 3061 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3061 e 3 5 79 3061 6925 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t10 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (ea : a = 3) (eb : b = 5) (ec : c = 79) (hlo : 3067 ≤ d) (h : d < 3253) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P3067_3253 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 6894 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3067 6894 3 5 79 3067 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3067 e 3 5 79 3067 6895 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6834 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3079 6834 3 5 79 3079 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3079 e 3 5 79 3079 6835 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6814 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3083 6814 3 5 79 3083 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3083 e 3 5 79 3083 6815 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6785 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3089 6785 3 5 79 3089 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3089 e 3 5 79 3089 6786 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6691 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3109 6691 3 5 79 3109 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3109 e 3 5 79 3109 6692 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6645 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3119 6645 3 5 79 3119 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3119 e 3 5 79 3119 6646 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6636 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3121 6636 3 5 79 3121 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3121 e 3 5 79 3121 6637 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6565 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3137 6565 3 5 79 3137 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3137 e 3 5 79 3137 6566 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6454 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3163 6454 3 5 79 3163 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3163 e 3 5 79 3163 6455 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6437 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3167 6437 3 5 79 3167 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3167 e 3 5 79 3167 6438 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6429 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3169 6429 3 5 79 3169 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3169 e 3 5 79 3169 6430 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6380 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3181 6380 3 5 79 3181 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3181 e 3 5 79 3181 6381 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6356 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3187 6356 3 5 79 3187 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3187 e 3 5 79 3187 6357 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6340 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3191 6340 3 5 79 3191 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3191 e 3 5 79 3191 6341 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6293 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3203 6293 3 5 79 3203 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3203 e 3 5 79 3203 6294 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6270 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3209 6270 3 5 79 3209 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3209 e 3 5 79 3209 6271 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6240 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3217 6240 3 5 79 3217 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3217 e 3 5 79 3217 6241 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6225 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3221 6225 3 5 79 3221 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3221 e 3 5 79 3221 6226 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6195 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3229 6195 3 5 79 3229 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3229 e 3 5 79 3229 6196 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6116 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3251 6116 3 5 79 3251 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3251 e 3 5 79 3251 6117 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t11 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (ea : a = 3) (eb : b = 5) (ec : c = 79) (hlo : 3253 ≤ d) (h : d < 3407) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P3253_3407 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 6109 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3253 6109 3 5 79 3253 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3253 e 3 5 79 3253 6110 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6095 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3257 6095 3 5 79 3257 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3257 e 3 5 79 3257 6096 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6088 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3259 6088 3 5 79 3259 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3259 e 3 5 79 3259 6089 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6046 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3271 6046 3 5 79 3271 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3271 e 3 5 79 3271 6047 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5953 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3299 5953 3 5 79 3299 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3299 e 3 5 79 3299 5954 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5946 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3301 5946 3 5 79 3301 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3301 e 3 5 79 3301 5947 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5927 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3307 5927 3 5 79 3307 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3307 e 3 5 79 3307 5928 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5908 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3313 5908 3 5 79 3313 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3313 e 3 5 79 3313 5909 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5889 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3319 5889 3 5 79 3319 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3319 e 3 5 79 3319 5890 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5876 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3323 5876 3 5 79 3323 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3323 e 3 5 79 3323 5877 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5858 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3329 5858 3 5 79 3329 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3329 e 3 5 79 3329 5859 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5852 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3331 5852 3 5 79 3331 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3331 e 3 5 79 3331 5853 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5815 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3343 5815 3 5 79 3343 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3343 e 3 5 79 3343 5816 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5803 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3347 5803 3 5 79 3347 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3347 e 3 5 79 3347 5804 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5767 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3359 5767 3 5 79 3359 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3359 e 3 5 79 3359 5768 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5761 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3361 5761 3 5 79 3361 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3361 e 3 5 79 3361 5762 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5732 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3371 5732 3 5 79 3371 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3371 e 3 5 79 3371 5733 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5726 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3373 5726 3 5 79 3373 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3373 e 3 5 79 3373 5727 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5681 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3389 5681 3 5 79 3389 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3389 e 3 5 79 3389 5682 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5675 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3391 5675 3 5 79 3391 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3391 e 3 5 79 3391 5676 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t12 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (ea : a = 3) (eb : b = 5) (ec : c = 79) (hlo : 3407 ≤ d) (h : d < 3559) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P3407_3559 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 5631 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3407 5631 3 5 79 3407 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3407 e 3 5 79 3407 5632 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5615 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3413 5615 3 5 79 3413 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3413 e 3 5 79 3413 5616 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5561 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3433 5561 3 5 79 3433 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3433 e 3 5 79 3433 5562 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5520 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3449 5520 3 5 79 3449 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3449 e 3 5 79 3449 5521 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5499 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3457 5499 3 5 79 3457 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3457 e 3 5 79 3457 5500 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5489 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3461 5489 3 5 79 3461 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3461 e 3 5 79 3461 5490 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5484 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3463 5484 3 5 79 3463 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3463 e 3 5 79 3463 5485 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5474 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3467 5474 3 5 79 3467 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3467 e 3 5 79 3467 5475 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5469 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3469 5469 3 5 79 3469 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3469 e 3 5 79 3469 5470 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5416 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3491 5416 3 5 79 3491 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3491 e 3 5 79 3491 5417 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5396 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3499 5396 3 5 79 3499 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3499 e 3 5 79 3499 5397 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5368 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3511 5368 3 5 79 3511 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3511 e 3 5 79 3511 5369 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5354 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3517 5354 3 5 79 3517 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3517 e 3 5 79 3517 5355 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5331 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3527 5331 3 5 79 3527 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3527 e 3 5 79 3527 5332 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5327 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3529 5327 3 5 79 3529 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3529 e 3 5 79 3529 5328 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5318 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3533 5318 3 5 79 3533 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3533 e 3 5 79 3533 5319 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5304 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3539 5304 3 5 79 3539 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3539 e 3 5 79 3539 5305 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5300 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3541 5300 3 5 79 3541 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3541 e 3 5 79 3541 5301 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5286 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3547 5286 3 5 79 3547 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3547 e 3 5 79 3547 5287 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5264 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3557 5264 3 5 79 3557 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3557 e 3 5 79 3557 5265 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t13 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (ea : a = 3) (eb : b = 5) (ec : c = 79) (hlo : 3559 ≤ d) (h : d < 3719) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P3559_3719 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 5260 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3559 5260 3 5 79 3559 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3559 e 3 5 79 3559 5261 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5234 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3571 5234 3 5 79 3571 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3571 e 3 5 79 3571 5235 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5212 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3581 5212 3 5 79 3581 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3581 e 3 5 79 3581 5213 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5208 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3583 5208 3 5 79 3583 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3583 e 3 5 79 3583 5209 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5187 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3593 5187 3 5 79 3593 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3593 e 3 5 79 3593 5188 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5158 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3607 5158 3 5 79 3607 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3607 e 3 5 79 3607 5159 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5146 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3613 5146 3 5 79 3613 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3613 e 3 5 79 3613 5147 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5138 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3617 5138 3 5 79 3617 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3617 e 3 5 79 3617 5139 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5126 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3623 5126 3 5 79 3623 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3623 e 3 5 79 3623 5127 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5110 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3631 5110 3 5 79 3631 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3631 e 3 5 79 3631 5111 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5098 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3637 5098 3 5 79 3637 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3637 e 3 5 79 3637 5099 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5086 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3643 5086 3 5 79 3643 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3643 e 3 5 79 3643 5087 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5056 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3659 5056 3 5 79 3659 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3659 e 3 5 79 3659 5057 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5033 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3671 5033 3 5 79 3671 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3671 e 3 5 79 3671 5034 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5029 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3673 5029 3 5 79 3673 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3673 e 3 5 79 3673 5030 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5022 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3677 5022 3 5 79 3677 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3677 e 3 5 79 3677 5023 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4996 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3691 4996 3 5 79 3691 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3691 e 3 5 79 3691 4997 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4985 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3697 4985 3 5 79 3697 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3697 e 3 5 79 3697 4986 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4977 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3701 4977 3 5 79 3701 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3701 e 3 5 79 3701 4978 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4963 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3709 4963 3 5 79 3709 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3709 e 3 5 79 3709 4964 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t14 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (ea : a = 3) (eb : b = 5) (ec : c = 79) (hlo : 3719 ≤ d) (h : d < 3889) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P3719_3889 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 4945 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3719 4945 3 5 79 3719 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3719 e 3 5 79 3719 4946 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4931 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3727 4931 3 5 79 3727 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3727 e 3 5 79 3727 4932 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4921 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3733 4921 3 5 79 3733 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3733 e 3 5 79 3733 4922 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4910 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3739 4910 3 5 79 3739 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3739 e 3 5 79 3739 4911 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4873 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3761 4873 3 5 79 3761 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3761 e 3 5 79 3761 4874 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4863 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3767 4863 3 5 79 3767 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3767 e 3 5 79 3767 4864 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4860 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3769 4860 3 5 79 3769 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3769 e 3 5 79 3769 4861 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4843 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3779 4843 3 5 79 3779 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3779 e 3 5 79 3779 4844 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4820 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3793 4820 3 5 79 3793 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3793 e 3 5 79 3793 4821 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4814 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3797 4814 3 5 79 3797 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3797 e 3 5 79 3797 4815 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4804 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3803 4804 3 5 79 3803 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3803 e 3 5 79 3803 4805 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4776 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3821 4776 3 5 79 3821 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3821 e 3 5 79 3821 4777 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4773 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3823 4773 3 5 79 3823 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3823 e 3 5 79 3823 4774 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4757 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3833 4757 3 5 79 3833 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3833 e 3 5 79 3833 4758 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4736 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3847 4736 3 5 79 3847 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3847 e 3 5 79 3847 4737 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4730 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3851 4730 3 5 79 3851 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3851 e 3 5 79 3851 4731 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4727 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3853 4727 3 5 79 3853 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3853 e 3 5 79 3853 4728 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4712 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3863 4712 3 5 79 3863 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3863 e 3 5 79 3863 4713 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4691 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3877 4691 3 5 79 3877 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3877 e 3 5 79 3877 4692 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4685 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3881 4685 3 5 79 3881 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3881 e 3 5 79 3881 4686 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t15 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (ea : a = 3) (eb : b = 5) (ec : c = 79) (hlo : 3889 ≤ d) (h : d < 4051) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P3889_4051 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 4674 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3889 4674 3 5 79 3889 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3889 e 3 5 79 3889 4675 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4648 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3907 4648 3 5 79 3907 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3907 e 3 5 79 3907 4649 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4642 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3911 4642 3 5 79 3911 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3911 e 3 5 79 3911 4643 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4634 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3917 4634 3 5 79 3917 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3917 e 3 5 79 3917 4635 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4631 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3919 4631 3 5 79 3919 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3919 e 3 5 79 3919 4632 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4625 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3923 4625 3 5 79 3923 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3923 e 3 5 79 3923 4626 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4617 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3929 4617 3 5 79 3929 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3929 e 3 5 79 3929 4618 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4614 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3931 4614 3 5 79 3931 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3931 e 3 5 79 3931 4615 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4598 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3943 4598 3 5 79 3943 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3943 e 3 5 79 3943 4599 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4592 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3947 4592 3 5 79 3947 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3947 e 3 5 79 3947 4593 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4566 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3967 4566 3 5 79 3967 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3967 e 3 5 79 3967 4567 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4537 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 3989 4537 3 5 79 3989 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 3989 e 3 5 79 3989 4538 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4521 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4001 4521 3 5 79 4001 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4001 e 3 5 79 4001 4522 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4519 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4003 4519 3 5 79 4003 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4003 e 3 5 79 4003 4520 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4514 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4007 4514 3 5 79 4007 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4007 e 3 5 79 4007 4515 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4506 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4013 4506 3 5 79 4013 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4013 e 3 5 79 4013 4507 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4499 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4019 4499 3 5 79 4019 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4019 e 3 5 79 4019 4500 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4496 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4021 4496 3 5 79 4021 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4021 e 3 5 79 4021 4497 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4489 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4027 4489 3 5 79 4027 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4027 e 3 5 79 4027 4490 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4462 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4049 4462 3 5 79 4049 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4049 e 3 5 79 4049 4463 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t16 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (ea : a = 3) (eb : b = 5) (ec : c = 79) (hlo : 4051 ≤ d) (h : d < 4229) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P4051_4229 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 4459 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4051 4459 3 5 79 4051 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4051 e 3 5 79 4051 4460 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4452 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4057 4452 3 5 79 4057 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4057 e 3 5 79 4057 4453 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4433 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4073 4433 3 5 79 4073 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4073 e 3 5 79 4073 4434 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4426 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4079 4426 3 5 79 4079 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4079 e 3 5 79 4079 4427 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4412 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4091 4412 3 5 79 4091 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4091 e 3 5 79 4091 4413 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4409 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4093 4409 3 5 79 4093 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4093 e 3 5 79 4093 4410 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4403 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4099 4403 3 5 79 4099 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4099 e 3 5 79 4099 4404 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4389 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4111 4389 3 5 79 4111 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4111 e 3 5 79 4111 4390 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4371 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4127 4371 3 5 79 4127 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4127 e 3 5 79 4127 4372 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4368 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4129 4368 3 5 79 4129 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4129 e 3 5 79 4129 4369 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4364 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4133 4364 3 5 79 4133 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4133 e 3 5 79 4133 4365 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4357 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4139 4357 3 5 79 4139 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4139 e 3 5 79 4139 4358 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4342 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4153 4342 3 5 79 4153 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4153 e 3 5 79 4153 4343 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4337 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4157 4337 3 5 79 4157 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4157 e 3 5 79 4157 4338 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4335 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4159 4335 3 5 79 4159 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4159 e 3 5 79 4159 4336 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4316 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4177 4316 3 5 79 4177 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4177 e 3 5 79 4177 4317 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4291 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4201 4291 3 5 79 4201 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4201 e 3 5 79 4201 4292 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4280 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4211 4280 3 5 79 4211 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4211 e 3 5 79 4211 4281 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4274 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4217 4274 3 5 79 4217 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4217 e 3 5 79 4217 4275 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4272 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4219 4272 3 5 79 4219 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4219 e 3 5 79 4219 4273 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t17 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (ea : a = 3) (eb : b = 5) (ec : c = 79) (hlo : 4229 ≤ d) (h : d < 4245) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P4229_4245 d hd hlo h with rfl | rfl | rfl | rfl
  · rcases le_or_gt e 4262 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4229 4262 3 5 79 4229 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4229 e 3 5 79 4229 4263 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4260 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4231 4260 3 5 79 4231 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4231 e 3 5 79 4231 4261 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4250 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4241 4250 3 5 79 4241 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4241 e 3 5 79 4241 4251 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4248 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 79 4243 4248 3 5 79 4243 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 4243 e 3 5 79 4243 4249 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem c35 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (h3 : a = 3) (h5 : b = 5) (hs : c = 79) :
    F a b c d e ≠ 1 := by
  subst h3 h5 hs
  rcases le_or_gt 4245 d with h | h
  · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 d e 3 5 79 4245 4247 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
  · rcases lt_or_ge d 661 with hq | hq
    · exact t1 3 5 79 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde rfl rfl rfl (by omega) (by omega)
    rcases lt_or_ge d 1361 with hq | hq
    · exact t2 3 5 79 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde rfl rfl rfl (by omega) (by omega)
    rcases lt_or_ge d 2083 with hq | hq
    · exact t3 3 5 79 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde rfl rfl rfl (by omega) (by omega)
    rcases lt_or_ge d 2281 with hq | hq
    · exact t4 3 5 79 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde rfl rfl rfl (by omega) (by omega)
    rcases lt_or_ge d 2417 with hq | hq
    · exact t5 3 5 79 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde rfl rfl rfl (by omega) (by omega)
    rcases lt_or_ge d 2609 with hq | hq
    · exact t6 3 5 79 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde rfl rfl rfl (by omega) (by omega)
    rcases lt_or_ge d 2731 with hq | hq
    · exact t7 3 5 79 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde rfl rfl rfl (by omega) (by omega)
    rcases lt_or_ge d 2897 with hq | hq
    · exact t8 3 5 79 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde rfl rfl rfl (by omega) (by omega)
    rcases lt_or_ge d 3067 with hq | hq
    · exact t9 3 5 79 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde rfl rfl rfl (by omega) (by omega)
    rcases lt_or_ge d 3253 with hq | hq
    · exact t10 3 5 79 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde rfl rfl rfl (by omega) (by omega)
    rcases lt_or_ge d 3407 with hq | hq
    · exact t11 3 5 79 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde rfl rfl rfl (by omega) (by omega)
    rcases lt_or_ge d 3559 with hq | hq
    · exact t12 3 5 79 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde rfl rfl rfl (by omega) (by omega)
    rcases lt_or_ge d 3719 with hq | hq
    · exact t13 3 5 79 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde rfl rfl rfl (by omega) (by omega)
    rcases lt_or_ge d 3889 with hq | hq
    · exact t14 3 5 79 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde rfl rfl rfl (by omega) (by omega)
    rcases lt_or_ge d 4051 with hq | hq
    · exact t15 3 5 79 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde rfl rfl rfl (by omega) (by omega)
    rcases lt_or_ge d 4229 with hq | hq
    · exact t16 3 5 79 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde rfl rfl rfl (by omega) (by omega)
    exact t17 3 5 79 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde rfl rfl rfl (by omega) (by omega)

theorem not_int_of_five_odd_primes (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (td : 2 < d) (te : 2 < e) (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nae : a ≠ e) (nbc : b ≠ c) (nbd : b ≠ d) (nbe : b ≠ e) (ncd : c ≠ d) (nce : c ≠ e) (nde : d ≠ e) (kb : a < b) (kc : b < c) (kd : c < d) (ke : d < e) (h3 : a = 3) (h5 : b = 5) (hs : c = 79) (z : ℤ) :
    ∑ d ∈ ((a * b * c * d * e : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq a b c d e ha hb hc hd he ta tb tc td te nab nac nad nae nbc nbd nbe ncd nce nde] at hz
  have ma : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two (by omega))
  have mb : b % 2 = 1 := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
  have mc : c % 2 = 1 := Nat.odd_iff.mp (hc.odd_of_ne_two (by omega))
  have md : d % 2 = 1 := Nat.odd_iff.mp (hd.odd_of_ne_two (by omega))
  have me : e % 2 = 1 := Nat.odd_iff.mp (he.odd_of_ne_two (by omega))
  have h0 : 0 < F a b c d e := by
    unfold F
    positivity
  have h2' : F a b c d e < 2 :=
    lt_of_le_of_lt (anti a b c d e 3 5 7 9 11 (by omega) (by omega) (by omega) (by omega) (by omega)) (by norm_num [F])
  have hne1 := c35 a b c d e ha hb hc hd he ma (by omega) mb kb nab mc kc nac nbc md kd nad nbd ncd me ke nae nbe nce nde h3 h5 hs
  rw [hz] at h0 h2' hne1
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 2 := by exact_mod_cast h2'
  have e1 : z ≠ 1 := by
    rintro rfl
    exact hne1 (by norm_num)
  omega

end OMA315770F12sH1

theorem OMA.solution : OMA.R_mo_315770_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro c d e hc hd he kc kd ke hs z
  exact OMA315770F12sH1.not_int_of_five_odd_primes 3 5 c d e Nat.prime_three Nat.prime_five hc hd he (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by norm_num) kc kd ke rfl rfl hs z
