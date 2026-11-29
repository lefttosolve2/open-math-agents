import OMAReductions.R_mo_315770_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Proof of step mo-315770.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2 (MathOverflow 315770): n = 3 * 5 * c * d * e with primes
-- 5 < c < d < e and c ≠ 79. The divisor sum is F 3 5 c d e (32 explicit terms), antitone in each prime, with
-- 0 < F < 2; a case tree over c, d, e (exact thresholds by rational arithmetic, rechecked by norm_num; prime ranges by
-- decide +kernel) shows F is never 1.

namespace OMA315770F12sH2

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
theorem P174_276 (v : ℕ) (hv : v.Prime) (h1 : 174 ≤ v) (h2 : v < 276) : v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 ∨ v = 263 ∨ v = 269 ∨ v = 271 := by
  have key : ∀ w, 174 ≤ w → w < 276 → (∃ m, m < 17 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 ∨ w = 263 ∨ w = 269 ∨ w = 271 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P180_269 (v : ℕ) (hv : v.Prime) (h1 : 180 ≤ v) (h2 : v < 269) : v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 ∨ v = 263 := by
  have key : ∀ w, 180 ≤ w → w < 269 → (∃ m, m < 17 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 ∨ w = 263 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P182_267 (v : ℕ) (hv : v.Prime) (h1 : 182 ≤ v) (h2 : v < 267) : v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 ∨ v = 263 := by
  have key : ∀ w, 182 ≤ w → w < 267 → (∃ m, m < 17 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 ∨ w = 263 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P192_257 (v : ℕ) (hv : v.Prime) (h1 : 192 ≤ v) (h2 : v < 257) : v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 := by
  have key : ∀ w, 192 ≤ w → w < 257 → (∃ m, m < 17 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P194_255 (v : ℕ) (hv : v.Prime) (h1 : 194 ≤ v) (h2 : v < 255) : v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 := by
  have key : ∀ w, 194 ≤ w → w < 255 → (∃ m, m < 16 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P198_252 (v : ℕ) (hv : v.Prime) (h1 : 198 ≤ v) (h2 : v < 252) : v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 := by
  have key : ∀ w, 198 ≤ w → w < 252 → (∃ m, m < 16 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P200_250 (v : ℕ) (hv : v.Prime) (h1 : 200 ≤ v) (h2 : v < 250) : v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 := by
  have key : ∀ w, 200 ≤ w → w < 250 → (∃ m, m < 16 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P212_241 (v : ℕ) (hv : v.Prime) (h1 : 212 ≤ v) (h2 : v < 241) : v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 := by
  have key : ∀ w, 212 ≤ w → w < 241 → (∃ m, m < 16 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P224_234 (v : ℕ) (hv : v.Prime) (h1 : 224 ≤ v) (h2 : v < 234) : v = 227 ∨ v = 229 ∨ v = 233 := by
  have key : ∀ w, 224 ≤ w → w < 234 → (∃ m, m < 16 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 227 ∨ w = 229 ∨ w = 233 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P228_232 (v : ℕ) (hv : v.Prime) (h1 : 228 ≤ v) (h2 : v < 232) : v = 229 := by
  have key : ∀ w, 228 ≤ w → w < 232 → (∃ m, m < 16 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 229 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P6_103 (v : ℕ) (hv : v.Prime) (h1 : 6 ≤ v) (h2 : v < 103) : v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 ∨ v = 71 ∨ v = 73 ∨ v = 79 ∨ v = 83 ∨ v = 89 ∨ v = 97 ∨ v = 101 := by
  have key : ∀ w, 6 ≤ w → w < 103 → (∃ m, m < 11 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 7 ∨ w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 ∨ w = 71 ∨ w = 73 ∨ w = 79 ∨ w = 83 ∨ w = 89 ∨ w = 97 ∨ w = 101 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P84_641 (v : ℕ) (hv : v.Prime) (h1 : 84 ≤ v) (h2 : v < 641) : v = 89 ∨ v = 97 ∨ v = 101 ∨ v = 103 ∨ v = 107 ∨ v = 109 ∨ v = 113 ∨ v = 127 ∨ v = 131 ∨ v = 137 ∨ v = 139 ∨ v = 149 ∨ v = 151 ∨ v = 157 ∨ v = 163 ∨ v = 167 ∨ v = 173 ∨ v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 ∨ v = 263 ∨ v = 269 ∨ v = 271 ∨ v = 277 ∨ v = 281 ∨ v = 283 ∨ v = 293 ∨ v = 307 ∨ v = 311 ∨ v = 313 ∨ v = 317 ∨ v = 331 ∨ v = 337 ∨ v = 347 ∨ v = 349 ∨ v = 353 ∨ v = 359 ∨ v = 367 ∨ v = 373 ∨ v = 379 ∨ v = 383 ∨ v = 389 ∨ v = 397 ∨ v = 401 ∨ v = 409 ∨ v = 419 ∨ v = 421 ∨ v = 431 ∨ v = 433 ∨ v = 439 ∨ v = 443 ∨ v = 449 ∨ v = 457 ∨ v = 461 ∨ v = 463 ∨ v = 467 ∨ v = 479 ∨ v = 487 ∨ v = 491 ∨ v = 499 ∨ v = 503 ∨ v = 509 ∨ v = 521 ∨ v = 523 ∨ v = 541 ∨ v = 547 ∨ v = 557 ∨ v = 563 ∨ v = 569 ∨ v = 571 ∨ v = 577 ∨ v = 587 ∨ v = 593 ∨ v = 599 ∨ v = 601 ∨ v = 607 ∨ v = 613 ∨ v = 617 ∨ v = 619 ∨ v = 631 := by
  have key : ∀ w, 84 ≤ w → w < 641 → (∃ m, m < 26 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 89 ∨ w = 97 ∨ w = 101 ∨ w = 103 ∨ w = 107 ∨ w = 109 ∨ w = 113 ∨ w = 127 ∨ w = 131 ∨ w = 137 ∨ w = 139 ∨ w = 149 ∨ w = 151 ∨ w = 157 ∨ w = 163 ∨ w = 167 ∨ w = 173 ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 ∨ w = 263 ∨ w = 269 ∨ w = 271 ∨ w = 277 ∨ w = 281 ∨ w = 283 ∨ w = 293 ∨ w = 307 ∨ w = 311 ∨ w = 313 ∨ w = 317 ∨ w = 331 ∨ w = 337 ∨ w = 347 ∨ w = 349 ∨ w = 353 ∨ w = 359 ∨ w = 367 ∨ w = 373 ∨ w = 379 ∨ w = 383 ∨ w = 389 ∨ w = 397 ∨ w = 401 ∨ w = 409 ∨ w = 419 ∨ w = 421 ∨ w = 431 ∨ w = 433 ∨ w = 439 ∨ w = 443 ∨ w = 449 ∨ w = 457 ∨ w = 461 ∨ w = 463 ∨ w = 467 ∨ w = 479 ∨ w = 487 ∨ w = 491 ∨ w = 499 ∨ w = 503 ∨ w = 509 ∨ w = 521 ∨ w = 523 ∨ w = 541 ∨ w = 547 ∨ w = 557 ∨ w = 563 ∨ w = 569 ∨ w = 571 ∨ w = 577 ∨ w = 587 ∨ w = 593 ∨ w = 599 ∨ w = 601 ∨ w = 607 ∨ w = 613 ∨ w = 617 ∨ w = 619 ∨ w = 631 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P90_563 (v : ℕ) (hv : v.Prime) (h1 : 90 ≤ v) (h2 : v < 563) : v = 97 ∨ v = 101 ∨ v = 103 ∨ v = 107 ∨ v = 109 ∨ v = 113 ∨ v = 127 ∨ v = 131 ∨ v = 137 ∨ v = 139 ∨ v = 149 ∨ v = 151 ∨ v = 157 ∨ v = 163 ∨ v = 167 ∨ v = 173 ∨ v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 ∨ v = 263 ∨ v = 269 ∨ v = 271 ∨ v = 277 ∨ v = 281 ∨ v = 283 ∨ v = 293 ∨ v = 307 ∨ v = 311 ∨ v = 313 ∨ v = 317 ∨ v = 331 ∨ v = 337 ∨ v = 347 ∨ v = 349 ∨ v = 353 ∨ v = 359 ∨ v = 367 ∨ v = 373 ∨ v = 379 ∨ v = 383 ∨ v = 389 ∨ v = 397 ∨ v = 401 ∨ v = 409 ∨ v = 419 ∨ v = 421 ∨ v = 431 ∨ v = 433 ∨ v = 439 ∨ v = 443 ∨ v = 449 ∨ v = 457 ∨ v = 461 ∨ v = 463 ∨ v = 467 ∨ v = 479 ∨ v = 487 ∨ v = 491 ∨ v = 499 ∨ v = 503 ∨ v = 509 ∨ v = 521 ∨ v = 523 ∨ v = 541 ∨ v = 547 ∨ v = 557 := by
  have key : ∀ w, 90 ≤ w → w < 563 → (∃ m, m < 24 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 97 ∨ w = 101 ∨ w = 103 ∨ w = 107 ∨ w = 109 ∨ w = 113 ∨ w = 127 ∨ w = 131 ∨ w = 137 ∨ w = 139 ∨ w = 149 ∨ w = 151 ∨ w = 157 ∨ w = 163 ∨ w = 167 ∨ w = 173 ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 ∨ w = 263 ∨ w = 269 ∨ w = 271 ∨ w = 277 ∨ w = 281 ∨ w = 283 ∨ w = 293 ∨ w = 307 ∨ w = 311 ∨ w = 313 ∨ w = 317 ∨ w = 331 ∨ w = 337 ∨ w = 347 ∨ w = 349 ∨ w = 353 ∨ w = 359 ∨ w = 367 ∨ w = 373 ∨ w = 379 ∨ w = 383 ∨ w = 389 ∨ w = 397 ∨ w = 401 ∨ w = 409 ∨ w = 419 ∨ w = 421 ∨ w = 431 ∨ w = 433 ∨ w = 439 ∨ w = 443 ∨ w = 449 ∨ w = 457 ∨ w = 461 ∨ w = 463 ∨ w = 467 ∨ w = 479 ∨ w = 487 ∨ w = 491 ∨ w = 499 ∨ w = 503 ∨ w = 509 ∨ w = 521 ∨ w = 523 ∨ w = 541 ∨ w = 547 ∨ w = 557 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P98_421 (v : ℕ) (hv : v.Prime) (h1 : 98 ≤ v) (h2 : v < 421) : v = 101 ∨ v = 103 ∨ v = 107 ∨ v = 109 ∨ v = 113 ∨ v = 127 ∨ v = 131 ∨ v = 137 ∨ v = 139 ∨ v = 149 ∨ v = 151 ∨ v = 157 ∨ v = 163 ∨ v = 167 ∨ v = 173 ∨ v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 ∨ v = 263 ∨ v = 269 ∨ v = 271 ∨ v = 277 ∨ v = 281 ∨ v = 283 ∨ v = 293 ∨ v = 307 ∨ v = 311 ∨ v = 313 ∨ v = 317 ∨ v = 331 ∨ v = 337 ∨ v = 347 ∨ v = 349 ∨ v = 353 ∨ v = 359 ∨ v = 367 ∨ v = 373 ∨ v = 379 ∨ v = 383 ∨ v = 389 ∨ v = 397 ∨ v = 401 ∨ v = 409 ∨ v = 419 := by
  have key : ∀ w, 98 ≤ w → w < 421 → (∃ m, m < 21 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 101 ∨ w = 103 ∨ w = 107 ∨ w = 109 ∨ w = 113 ∨ w = 127 ∨ w = 131 ∨ w = 137 ∨ w = 139 ∨ w = 149 ∨ w = 151 ∨ w = 157 ∨ w = 163 ∨ w = 167 ∨ w = 173 ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 ∨ w = 263 ∨ w = 269 ∨ w = 271 ∨ w = 277 ∨ w = 281 ∨ w = 283 ∨ w = 293 ∨ w = 307 ∨ w = 311 ∨ w = 313 ∨ w = 317 ∨ w = 331 ∨ w = 337 ∨ w = 347 ∨ w = 349 ∨ w = 353 ∨ w = 359 ∨ w = 367 ∨ w = 373 ∨ w = 379 ∨ w = 383 ∨ w = 389 ∨ w = 397 ∨ w = 401 ∨ w = 409 ∨ w = 419 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P102_389 (v : ℕ) (hv : v.Prime) (h1 : 102 ≤ v) (h2 : v < 389) : v = 103 ∨ v = 107 ∨ v = 109 ∨ v = 113 ∨ v = 127 ∨ v = 131 ∨ v = 137 ∨ v = 139 ∨ v = 149 ∨ v = 151 ∨ v = 157 ∨ v = 163 ∨ v = 167 ∨ v = 173 ∨ v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 ∨ v = 263 ∨ v = 269 ∨ v = 271 ∨ v = 277 ∨ v = 281 ∨ v = 283 ∨ v = 293 ∨ v = 307 ∨ v = 311 ∨ v = 313 ∨ v = 317 ∨ v = 331 ∨ v = 337 ∨ v = 347 ∨ v = 349 ∨ v = 353 ∨ v = 359 ∨ v = 367 ∨ v = 373 ∨ v = 379 ∨ v = 383 := by
  have key : ∀ w, 102 ≤ w → w < 389 → (∃ m, m < 20 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 103 ∨ w = 107 ∨ w = 109 ∨ w = 113 ∨ w = 127 ∨ w = 131 ∨ w = 137 ∨ w = 139 ∨ w = 149 ∨ w = 151 ∨ w = 157 ∨ w = 163 ∨ w = 167 ∨ w = 173 ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 ∨ w = 263 ∨ w = 269 ∨ w = 271 ∨ w = 277 ∨ w = 281 ∨ w = 283 ∨ w = 293 ∨ w = 307 ∨ w = 311 ∨ w = 313 ∨ w = 317 ∨ w = 331 ∨ w = 337 ∨ w = 347 ∨ w = 349 ∨ w = 353 ∨ w = 359 ∨ w = 367 ∨ w = 373 ∨ w = 379 ∨ w = 383 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P103_157 (v : ℕ) (hv : v.Prime) (h1 : 103 ≤ v) (h2 : v < 157) : v = 103 ∨ v = 107 ∨ v = 109 ∨ v = 113 ∨ v = 127 ∨ v = 131 ∨ v = 137 ∨ v = 139 ∨ v = 149 ∨ v = 151 := by
  have key : ∀ w, 103 ≤ w → w < 157 → (∃ m, m < 13 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 103 ∨ w = 107 ∨ w = 109 ∨ w = 113 ∨ w = 127 ∨ w = 131 ∨ w = 137 ∨ w = 139 ∨ w = 149 ∨ w = 151 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P104_379 (v : ℕ) (hv : v.Prime) (h1 : 104 ≤ v) (h2 : v < 379) : v = 107 ∨ v = 109 ∨ v = 113 ∨ v = 127 ∨ v = 131 ∨ v = 137 ∨ v = 139 ∨ v = 149 ∨ v = 151 ∨ v = 157 ∨ v = 163 ∨ v = 167 ∨ v = 173 ∨ v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 ∨ v = 263 ∨ v = 269 ∨ v = 271 ∨ v = 277 ∨ v = 281 ∨ v = 283 ∨ v = 293 ∨ v = 307 ∨ v = 311 ∨ v = 313 ∨ v = 317 ∨ v = 331 ∨ v = 337 ∨ v = 347 ∨ v = 349 ∨ v = 353 ∨ v = 359 ∨ v = 367 ∨ v = 373 := by
  have key : ∀ w, 104 ≤ w → w < 379 → (∃ m, m < 20 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 107 ∨ w = 109 ∨ w = 113 ∨ w = 127 ∨ w = 131 ∨ w = 137 ∨ w = 139 ∨ w = 149 ∨ w = 151 ∨ w = 157 ∨ w = 163 ∨ w = 167 ∨ w = 173 ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 ∨ w = 263 ∨ w = 269 ∨ w = 271 ∨ w = 277 ∨ w = 281 ∨ w = 283 ∨ w = 293 ∨ w = 307 ∨ w = 311 ∨ w = 313 ∨ w = 317 ∨ w = 331 ∨ w = 337 ∨ w = 347 ∨ w = 349 ∨ w = 353 ∨ w = 359 ∨ w = 367 ∨ w = 373 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P108_353 (v : ℕ) (hv : v.Prime) (h1 : 108 ≤ v) (h2 : v < 353) : v = 109 ∨ v = 113 ∨ v = 127 ∨ v = 131 ∨ v = 137 ∨ v = 139 ∨ v = 149 ∨ v = 151 ∨ v = 157 ∨ v = 163 ∨ v = 167 ∨ v = 173 ∨ v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 ∨ v = 263 ∨ v = 269 ∨ v = 271 ∨ v = 277 ∨ v = 281 ∨ v = 283 ∨ v = 293 ∨ v = 307 ∨ v = 311 ∨ v = 313 ∨ v = 317 ∨ v = 331 ∨ v = 337 ∨ v = 347 ∨ v = 349 := by
  have key : ∀ w, 108 ≤ w → w < 353 → (∃ m, m < 19 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 109 ∨ w = 113 ∨ w = 127 ∨ w = 131 ∨ w = 137 ∨ w = 139 ∨ w = 149 ∨ w = 151 ∨ w = 157 ∨ w = 163 ∨ w = 167 ∨ w = 173 ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 ∨ w = 263 ∨ w = 269 ∨ w = 271 ∨ w = 277 ∨ w = 281 ∨ w = 283 ∨ w = 293 ∨ w = 307 ∨ w = 311 ∨ w = 313 ∨ w = 317 ∨ w = 331 ∨ w = 337 ∨ w = 347 ∨ w = 349 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P110_349 (v : ℕ) (hv : v.Prime) (h1 : 110 ≤ v) (h2 : v < 349) : v = 113 ∨ v = 127 ∨ v = 131 ∨ v = 137 ∨ v = 139 ∨ v = 149 ∨ v = 151 ∨ v = 157 ∨ v = 163 ∨ v = 167 ∨ v = 173 ∨ v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 ∨ v = 263 ∨ v = 269 ∨ v = 271 ∨ v = 277 ∨ v = 281 ∨ v = 283 ∨ v = 293 ∨ v = 307 ∨ v = 311 ∨ v = 313 ∨ v = 317 ∨ v = 331 ∨ v = 337 ∨ v = 347 := by
  have key : ∀ w, 110 ≤ w → w < 349 → (∃ m, m < 19 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 113 ∨ w = 127 ∨ w = 131 ∨ w = 137 ∨ w = 139 ∨ w = 149 ∨ w = 151 ∨ w = 157 ∨ w = 163 ∨ w = 167 ∨ w = 173 ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 ∨ w = 263 ∨ w = 269 ∨ w = 271 ∨ w = 277 ∨ w = 281 ∨ w = 283 ∨ w = 293 ∨ w = 307 ∨ w = 311 ∨ w = 313 ∨ w = 317 ∨ w = 331 ∨ w = 337 ∨ w = 347 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P114_331 (v : ℕ) (hv : v.Prime) (h1 : 114 ≤ v) (h2 : v < 331) : v = 127 ∨ v = 131 ∨ v = 137 ∨ v = 139 ∨ v = 149 ∨ v = 151 ∨ v = 157 ∨ v = 163 ∨ v = 167 ∨ v = 173 ∨ v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 ∨ v = 263 ∨ v = 269 ∨ v = 271 ∨ v = 277 ∨ v = 281 ∨ v = 283 ∨ v = 293 ∨ v = 307 ∨ v = 311 ∨ v = 313 ∨ v = 317 := by
  have key : ∀ w, 114 ≤ w → w < 331 → (∃ m, m < 19 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 127 ∨ w = 131 ∨ w = 137 ∨ w = 139 ∨ w = 149 ∨ w = 151 ∨ w = 157 ∨ w = 163 ∨ w = 167 ∨ w = 173 ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 ∨ w = 263 ∨ w = 269 ∨ w = 271 ∨ w = 277 ∨ w = 281 ∨ w = 283 ∨ w = 293 ∨ w = 307 ∨ w = 311 ∨ w = 313 ∨ w = 317 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P128_283 (v : ℕ) (hv : v.Prime) (h1 : 128 ≤ v) (h2 : v < 283) : v = 131 ∨ v = 137 ∨ v = 139 ∨ v = 149 ∨ v = 151 ∨ v = 157 ∨ v = 163 ∨ v = 167 ∨ v = 173 ∨ v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 ∨ v = 263 ∨ v = 269 ∨ v = 271 ∨ v = 277 ∨ v = 281 := by
  have key : ∀ w, 128 ≤ w → w < 283 → (∃ m, m < 17 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 131 ∨ w = 137 ∨ w = 139 ∨ w = 149 ∨ w = 151 ∨ w = 157 ∨ w = 163 ∨ w = 167 ∨ w = 173 ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 ∨ w = 263 ∨ w = 269 ∨ w = 271 ∨ w = 277 ∨ w = 281 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P132_281 (v : ℕ) (hv : v.Prime) (h1 : 132 ≤ v) (h2 : v < 281) : v = 137 ∨ v = 139 ∨ v = 149 ∨ v = 151 ∨ v = 157 ∨ v = 163 ∨ v = 167 ∨ v = 173 ∨ v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 ∨ v = 263 ∨ v = 269 ∨ v = 271 ∨ v = 277 := by
  have key : ∀ w, 132 ≤ w → w < 281 → (∃ m, m < 17 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 137 ∨ w = 139 ∨ w = 149 ∨ w = 151 ∨ w = 157 ∨ w = 163 ∨ w = 167 ∨ w = 173 ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 ∨ w = 263 ∨ w = 269 ∨ w = 271 ∨ w = 277 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P138_277 (v : ℕ) (hv : v.Prime) (h1 : 138 ≤ v) (h2 : v < 277) : v = 139 ∨ v = 149 ∨ v = 151 ∨ v = 157 ∨ v = 163 ∨ v = 167 ∨ v = 173 ∨ v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 ∨ v = 263 ∨ v = 269 ∨ v = 271 := by
  have key : ∀ w, 138 ≤ w → w < 277 → (∃ m, m < 17 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 139 ∨ w = 149 ∨ w = 151 ∨ w = 157 ∨ w = 163 ∨ w = 167 ∨ w = 173 ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 ∨ w = 263 ∨ w = 269 ∨ w = 271 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P140_271 (v : ℕ) (hv : v.Prime) (h1 : 140 ≤ v) (h2 : v < 271) : v = 149 ∨ v = 151 ∨ v = 157 ∨ v = 163 ∨ v = 167 ∨ v = 173 ∨ v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 ∨ v = 263 ∨ v = 269 := by
  have key : ∀ w, 140 ≤ w → w < 271 → (∃ m, m < 17 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 149 ∨ w = 151 ∨ w = 157 ∨ w = 163 ∨ w = 167 ∨ w = 173 ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 ∨ w = 263 ∨ w = 269 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P150_269 (v : ℕ) (hv : v.Prime) (h1 : 150 ≤ v) (h2 : v < 269) : v = 151 ∨ v = 157 ∨ v = 163 ∨ v = 167 ∨ v = 173 ∨ v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 ∨ v = 263 := by
  have key : ∀ w, 150 ≤ w → w < 269 → (∃ m, m < 17 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 151 ∨ w = 157 ∨ w = 163 ∨ w = 167 ∨ w = 173 ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 ∨ w = 263 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P152_263 (v : ℕ) (hv : v.Prime) (h1 : 152 ≤ v) (h2 : v < 263) : v = 157 ∨ v = 163 ∨ v = 167 ∨ v = 173 ∨ v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 := by
  have key : ∀ w, 152 ≤ w → w < 263 → (∃ m, m < 17 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 157 ∨ w = 163 ∨ w = 167 ∨ w = 173 ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P157_173 (v : ℕ) (hv : v.Prime) (h1 : 157 ≤ v) (h2 : v < 173) : v = 157 ∨ v = 163 ∨ v = 167 := by
  have key : ∀ w, 157 ≤ w → w < 173 → (∃ m, m < 14 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 157 ∨ w = 163 ∨ w = 167 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P158_269 (v : ℕ) (hv : v.Prime) (h1 : 158 ≤ v) (h2 : v < 269) : v = 163 ∨ v = 167 ∨ v = 173 ∨ v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 ∨ v = 263 := by
  have key : ∀ w, 158 ≤ w → w < 269 → (∃ m, m < 17 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 163 ∨ w = 167 ∨ w = 173 ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 ∨ w = 263 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P164_271 (v : ℕ) (hv : v.Prime) (h1 : 164 ≤ v) (h2 : v < 271) : v = 167 ∨ v = 173 ∨ v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 ∨ v = 263 ∨ v = 269 := by
  have key : ∀ w, 164 ≤ w → w < 271 → (∃ m, m < 17 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 167 ∨ w = 173 ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 ∨ w = 263 ∨ w = 269 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P168_277 (v : ℕ) (hv : v.Prime) (h1 : 168 ≤ v) (h2 : v < 277) : v = 173 ∨ v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 ∨ v = 263 ∨ v = 269 ∨ v = 271 := by
  have key : ∀ w, 168 ≤ w → w < 277 → (∃ m, m < 17 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 173 ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 ∨ w = 263 ∨ w = 269 ∨ w = 271 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P173_179 (v : ℕ) (hv : v.Prime) (h1 : 173 ≤ v) (h2 : v < 179) : v = 173 := by
  have key : ∀ w, 173 ≤ w → w < 179 → (∃ m, m < 14 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 173 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P179_181 (v : ℕ) (hv : v.Prime) (h1 : 179 ≤ v) (h2 : v < 181) : v = 179 := by
  have key : ∀ w, 179 ≤ w → w < 181 → (∃ m, m < 14 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 179 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P181_191 (v : ℕ) (hv : v.Prime) (h1 : 181 ≤ v) (h2 : v < 191) : v = 181 := by
  have key : ∀ w, 181 ≤ w → w < 191 → (∃ m, m < 14 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 181 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P191_193 (v : ℕ) (hv : v.Prime) (h1 : 191 ≤ v) (h2 : v < 193) : v = 191 := by
  have key : ∀ w, 191 ≤ w → w < 193 → (∃ m, m < 14 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 191 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P193_197 (v : ℕ) (hv : v.Prime) (h1 : 193 ≤ v) (h2 : v < 197) : v = 193 := by
  have key : ∀ w, 193 ≤ w → w < 197 → (∃ m, m < 15 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 193 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P197_211 (v : ℕ) (hv : v.Prime) (h1 : 197 ≤ v) (h2 : v < 211) : v = 197 ∨ v = 199 := by
  have key : ∀ w, 197 ≤ w → w < 211 → (∃ m, m < 15 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 197 ∨ w = 199 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P211_229 (v : ℕ) (hv : v.Prime) (h1 : 211 ≤ v) (h2 : v < 229) : v = 211 ∨ v = 223 ∨ v = 227 := by
  have key : ∀ w, 211 ≤ w → w < 229 → (∃ m, m < 16 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 211 ∨ w = 223 ∨ w = 227 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P263_312 (v : ℕ) (hv : v.Prime) (h1 : 263 ≤ v) (h2 : v < 312) : v = 263 ∨ v = 269 ∨ v = 271 ∨ v = 277 ∨ v = 281 ∨ v = 283 ∨ v = 293 ∨ v = 307 ∨ v = 311 := by
  have key : ∀ w, 263 ≤ w → w < 312 → (∃ m, m < 18 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 263 ∨ w = 269 ∨ w = 271 ∨ w = 277 ∨ w = 281 ∨ w = 283 ∨ w = 293 ∨ w = 307 ∨ w = 311 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P269_301 (v : ℕ) (hv : v.Prime) (h1 : 269 ≤ v) (h2 : v < 301) : v = 269 ∨ v = 271 ∨ v = 277 ∨ v = 281 ∨ v = 283 ∨ v = 293 := by
  have key : ∀ w, 269 ≤ w → w < 301 → (∃ m, m < 18 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 269 ∨ w = 271 ∨ w = 277 ∨ w = 281 ∨ w = 283 ∨ w = 293 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P269_317 (v : ℕ) (hv : v.Prime) (h1 : 269 ≤ v) (h2 : v < 317) : v = 269 ∨ v = 271 ∨ v = 277 ∨ v = 281 ∨ v = 283 ∨ v = 293 ∨ v = 307 ∨ v = 311 ∨ v = 313 := by
  have key : ∀ w, 269 ≤ w → w < 317 → (∃ m, m < 18 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 269 ∨ w = 271 ∨ w = 277 ∨ w = 281 ∨ w = 283 ∨ w = 293 ∨ w = 307 ∨ w = 311 ∨ w = 313 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P271_290 (v : ℕ) (hv : v.Prime) (h1 : 271 ≤ v) (h2 : v < 290) : v = 271 ∨ v = 277 ∨ v = 281 ∨ v = 283 := by
  have key : ∀ w, 271 ≤ w → w < 290 → (∃ m, m < 18 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 271 ∨ w = 277 ∨ w = 281 ∨ w = 283 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P271_343 (v : ℕ) (hv : v.Prime) (h1 : 271 ≤ v) (h2 : v < 343) : v = 271 ∨ v = 277 ∨ v = 281 ∨ v = 283 ∨ v = 293 ∨ v = 307 ∨ v = 311 ∨ v = 313 ∨ v = 317 ∨ v = 331 ∨ v = 337 := by
  have key : ∀ w, 271 ≤ w → w < 343 → (∃ m, m < 19 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 271 ∨ w = 277 ∨ w = 281 ∨ w = 283 ∨ w = 293 ∨ w = 307 ∨ w = 311 ∨ w = 313 ∨ w = 317 ∨ w = 331 ∨ w = 337 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P277_284 (v : ℕ) (hv : v.Prime) (h1 : 277 ≤ v) (h2 : v < 284) : v = 277 ∨ v = 281 ∨ v = 283 := by
  have key : ∀ w, 277 ≤ w → w < 284 → (∃ m, m < 17 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 277 ∨ w = 281 ∨ w = 283 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P277_349 (v : ℕ) (hv : v.Prime) (h1 : 277 ≤ v) (h2 : v < 349) : v = 277 ∨ v = 281 ∨ v = 283 ∨ v = 293 ∨ v = 307 ∨ v = 311 ∨ v = 313 ∨ v = 317 ∨ v = 331 ∨ v = 337 ∨ v = 347 := by
  have key : ∀ w, 277 ≤ w → w < 349 → (∃ m, m < 19 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 277 ∨ w = 281 ∨ w = 283 ∨ w = 293 ∨ w = 307 ∨ w = 311 ∨ w = 313 ∨ w = 317 ∨ w = 331 ∨ w = 337 ∨ w = 347 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P281_370 (v : ℕ) (hv : v.Prime) (h1 : 281 ≤ v) (h2 : v < 370) : v = 281 ∨ v = 283 ∨ v = 293 ∨ v = 307 ∨ v = 311 ∨ v = 313 ∨ v = 317 ∨ v = 331 ∨ v = 337 ∨ v = 347 ∨ v = 349 ∨ v = 353 ∨ v = 359 ∨ v = 367 := by
  have key : ∀ w, 281 ≤ w → w < 370 → (∃ m, m < 20 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 281 ∨ w = 283 ∨ w = 293 ∨ w = 307 ∨ w = 311 ∨ w = 313 ∨ w = 317 ∨ w = 331 ∨ w = 337 ∨ w = 347 ∨ w = 349 ∨ w = 353 ∨ w = 359 ∨ w = 367 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P283_388 (v : ℕ) (hv : v.Prime) (h1 : 283 ≤ v) (h2 : v < 388) : v = 283 ∨ v = 293 ∨ v = 307 ∨ v = 311 ∨ v = 313 ∨ v = 317 ∨ v = 331 ∨ v = 337 ∨ v = 347 ∨ v = 349 ∨ v = 353 ∨ v = 359 ∨ v = 367 ∨ v = 373 ∨ v = 379 ∨ v = 383 := by
  have key : ∀ w, 283 ≤ w → w < 388 → (∃ m, m < 20 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 283 ∨ w = 293 ∨ w = 307 ∨ w = 311 ∨ w = 313 ∨ w = 317 ∨ w = 331 ∨ w = 337 ∨ w = 347 ∨ w = 349 ∨ w = 353 ∨ w = 359 ∨ w = 367 ∨ w = 373 ∨ w = 379 ∨ w = 383 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P331_443 (v : ℕ) (hv : v.Prime) (h1 : 331 ≤ v) (h2 : v < 443) : v = 331 ∨ v = 337 ∨ v = 347 ∨ v = 349 ∨ v = 353 ∨ v = 359 ∨ v = 367 ∨ v = 373 ∨ v = 379 ∨ v = 383 ∨ v = 389 ∨ v = 397 ∨ v = 401 ∨ v = 409 ∨ v = 419 ∨ v = 421 ∨ v = 431 ∨ v = 433 ∨ v = 439 := by
  have key : ∀ w, 331 ≤ w → w < 443 → (∃ m, m < 22 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 331 ∨ w = 337 ∨ w = 347 ∨ w = 349 ∨ w = 353 ∨ w = 359 ∨ w = 367 ∨ w = 373 ∨ w = 379 ∨ w = 383 ∨ w = 389 ∨ w = 397 ∨ w = 401 ∨ w = 409 ∨ w = 419 ∨ w = 421 ∨ w = 431 ∨ w = 433 ∨ w = 439 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P349_461 (v : ℕ) (hv : v.Prime) (h1 : 349 ≤ v) (h2 : v < 461) : v = 349 ∨ v = 353 ∨ v = 359 ∨ v = 367 ∨ v = 373 ∨ v = 379 ∨ v = 383 ∨ v = 389 ∨ v = 397 ∨ v = 401 ∨ v = 409 ∨ v = 419 ∨ v = 421 ∨ v = 431 ∨ v = 433 ∨ v = 439 ∨ v = 443 ∨ v = 449 ∨ v = 457 := by
  have key : ∀ w, 349 ≤ w → w < 461 → (∃ m, m < 22 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 349 ∨ w = 353 ∨ w = 359 ∨ w = 367 ∨ w = 373 ∨ w = 379 ∨ w = 383 ∨ w = 389 ∨ w = 397 ∨ w = 401 ∨ w = 409 ∨ w = 419 ∨ w = 421 ∨ w = 431 ∨ w = 433 ∨ w = 439 ∨ w = 443 ∨ w = 449 ∨ w = 457 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P353_463 (v : ℕ) (hv : v.Prime) (h1 : 353 ≤ v) (h2 : v < 463) : v = 353 ∨ v = 359 ∨ v = 367 ∨ v = 373 ∨ v = 379 ∨ v = 383 ∨ v = 389 ∨ v = 397 ∨ v = 401 ∨ v = 409 ∨ v = 419 ∨ v = 421 ∨ v = 431 ∨ v = 433 ∨ v = 439 ∨ v = 443 ∨ v = 449 ∨ v = 457 ∨ v = 461 := by
  have key : ∀ w, 353 ≤ w → w < 463 → (∃ m, m < 22 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 353 ∨ w = 359 ∨ w = 367 ∨ w = 373 ∨ w = 379 ∨ w = 383 ∨ w = 389 ∨ w = 397 ∨ w = 401 ∨ w = 409 ∨ w = 419 ∨ w = 421 ∨ w = 431 ∨ w = 433 ∨ w = 439 ∨ w = 443 ∨ w = 449 ∨ w = 457 ∨ w = 461 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P379_491 (v : ℕ) (hv : v.Prime) (h1 : 379 ≤ v) (h2 : v < 491) : v = 379 ∨ v = 383 ∨ v = 389 ∨ v = 397 ∨ v = 401 ∨ v = 409 ∨ v = 419 ∨ v = 421 ∨ v = 431 ∨ v = 433 ∨ v = 439 ∨ v = 443 ∨ v = 449 ∨ v = 457 ∨ v = 461 ∨ v = 463 ∨ v = 467 ∨ v = 479 ∨ v = 487 := by
  have key : ∀ w, 379 ≤ w → w < 491 → (∃ m, m < 23 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 379 ∨ w = 383 ∨ w = 389 ∨ w = 397 ∨ w = 401 ∨ w = 409 ∨ w = 419 ∨ w = 421 ∨ w = 431 ∨ w = 433 ∨ w = 439 ∨ w = 443 ∨ w = 449 ∨ w = 457 ∨ w = 461 ∨ w = 463 ∨ w = 467 ∨ w = 479 ∨ w = 487 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P389_503 (v : ℕ) (hv : v.Prime) (h1 : 389 ≤ v) (h2 : v < 503) : v = 389 ∨ v = 397 ∨ v = 401 ∨ v = 409 ∨ v = 419 ∨ v = 421 ∨ v = 431 ∨ v = 433 ∨ v = 439 ∨ v = 443 ∨ v = 449 ∨ v = 457 ∨ v = 461 ∨ v = 463 ∨ v = 467 ∨ v = 479 ∨ v = 487 ∨ v = 491 ∨ v = 499 := by
  have key : ∀ w, 389 ≤ w → w < 503 → (∃ m, m < 23 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 389 ∨ w = 397 ∨ w = 401 ∨ w = 409 ∨ w = 419 ∨ w = 421 ∨ w = 431 ∨ w = 433 ∨ w = 439 ∨ w = 443 ∨ w = 449 ∨ w = 457 ∨ w = 461 ∨ w = 463 ∨ w = 467 ∨ w = 479 ∨ w = 487 ∨ w = 491 ∨ w = 499 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P421_557 (v : ℕ) (hv : v.Prime) (h1 : 421 ≤ v) (h2 : v < 557) : v = 421 ∨ v = 431 ∨ v = 433 ∨ v = 439 ∨ v = 443 ∨ v = 449 ∨ v = 457 ∨ v = 461 ∨ v = 463 ∨ v = 467 ∨ v = 479 ∨ v = 487 ∨ v = 491 ∨ v = 499 ∨ v = 503 ∨ v = 509 ∨ v = 521 ∨ v = 523 ∨ v = 541 ∨ v = 547 := by
  have key : ∀ w, 421 ≤ w → w < 557 → (∃ m, m < 24 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 421 ∨ w = 431 ∨ w = 433 ∨ w = 439 ∨ w = 443 ∨ w = 449 ∨ w = 457 ∨ w = 461 ∨ w = 463 ∨ w = 467 ∨ w = 479 ∨ w = 487 ∨ w = 491 ∨ w = 499 ∨ w = 503 ∨ w = 509 ∨ w = 521 ∨ w = 523 ∨ w = 541 ∨ w = 547 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P443_477 (v : ℕ) (hv : v.Prime) (h1 : 443 ≤ v) (h2 : v < 477) : v = 443 ∨ v = 449 ∨ v = 457 ∨ v = 461 ∨ v = 463 ∨ v = 467 := by
  have key : ∀ w, 443 ≤ w → w < 477 → (∃ m, m < 22 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 443 ∨ w = 449 ∨ w = 457 ∨ w = 461 ∨ w = 463 ∨ w = 467 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P461_516 (v : ℕ) (hv : v.Prime) (h1 : 461 ≤ v) (h2 : v < 516) : v = 461 ∨ v = 463 ∨ v = 467 ∨ v = 479 ∨ v = 487 ∨ v = 491 ∨ v = 499 ∨ v = 503 ∨ v = 509 := by
  have key : ∀ w, 461 ≤ w → w < 516 → (∃ m, m < 23 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 461 ∨ w = 463 ∨ w = 467 ∨ w = 479 ∨ w = 487 ∨ w = 491 ∨ w = 499 ∨ w = 503 ∨ w = 509 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P463_539 (v : ℕ) (hv : v.Prime) (h1 : 463 ≤ v) (h2 : v < 539) : v = 463 ∨ v = 467 ∨ v = 479 ∨ v = 487 ∨ v = 491 ∨ v = 499 ∨ v = 503 ∨ v = 509 ∨ v = 521 ∨ v = 523 := by
  have key : ∀ w, 463 ≤ w → w < 539 → (∃ m, m < 24 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 463 ∨ w = 467 ∨ w = 479 ∨ w = 487 ∨ w = 491 ∨ w = 499 ∨ w = 503 ∨ w = 509 ∨ w = 521 ∨ w = 523 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P491_597 (v : ℕ) (hv : v.Prime) (h1 : 491 ≤ v) (h2 : v < 597) : v = 491 ∨ v = 499 ∨ v = 503 ∨ v = 509 ∨ v = 521 ∨ v = 523 ∨ v = 541 ∨ v = 547 ∨ v = 557 ∨ v = 563 ∨ v = 569 ∨ v = 571 ∨ v = 577 ∨ v = 587 ∨ v = 593 := by
  have key : ∀ w, 491 ≤ w → w < 597 → (∃ m, m < 25 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 491 ∨ w = 499 ∨ w = 503 ∨ w = 509 ∨ w = 521 ∨ w = 523 ∨ w = 541 ∨ w = 547 ∨ w = 557 ∨ w = 563 ∨ w = 569 ∨ w = 571 ∨ w = 577 ∨ w = 587 ∨ w = 593 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P503_631 (v : ℕ) (hv : v.Prime) (h1 : 503 ≤ v) (h2 : v < 631) : v = 503 ∨ v = 509 ∨ v = 521 ∨ v = 523 ∨ v = 541 ∨ v = 547 ∨ v = 557 ∨ v = 563 ∨ v = 569 ∨ v = 571 ∨ v = 577 ∨ v = 587 ∨ v = 593 ∨ v = 599 ∨ v = 601 ∨ v = 607 ∨ v = 613 ∨ v = 617 ∨ v = 619 := by
  have key : ∀ w, 503 ≤ w → w < 631 → (∃ m, m < 26 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 503 ∨ w = 509 ∨ w = 521 ∨ w = 523 ∨ w = 541 ∨ w = 547 ∨ w = 557 ∨ w = 563 ∨ w = 569 ∨ w = 571 ∨ w = 577 ∨ w = 587 ∨ w = 593 ∨ w = 599 ∨ w = 601 ∨ w = 607 ∨ w = 613 ∨ w = 617 ∨ w = 619 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P557_673 (v : ℕ) (hv : v.Prime) (h1 : 557 ≤ v) (h2 : v < 673) : v = 557 ∨ v = 563 ∨ v = 569 ∨ v = 571 ∨ v = 577 ∨ v = 587 ∨ v = 593 ∨ v = 599 ∨ v = 601 ∨ v = 607 ∨ v = 613 ∨ v = 617 ∨ v = 619 ∨ v = 631 ∨ v = 641 ∨ v = 643 ∨ v = 647 ∨ v = 653 ∨ v = 659 ∨ v = 661 := by
  have key : ∀ w, 557 ≤ w → w < 673 → (∃ m, m < 26 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 557 ∨ w = 563 ∨ w = 569 ∨ w = 571 ∨ w = 577 ∨ w = 587 ∨ w = 593 ∨ w = 599 ∨ w = 601 ∨ w = 607 ∨ w = 613 ∨ w = 617 ∨ w = 619 ∨ w = 631 ∨ w = 641 ∨ w = 643 ∨ w = 647 ∨ w = 653 ∨ w = 659 ∨ w = 661 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P563_673 (v : ℕ) (hv : v.Prime) (h1 : 563 ≤ v) (h2 : v < 673) : v = 563 ∨ v = 569 ∨ v = 571 ∨ v = 577 ∨ v = 587 ∨ v = 593 ∨ v = 599 ∨ v = 601 ∨ v = 607 ∨ v = 613 ∨ v = 617 ∨ v = 619 ∨ v = 631 ∨ v = 641 ∨ v = 643 ∨ v = 647 ∨ v = 653 ∨ v = 659 ∨ v = 661 := by
  have key : ∀ w, 563 ≤ w → w < 673 → (∃ m, m < 26 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 563 ∨ w = 569 ∨ w = 571 ∨ w = 577 ∨ w = 587 ∨ w = 593 ∨ w = 599 ∨ w = 601 ∨ w = 607 ∨ w = 613 ∨ w = 617 ∨ w = 619 ∨ w = 631 ∨ w = 641 ∨ w = 643 ∨ w = 647 ∨ w = 653 ∨ w = 659 ∨ w = 661 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P631_632 (v : ℕ) (hv : v.Prime) (h1 : 631 ≤ v) (h2 : v < 632) : v = 631 := by
  have key : ∀ w, 631 ≤ w → w < 632 → (∃ m, m < 26 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 631 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P641_1013 (v : ℕ) (hv : v.Prime) (h1 : 641 ≤ v) (h2 : v < 1013) : v = 641 ∨ v = 643 ∨ v = 647 ∨ v = 653 ∨ v = 659 ∨ v = 661 ∨ v = 673 ∨ v = 677 ∨ v = 683 ∨ v = 691 ∨ v = 701 ∨ v = 709 ∨ v = 719 ∨ v = 727 ∨ v = 733 ∨ v = 739 ∨ v = 743 ∨ v = 751 ∨ v = 757 ∨ v = 761 ∨ v = 769 ∨ v = 773 ∨ v = 787 ∨ v = 797 ∨ v = 809 ∨ v = 811 ∨ v = 821 ∨ v = 823 ∨ v = 827 ∨ v = 829 ∨ v = 839 ∨ v = 853 ∨ v = 857 ∨ v = 859 ∨ v = 863 ∨ v = 877 ∨ v = 881 ∨ v = 883 ∨ v = 887 ∨ v = 907 ∨ v = 911 ∨ v = 919 ∨ v = 929 ∨ v = 937 ∨ v = 941 ∨ v = 947 ∨ v = 953 ∨ v = 967 ∨ v = 971 ∨ v = 977 ∨ v = 983 ∨ v = 991 ∨ v = 997 ∨ v = 1009 := by
  have key : ∀ w, 641 ≤ w → w < 1013 → (∃ m, m < 32 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 641 ∨ w = 643 ∨ w = 647 ∨ w = 653 ∨ w = 659 ∨ w = 661 ∨ w = 673 ∨ w = 677 ∨ w = 683 ∨ w = 691 ∨ w = 701 ∨ w = 709 ∨ w = 719 ∨ w = 727 ∨ w = 733 ∨ w = 739 ∨ w = 743 ∨ w = 751 ∨ w = 757 ∨ w = 761 ∨ w = 769 ∨ w = 773 ∨ w = 787 ∨ w = 797 ∨ w = 809 ∨ w = 811 ∨ w = 821 ∨ w = 823 ∨ w = 827 ∨ w = 829 ∨ w = 839 ∨ w = 853 ∨ w = 857 ∨ w = 859 ∨ w = 863 ∨ w = 877 ∨ w = 881 ∨ w = 883 ∨ w = 887 ∨ w = 907 ∨ w = 911 ∨ w = 919 ∨ w = 929 ∨ w = 937 ∨ w = 941 ∨ w = 947 ∨ w = 953 ∨ w = 967 ∨ w = 971 ∨ w = 977 ∨ w = 983 ∨ w = 991 ∨ w = 997 ∨ w = 1009 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P673_724 (v : ℕ) (hv : v.Prime) (h1 : 673 ≤ v) (h2 : v < 724) : v = 673 ∨ v = 677 ∨ v = 683 ∨ v = 691 ∨ v = 701 ∨ v = 709 ∨ v = 719 := by
  have key : ∀ w, 673 ≤ w → w < 724 → (∃ m, m < 27 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 673 ∨ w = 677 ∨ w = 683 ∨ w = 691 ∨ w = 701 ∨ w = 709 ∨ w = 719 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P673_821 (v : ℕ) (hv : v.Prime) (h1 : 673 ≤ v) (h2 : v < 821) : v = 673 ∨ v = 677 ∨ v = 683 ∨ v = 691 ∨ v = 701 ∨ v = 709 ∨ v = 719 ∨ v = 727 ∨ v = 733 ∨ v = 739 ∨ v = 743 ∨ v = 751 ∨ v = 757 ∨ v = 761 ∨ v = 769 ∨ v = 773 ∨ v = 787 ∨ v = 797 ∨ v = 809 ∨ v = 811 := by
  have key : ∀ w, 673 ≤ w → w < 821 → (∃ m, m < 29 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 673 ∨ w = 677 ∨ w = 683 ∨ w = 691 ∨ w = 701 ∨ w = 709 ∨ w = 719 ∨ w = 727 ∨ w = 733 ∨ w = 739 ∨ w = 743 ∨ w = 751 ∨ w = 757 ∨ w = 761 ∨ w = 769 ∨ w = 773 ∨ w = 787 ∨ w = 797 ∨ w = 809 ∨ w = 811 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P821_953 (v : ℕ) (hv : v.Prime) (h1 : 821 ≤ v) (h2 : v < 953) : v = 821 ∨ v = 823 ∨ v = 827 ∨ v = 829 ∨ v = 839 ∨ v = 853 ∨ v = 857 ∨ v = 859 ∨ v = 863 ∨ v = 877 ∨ v = 881 ∨ v = 883 ∨ v = 887 ∨ v = 907 ∨ v = 911 ∨ v = 919 ∨ v = 929 ∨ v = 937 ∨ v = 941 ∨ v = 947 := by
  have key : ∀ w, 821 ≤ w → w < 953 → (∃ m, m < 31 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 821 ∨ w = 823 ∨ w = 827 ∨ w = 829 ∨ w = 839 ∨ w = 853 ∨ w = 857 ∨ w = 859 ∨ w = 863 ∨ w = 877 ∨ w = 881 ∨ w = 883 ∨ w = 887 ∨ w = 907 ∨ w = 911 ∨ w = 919 ∨ w = 929 ∨ w = 937 ∨ w = 941 ∨ w = 947 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P953_1078 (v : ℕ) (hv : v.Prime) (h1 : 953 ≤ v) (h2 : v < 1078) : v = 953 ∨ v = 967 ∨ v = 971 ∨ v = 977 ∨ v = 983 ∨ v = 991 ∨ v = 997 ∨ v = 1009 ∨ v = 1013 ∨ v = 1019 ∨ v = 1021 ∨ v = 1031 ∨ v = 1033 ∨ v = 1039 ∨ v = 1049 ∨ v = 1051 ∨ v = 1061 ∨ v = 1063 ∨ v = 1069 := by
  have key : ∀ w, 953 ≤ w → w < 1078 → (∃ m, m < 33 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 953 ∨ w = 967 ∨ w = 971 ∨ w = 977 ∨ w = 983 ∨ w = 991 ∨ w = 997 ∨ w = 1009 ∨ w = 1013 ∨ w = 1019 ∨ w = 1021 ∨ w = 1031 ∨ w = 1033 ∨ w = 1039 ∨ w = 1049 ∨ w = 1051 ∨ w = 1061 ∨ w = 1063 ∨ w = 1069 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P1013_1129 (v : ℕ) (hv : v.Prime) (h1 : 1013 ≤ v) (h2 : v < 1129) : v = 1013 ∨ v = 1019 ∨ v = 1021 ∨ v = 1031 ∨ v = 1033 ∨ v = 1039 ∨ v = 1049 ∨ v = 1051 ∨ v = 1061 ∨ v = 1063 ∨ v = 1069 ∨ v = 1087 ∨ v = 1091 ∨ v = 1093 ∨ v = 1097 ∨ v = 1103 ∨ v = 1109 ∨ v = 1117 ∨ v = 1123 := by
  have key : ∀ w, 1013 ≤ w → w < 1129 → (∃ m, m < 34 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 1013 ∨ w = 1019 ∨ w = 1021 ∨ w = 1031 ∨ w = 1033 ∨ w = 1039 ∨ w = 1049 ∨ w = 1051 ∨ w = 1061 ∨ w = 1063 ∨ w = 1069 ∨ w = 1087 ∨ w = 1091 ∨ w = 1093 ∨ w = 1097 ∨ w = 1103 ∨ w = 1109 ∨ w = 1117 ∨ w = 1123 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P1129_1283 (v : ℕ) (hv : v.Prime) (h1 : 1129 ≤ v) (h2 : v < 1283) : v = 1129 ∨ v = 1151 ∨ v = 1153 ∨ v = 1163 ∨ v = 1171 ∨ v = 1181 ∨ v = 1187 ∨ v = 1193 ∨ v = 1201 ∨ v = 1213 ∨ v = 1217 ∨ v = 1223 ∨ v = 1229 ∨ v = 1231 ∨ v = 1237 ∨ v = 1249 ∨ v = 1259 ∨ v = 1277 ∨ v = 1279 := by
  have key : ∀ w, 1129 ≤ w → w < 1283 → (∃ m, m < 36 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 1129 ∨ w = 1151 ∨ w = 1153 ∨ w = 1163 ∨ w = 1171 ∨ w = 1181 ∨ w = 1187 ∨ w = 1193 ∨ w = 1201 ∨ w = 1213 ∨ w = 1217 ∨ w = 1223 ∨ w = 1229 ∨ w = 1231 ∨ w = 1237 ∨ w = 1249 ∨ w = 1259 ∨ w = 1277 ∨ w = 1279 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P1283_1433 (v : ℕ) (hv : v.Prime) (h1 : 1283 ≤ v) (h2 : v < 1433) : v = 1283 ∨ v = 1289 ∨ v = 1291 ∨ v = 1297 ∨ v = 1301 ∨ v = 1303 ∨ v = 1307 ∨ v = 1319 ∨ v = 1321 ∨ v = 1327 ∨ v = 1361 ∨ v = 1367 ∨ v = 1373 ∨ v = 1381 ∨ v = 1399 ∨ v = 1409 ∨ v = 1423 ∨ v = 1427 ∨ v = 1429 := by
  have key : ∀ w, 1283 ≤ w → w < 1433 → (∃ m, m < 38 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 1283 ∨ w = 1289 ∨ w = 1291 ∨ w = 1297 ∨ w = 1301 ∨ w = 1303 ∨ w = 1307 ∨ w = 1319 ∨ w = 1321 ∨ w = 1327 ∨ w = 1361 ∨ w = 1367 ∨ w = 1373 ∨ w = 1381 ∨ w = 1399 ∨ w = 1409 ∨ w = 1423 ∨ w = 1427 ∨ w = 1429 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P1433_1559 (v : ℕ) (hv : v.Prime) (h1 : 1433 ≤ v) (h2 : v < 1559) : v = 1433 ∨ v = 1439 ∨ v = 1447 ∨ v = 1451 ∨ v = 1453 ∨ v = 1459 ∨ v = 1471 ∨ v = 1481 ∨ v = 1483 ∨ v = 1487 ∨ v = 1489 ∨ v = 1493 ∨ v = 1499 ∨ v = 1511 ∨ v = 1523 ∨ v = 1531 ∨ v = 1543 ∨ v = 1549 ∨ v = 1553 := by
  have key : ∀ w, 1433 ≤ w → w < 1559 → (∃ m, m < 40 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 1433 ∨ w = 1439 ∨ w = 1447 ∨ w = 1451 ∨ w = 1453 ∨ w = 1459 ∨ w = 1471 ∨ w = 1481 ∨ w = 1483 ∨ w = 1487 ∨ w = 1489 ∨ w = 1493 ∨ w = 1499 ∨ w = 1511 ∨ w = 1523 ∨ w = 1531 ∨ w = 1543 ∨ w = 1549 ∨ w = 1553 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P1559_1697 (v : ℕ) (hv : v.Prime) (h1 : 1559 ≤ v) (h2 : v < 1697) : v = 1559 ∨ v = 1567 ∨ v = 1571 ∨ v = 1579 ∨ v = 1583 ∨ v = 1597 ∨ v = 1601 ∨ v = 1607 ∨ v = 1609 ∨ v = 1613 ∨ v = 1619 ∨ v = 1621 ∨ v = 1627 ∨ v = 1637 ∨ v = 1657 ∨ v = 1663 ∨ v = 1667 ∨ v = 1669 ∨ v = 1693 := by
  have key : ∀ w, 1559 ≤ w → w < 1697 → (∃ m, m < 42 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 1559 ∨ w = 1567 ∨ w = 1571 ∨ w = 1579 ∨ w = 1583 ∨ w = 1597 ∨ w = 1601 ∨ w = 1607 ∨ w = 1609 ∨ w = 1613 ∨ w = 1619 ∨ w = 1621 ∨ w = 1627 ∨ w = 1637 ∨ w = 1657 ∨ w = 1663 ∨ w = 1667 ∨ w = 1669 ∨ w = 1693 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P1697_1861 (v : ℕ) (hv : v.Prime) (h1 : 1697 ≤ v) (h2 : v < 1861) : v = 1697 ∨ v = 1699 ∨ v = 1709 ∨ v = 1721 ∨ v = 1723 ∨ v = 1733 ∨ v = 1741 ∨ v = 1747 ∨ v = 1753 ∨ v = 1759 ∨ v = 1777 ∨ v = 1783 ∨ v = 1787 ∨ v = 1789 ∨ v = 1801 ∨ v = 1811 ∨ v = 1823 ∨ v = 1831 ∨ v = 1847 := by
  have key : ∀ w, 1697 ≤ w → w < 1861 → (∃ m, m < 44 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 1697 ∨ w = 1699 ∨ w = 1709 ∨ w = 1721 ∨ w = 1723 ∨ w = 1733 ∨ w = 1741 ∨ w = 1747 ∨ w = 1753 ∨ w = 1759 ∨ w = 1777 ∨ w = 1783 ∨ w = 1787 ∨ w = 1789 ∨ w = 1801 ∨ w = 1811 ∨ w = 1823 ∨ w = 1831 ∨ w = 1847 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P1861_1880 (v : ℕ) (hv : v.Prime) (h1 : 1861 ≤ v) (h2 : v < 1880) : v = 1861 ∨ v = 1867 ∨ v = 1871 ∨ v = 1873 ∨ v = 1877 ∨ v = 1879 := by
  have key : ∀ w, 1861 ≤ w → w < 1880 → (∃ m, m < 44 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 1861 ∨ w = 1867 ∨ w = 1871 ∨ w = 1873 ∨ w = 1877 ∨ w = 1879 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
theorem t1 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 83) (hlo : 84 ≤ d) (h : d < 641) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P84_641 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ne_of_gt (lo4t1 3 5 83 89 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 97 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 101 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 103 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 107 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 109 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 113 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 127 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 131 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 137 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 139 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 149 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 151 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 157 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 163 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 167 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 173 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 179 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 181 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 191 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 193 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 197 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 199 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 211 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 223 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 227 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 229 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 233 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 239 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 241 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 251 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 257 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 263 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 269 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 271 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 277 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 281 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 283 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 293 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 307 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 311 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 313 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 317 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 331 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 337 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 347 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 349 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 353 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 359 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 367 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 373 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 379 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 383 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 389 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 397 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 401 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 409 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 419 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 421 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 431 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 433 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 439 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 443 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 449 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 457 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 461 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 463 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 467 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 479 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 487 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 491 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 499 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 503 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 509 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 521 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 523 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 541 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 547 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 557 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 563 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 569 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 571 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 577 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 587 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 593 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 599 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 601 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 607 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 613 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 617 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 619 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 631 e (by norm_num [H4]))

set_option maxHeartbeats 0 in
theorem t2 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 83) (hlo : 641 ≤ d) (h : d < 1013) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P641_1013 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ne_of_gt (lo4t1 3 5 83 641 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 643 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 647 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 653 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 659 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 661 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 673 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 677 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 683 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 691 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 701 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 709 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 719 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 727 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 733 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 739 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 743 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 751 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 757 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 761 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 769 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 773 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 787 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 797 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 809 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 811 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 821 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 823 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 827 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 829 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 839 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 853 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 857 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 859 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 863 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 877 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 881 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 883 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 887 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 907 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 911 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 919 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 929 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 83 937 e (by norm_num [H4]))
  · rcases le_or_gt e 610218 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 941 610218 3 5 83 941 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 941 e 3 5 83 941 610219 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 119694 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 947 119694 3 5 83 947 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 947 e 3 5 83 947 119695 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 66728 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 953 66728 3 5 83 953 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 953 e 3 5 83 953 66729 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 33178 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 967 33178 3 5 83 967 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 967 e 3 5 83 967 33179 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 29078 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 971 29078 3 5 83 971 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 971 e 3 5 83 971 29079 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 24570 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 977 24570 3 5 83 977 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 977 e 3 5 83 977 24571 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 21307 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 983 21307 3 5 83 983 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 983 e 3 5 83 983 21308 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 18140 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 991 18140 3 5 83 991 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 991 e 3 5 83 991 18141 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 16344 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 997 16344 3 5 83 997 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 997 e 3 5 83 997 16345 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 13682 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1009 13682 3 5 83 1009 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1009 e 3 5 83 1009 13683 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t3 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 83) (hlo : 1013 ≤ d) (h : d < 1129) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P1013_1129 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 12988 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1013 12988 3 5 83 1013 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1013 e 3 5 83 1013 12989 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 12078 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1019 12078 3 5 83 1019 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1019 e 3 5 83 1019 12079 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 11805 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1021 11805 3 5 83 1021 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1021 e 3 5 83 1021 11806 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 10617 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1031 10617 3 5 83 1031 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1031 e 3 5 83 1031 10618 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 10409 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1033 10409 3 5 83 1033 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1033 e 3 5 83 1033 10410 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 9838 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1039 9838 3 5 83 1039 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1039 e 3 5 83 1039 9839 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 9025 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1049 9025 3 5 83 1049 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1049 e 3 5 83 1049 9026 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 8880 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1051 8880 3 5 83 1051 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1051 e 3 5 83 1051 8881 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 8226 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1061 8226 3 5 83 1061 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1061 e 3 5 83 1061 8227 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 8108 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1063 8108 3 5 83 1063 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1063 e 3 5 83 1063 8109 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 7776 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1069 7776 3 5 83 1069 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1069 e 3 5 83 1069 7777 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6941 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1087 6941 3 5 83 1087 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1087 e 3 5 83 1087 6942 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6783 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1091 6783 3 5 83 1091 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1091 e 3 5 83 1091 6784 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6707 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1093 6707 3 5 83 1093 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1093 e 3 5 83 1093 6708 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6560 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1097 6560 3 5 83 1097 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1097 e 3 5 83 1097 6561 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6354 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1103 6354 3 5 83 1103 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1103 e 3 5 83 1103 6355 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6162 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1109 6162 3 5 83 1109 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1109 e 3 5 83 1109 6163 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5926 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1117 5926 3 5 83 1117 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1117 e 3 5 83 1117 5927 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5763 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1123 5763 3 5 83 1123 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1123 e 3 5 83 1123 5764 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t4 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 83) (hlo : 1129 ≤ d) (h : d < 1283) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P1129_1283 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 5611 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1129 5611 3 5 83 1129 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1129 e 3 5 83 1129 5612 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5125 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1151 5125 3 5 83 1151 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1151 e 3 5 83 1151 5126 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5085 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1153 5085 3 5 83 1153 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1153 e 3 5 83 1153 5086 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4900 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1163 4900 3 5 83 1163 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1163 e 3 5 83 1163 4901 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4763 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1171 4763 3 5 83 1171 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1171 e 3 5 83 1171 4764 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4604 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1181 4604 3 5 83 1181 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1181 e 3 5 83 1181 4605 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4516 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1187 4516 3 5 83 1187 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1187 e 3 5 83 1187 4517 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4431 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1193 4431 3 5 83 1193 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1193 e 3 5 83 1193 4432 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4324 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1201 4324 3 5 83 1201 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1201 e 3 5 83 1201 4325 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4176 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1213 4176 3 5 83 1213 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1213 e 3 5 83 1213 4177 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4129 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1217 4129 3 5 83 1217 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1217 e 3 5 83 1217 4130 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4061 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1223 4061 3 5 83 1223 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1223 e 3 5 83 1223 4062 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3997 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1229 3997 3 5 83 1229 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1229 e 3 5 83 1229 3998 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3976 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1231 3976 3 5 83 1231 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1231 e 3 5 83 1231 3977 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3914 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1237 3914 3 5 83 1237 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1237 e 3 5 83 1237 3915 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3799 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1249 3799 3 5 83 1249 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1249 e 3 5 83 1249 3800 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3710 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1259 3710 3 5 83 1259 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1259 e 3 5 83 1259 3711 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3562 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1277 3562 3 5 83 1277 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1277 e 3 5 83 1277 3563 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3546 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1279 3546 3 5 83 1279 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1279 e 3 5 83 1279 3547 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t5 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 83) (hlo : 1283 ≤ d) (h : d < 1433) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P1283_1433 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 3516 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1283 3516 3 5 83 1283 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1283 e 3 5 83 1283 3517 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3472 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1289 3472 3 5 83 1289 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1289 e 3 5 83 1289 3473 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3457 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1291 3457 3 5 83 1291 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1291 e 3 5 83 1291 3458 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3415 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1297 3415 3 5 83 1297 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1297 e 3 5 83 1297 3416 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3388 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1301 3388 3 5 83 1301 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1301 e 3 5 83 1301 3389 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3374 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1303 3374 3 5 83 1303 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1303 e 3 5 83 1303 3375 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3348 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1307 3348 3 5 83 1307 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1307 e 3 5 83 1307 3349 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3271 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1319 3271 3 5 83 1319 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1319 e 3 5 83 1319 3272 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3259 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1321 3259 3 5 83 1321 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1321 e 3 5 83 1321 3260 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3223 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1327 3223 3 5 83 1327 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1327 e 3 5 83 1327 3224 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3039 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1361 3039 3 5 83 1361 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1361 e 3 5 83 1361 3040 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3010 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1367 3010 3 5 83 1367 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1367 e 3 5 83 1367 3011 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2981 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1373 2981 3 5 83 1373 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1373 e 3 5 83 1373 2982 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2944 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1381 2944 3 5 83 1381 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1381 e 3 5 83 1381 2945 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2865 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1399 2865 3 5 83 1399 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1399 e 3 5 83 1399 2866 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2824 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1409 2824 3 5 83 1409 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1409 e 3 5 83 1409 2825 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2770 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1423 2770 3 5 83 1423 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1423 e 3 5 83 1423 2771 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2755 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1427 2755 3 5 83 1427 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1427 e 3 5 83 1427 2756 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2747 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1429 2747 3 5 83 1429 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1429 e 3 5 83 1429 2748 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t6 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 83) (hlo : 1433 ≤ d) (h : d < 1559) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P1433_1559 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 2733 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1433 2733 3 5 83 1433 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1433 e 3 5 83 1433 2734 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2711 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1439 2711 3 5 83 1439 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1439 e 3 5 83 1439 2712 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2683 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1447 2683 3 5 83 1447 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1447 e 3 5 83 1447 2684 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2669 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1451 2669 3 5 83 1451 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1451 e 3 5 83 1451 2670 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2663 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1453 2663 3 5 83 1453 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1453 e 3 5 83 1453 2664 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2643 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1459 2643 3 5 83 1459 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1459 e 3 5 83 1459 2644 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2604 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1471 2604 3 5 83 1471 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1471 e 3 5 83 1471 2605 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2574 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1481 2574 3 5 83 1481 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1481 e 3 5 83 1481 2575 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2568 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1483 2568 3 5 83 1483 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1483 e 3 5 83 1483 2569 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2556 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1487 2556 3 5 83 1487 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1487 e 3 5 83 1487 2557 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2550 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1489 2550 3 5 83 1489 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1489 e 3 5 83 1489 2551 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2538 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1493 2538 3 5 83 1493 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1493 e 3 5 83 1493 2539 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2521 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1499 2521 3 5 83 1499 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1499 e 3 5 83 1499 2522 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2488 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1511 2488 3 5 83 1511 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1511 e 3 5 83 1511 2489 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2456 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1523 2456 3 5 83 1523 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1523 e 3 5 83 1523 2457 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2435 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1531 2435 3 5 83 1531 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1531 e 3 5 83 1531 2436 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2406 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1543 2406 3 5 83 1543 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1543 e 3 5 83 1543 2407 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2391 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1549 2391 3 5 83 1549 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1549 e 3 5 83 1549 2392 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2382 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1553 2382 3 5 83 1553 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1553 e 3 5 83 1553 2383 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t7 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 83) (hlo : 1559 ≤ d) (h : d < 1697) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P1559_1697 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 2368 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1559 2368 3 5 83 1559 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1559 e 3 5 83 1559 2369 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2350 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1567 2350 3 5 83 1567 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1567 e 3 5 83 1567 2351 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2341 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1571 2341 3 5 83 1571 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1571 e 3 5 83 1571 2342 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2323 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1579 2323 3 5 83 1579 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1579 e 3 5 83 1579 2324 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2314 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1583 2314 3 5 83 1583 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1583 e 3 5 83 1583 2315 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2285 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1597 2285 3 5 83 1597 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1597 e 3 5 83 1597 2286 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2277 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1601 2277 3 5 83 1601 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1601 e 3 5 83 1601 2278 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2265 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1607 2265 3 5 83 1607 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1607 e 3 5 83 1607 2266 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2261 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1609 2261 3 5 83 1609 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1609 e 3 5 83 1609 2262 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2253 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1613 2253 3 5 83 1613 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1613 e 3 5 83 1613 2254 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2242 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1619 2242 3 5 83 1619 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1619 e 3 5 83 1619 2243 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2238 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1621 2238 3 5 83 1621 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1621 e 3 5 83 1621 2239 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2226 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1627 2226 3 5 83 1627 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1627 e 3 5 83 1627 2227 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2208 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1637 2208 3 5 83 1637 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1637 e 3 5 83 1637 2209 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2173 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1657 2173 3 5 83 1657 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1657 e 3 5 83 1657 2174 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2162 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1663 2162 3 5 83 1663 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1663 e 3 5 83 1663 2163 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2156 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1667 2156 3 5 83 1667 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1667 e 3 5 83 1667 2157 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2152 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1669 2152 3 5 83 1669 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1669 e 3 5 83 1669 2153 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2114 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1693 2114 3 5 83 1693 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1693 e 3 5 83 1693 2115 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t8 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 83) (hlo : 1697 ≤ d) (h : d < 1861) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P1697_1861 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 2107 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1697 2107 3 5 83 1697 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1697 e 3 5 83 1697 2108 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2104 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1699 2104 3 5 83 1699 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1699 e 3 5 83 1699 2105 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2089 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1709 2089 3 5 83 1709 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1709 e 3 5 83 1709 2090 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2072 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1721 2072 3 5 83 1721 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1721 e 3 5 83 1721 2073 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2069 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1723 2069 3 5 83 1723 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1723 e 3 5 83 1723 2070 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2054 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1733 2054 3 5 83 1733 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1733 e 3 5 83 1733 2055 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2043 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1741 2043 3 5 83 1741 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1741 e 3 5 83 1741 2044 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2035 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1747 2035 3 5 83 1747 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1747 e 3 5 83 1747 2036 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2027 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1753 2027 3 5 83 1753 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1753 e 3 5 83 1753 2028 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2019 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1759 2019 3 5 83 1759 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1759 e 3 5 83 1759 2020 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1996 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1777 1996 3 5 83 1777 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1777 e 3 5 83 1777 1997 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1988 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1783 1988 3 5 83 1783 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1783 e 3 5 83 1783 1989 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1983 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1787 1983 3 5 83 1787 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1787 e 3 5 83 1787 1984 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1981 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1789 1981 3 5 83 1789 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1789 e 3 5 83 1789 1982 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1966 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1801 1966 3 5 83 1801 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1801 e 3 5 83 1801 1967 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1955 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1811 1955 3 5 83 1811 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1811 e 3 5 83 1811 1956 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1941 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1823 1941 3 5 83 1823 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1823 e 3 5 83 1823 1942 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1932 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1831 1932 3 5 83 1831 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1831 e 3 5 83 1831 1933 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1914 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1847 1914 3 5 83 1847 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1847 e 3 5 83 1847 1915 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t9 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 83) (hlo : 1861 ≤ d) (h : d < 1880) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P1861_1880 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 1900 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1861 1900 3 5 83 1861 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1861 e 3 5 83 1861 1901 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1893 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1867 1893 3 5 83 1867 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1867 e 3 5 83 1867 1894 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1889 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1871 1889 3 5 83 1871 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1871 e 3 5 83 1871 1890 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1887 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1873 1887 3 5 83 1873 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1873 e 3 5 83 1873 1888 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1883 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1877 1883 3 5 83 1877 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1877 e 3 5 83 1877 1884 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1881 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 83 1879 1881 3 5 83 1879 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 1879 e 3 5 83 1879 1882 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t10 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 89) (hlo : 90 ≤ d) (h : d < 563) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P90_563 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ne_of_gt (lo4t1 3 5 89 97 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 101 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 103 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 107 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 109 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 113 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 127 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 131 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 137 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 139 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 149 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 151 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 157 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 163 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 167 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 173 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 179 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 181 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 191 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 193 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 197 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 199 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 211 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 223 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 227 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 229 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 233 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 239 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 241 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 251 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 257 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 263 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 269 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 271 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 277 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 281 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 283 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 293 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 307 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 311 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 313 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 317 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 331 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 337 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 347 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 349 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 353 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 359 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 367 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 373 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 379 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 383 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 389 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 397 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 401 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 409 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 419 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 421 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 431 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 433 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 439 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 443 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 449 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 457 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 461 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 463 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 467 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 479 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 487 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 491 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 499 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 503 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 509 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 521 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 89 523 e (by norm_num [H4]))
  · rcases le_or_gt e 120524 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 541 120524 3 5 89 541 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 541 e 3 5 89 541 120525 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 35108 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 547 35108 3 5 89 547 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 547 e 3 5 89 547 35109 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 16349 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 557 16349 3 5 89 557 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 557 e 3 5 89 557 16350 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t11 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 89) (hlo : 563 ≤ d) (h : d < 673) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P563_673 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 12466 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 563 12466 3 5 89 563 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 563 e 3 5 89 563 12467 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 10114 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 569 10114 3 5 89 569 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 569 e 3 5 89 569 10115 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 9523 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 571 9523 3 5 89 571 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 571 e 3 5 89 571 9524 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 8120 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 577 8120 3 5 89 577 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 577 e 3 5 89 577 8121 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6555 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 587 6555 3 5 89 587 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 587 e 3 5 89 587 6556 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5891 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 593 5891 3 5 89 593 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 593 e 3 5 89 593 5892 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5360 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 599 5360 3 5 89 599 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 599 e 3 5 89 599 5361 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5205 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 601 5205 3 5 89 601 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 601 e 3 5 89 601 5206 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4796 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 607 4796 3 5 89 607 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 607 e 3 5 89 607 4797 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4453 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 613 4453 3 5 89 613 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 613 e 3 5 89 613 4454 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4253 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 617 4253 3 5 89 617 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 617 e 3 5 89 617 4254 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4161 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 619 4161 3 5 89 619 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 619 e 3 5 89 619 4162 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3690 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 631 3690 3 5 89 631 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 631 e 3 5 89 631 3691 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3383 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 641 3383 3 5 89 641 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 641 e 3 5 89 641 3384 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3328 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 643 3328 3 5 89 643 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 643 e 3 5 89 643 3329 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3225 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 647 3225 3 5 89 647 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 647 e 3 5 89 647 3226 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3084 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 653 3084 3 5 89 653 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 653 e 3 5 89 653 3085 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2958 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 659 2958 3 5 89 659 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 659 e 3 5 89 659 2959 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2918 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 661 2918 3 5 89 661 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 661 e 3 5 89 661 2919 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t12 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 89) (hlo : 673 ≤ d) (h : d < 821) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P673_821 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 2706 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 673 2706 3 5 89 673 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 673 e 3 5 89 673 2707 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2643 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 677 2643 3 5 89 677 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 677 e 3 5 89 677 2644 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2555 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 683 2555 3 5 89 683 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 683 e 3 5 89 683 2556 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2450 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 691 2450 3 5 89 691 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 691 e 3 5 89 691 2451 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2332 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 701 2332 3 5 89 701 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 701 e 3 5 89 701 2333 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2248 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 709 2248 3 5 89 709 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 709 e 3 5 89 709 2249 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2153 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 719 2153 3 5 89 719 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 719 e 3 5 89 719 2154 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2084 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 727 2084 3 5 89 727 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 727 e 3 5 89 727 2085 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2037 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 733 2037 3 5 89 733 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 733 e 3 5 89 733 2038 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1992 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 739 1992 3 5 89 739 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 739 e 3 5 89 739 1993 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1963 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 743 1963 3 5 89 743 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 743 e 3 5 89 743 1964 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1910 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 751 1910 3 5 89 751 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 751 e 3 5 89 751 1911 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1872 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 757 1872 3 5 89 757 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 757 e 3 5 89 757 1873 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1848 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 761 1848 3 5 89 761 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 761 e 3 5 89 761 1849 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1803 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 769 1803 3 5 89 769 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 769 e 3 5 89 769 1804 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1781 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 773 1781 3 5 89 773 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 773 e 3 5 89 773 1782 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1711 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 787 1711 3 5 89 787 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 787 e 3 5 89 787 1712 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1666 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 797 1666 3 5 89 797 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 797 e 3 5 89 797 1667 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1616 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 809 1616 3 5 89 809 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 809 e 3 5 89 809 1617 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1608 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 811 1608 3 5 89 811 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 811 e 3 5 89 811 1609 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t13 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 89) (hlo : 821 ≤ d) (h : d < 953) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P821_953 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 1570 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 821 1570 3 5 89 821 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 821 e 3 5 89 821 1571 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1562 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 823 1562 3 5 89 823 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 823 e 3 5 89 823 1563 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1548 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 827 1548 3 5 89 827 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 827 e 3 5 89 827 1549 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1541 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 829 1541 3 5 89 829 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 829 e 3 5 89 829 1542 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1508 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 839 1508 3 5 89 839 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 839 e 3 5 89 839 1509 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1465 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 853 1465 3 5 89 853 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 853 e 3 5 89 853 1466 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1453 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 857 1453 3 5 89 857 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 857 e 3 5 89 857 1454 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1447 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 859 1447 3 5 89 859 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 859 e 3 5 89 859 1448 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1436 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 863 1436 3 5 89 863 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 863 e 3 5 89 863 1437 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1399 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 877 1399 3 5 89 877 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 877 e 3 5 89 877 1400 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1389 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 881 1389 3 5 89 881 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 881 e 3 5 89 881 1390 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1384 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 883 1384 3 5 89 883 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 883 e 3 5 89 883 1385 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1374 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 887 1374 3 5 89 887 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 887 e 3 5 89 887 1375 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1329 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 907 1329 3 5 89 907 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 907 e 3 5 89 907 1330 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1320 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 911 1320 3 5 89 911 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 911 e 3 5 89 911 1321 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1304 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 919 1304 3 5 89 919 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 919 e 3 5 89 919 1305 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1284 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 929 1284 3 5 89 929 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 929 e 3 5 89 929 1285 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1269 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 937 1269 3 5 89 937 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 937 e 3 5 89 937 1270 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1262 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 941 1262 3 5 89 941 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 941 e 3 5 89 941 1263 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1251 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 947 1251 3 5 89 947 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 947 e 3 5 89 947 1252 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t14 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 89) (hlo : 953 ≤ d) (h : d < 1078) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P953_1078 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 1241 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 953 1241 3 5 89 953 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 953 e 3 5 89 953 1242 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1218 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 967 1218 3 5 89 967 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 967 e 3 5 89 967 1219 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1212 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 971 1212 3 5 89 971 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 971 e 3 5 89 971 1213 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1203 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 977 1203 3 5 89 977 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 977 e 3 5 89 977 1204 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1194 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 983 1194 3 5 89 983 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 983 e 3 5 89 983 1195 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1182 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 991 1182 3 5 89 991 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 991 e 3 5 89 991 1183 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1174 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 997 1174 3 5 89 997 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 997 e 3 5 89 997 1175 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1157 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 1009 1157 3 5 89 1009 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 1009 e 3 5 89 1009 1158 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1152 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 1013 1152 3 5 89 1013 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 1013 e 3 5 89 1013 1153 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1145 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 1019 1145 3 5 89 1019 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 1019 e 3 5 89 1019 1146 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1142 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 1021 1142 3 5 89 1021 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 1021 e 3 5 89 1021 1143 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1130 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 1031 1130 3 5 89 1031 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 1031 e 3 5 89 1031 1131 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1127 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 1033 1127 3 5 89 1033 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 1033 e 3 5 89 1033 1128 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1120 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 1039 1120 3 5 89 1039 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 1039 e 3 5 89 1039 1121 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1109 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 1049 1109 3 5 89 1049 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 1049 e 3 5 89 1049 1110 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1107 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 1051 1107 3 5 89 1051 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 1051 e 3 5 89 1051 1108 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1096 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 1061 1096 3 5 89 1061 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 1061 e 3 5 89 1061 1097 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1094 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 1063 1094 3 5 89 1063 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 1063 e 3 5 89 1063 1095 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1087 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 89 1069 1087 3 5 89 1069 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 1069 e 3 5 89 1069 1088 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t15 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 97) (hlo : 98 ≤ d) (h : d < 421) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P98_421 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ne_of_gt (lo4t1 3 5 97 101 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 103 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 107 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 109 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 113 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 127 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 131 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 137 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 139 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 149 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 151 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 157 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 163 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 167 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 173 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 179 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 181 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 191 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 193 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 197 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 199 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 211 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 223 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 227 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 229 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 233 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 239 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 241 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 251 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 257 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 263 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 269 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 271 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 277 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 281 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 283 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 293 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 307 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 311 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 313 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 317 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 331 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 337 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 347 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 349 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 353 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 97 359 e (by norm_num [H4]))
  · rcases le_or_gt e 25282 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 367 25282 3 5 97 367 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 367 e 3 5 97 367 25283 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 12033 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 373 12033 3 5 97 373 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 373 e 3 5 97 373 12034 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 7981 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 379 7981 3 5 97 379 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 379 e 3 5 97 379 7982 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6549 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 383 6549 3 5 97 383 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 383 e 3 5 97 383 6550 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5189 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 389 5189 3 5 97 389 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 389 e 3 5 97 389 5190 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4094 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 397 4094 3 5 97 397 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 397 e 3 5 97 397 4095 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3714 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 401 3714 3 5 97 401 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 401 e 3 5 97 401 3715 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3147 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 409 3147 3 5 97 409 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 409 e 3 5 97 409 3148 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2661 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 419 2661 3 5 97 419 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 419 e 3 5 97 419 2662 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t16 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 97) (hlo : 421 ≤ d) (h : d < 557) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P421_557 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 2583 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 421 2583 3 5 97 421 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 421 e 3 5 97 421 2584 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2262 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 431 2262 3 5 97 431 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 431 e 3 5 97 431 2263 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2209 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 433 2209 3 5 97 433 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 433 e 3 5 97 433 2210 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2066 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 439 2066 3 5 97 439 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 439 e 3 5 97 439 2067 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1982 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 443 1982 3 5 97 443 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 443 e 3 5 97 443 1983 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1870 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 449 1870 3 5 97 449 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 449 e 3 5 97 449 1871 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1744 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 457 1744 3 5 97 457 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 457 e 3 5 97 457 1745 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1688 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 461 1688 3 5 97 461 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 461 e 3 5 97 461 1689 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1662 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 463 1662 3 5 97 463 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 463 e 3 5 97 463 1663 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1612 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 467 1612 3 5 97 467 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 467 e 3 5 97 467 1613 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1484 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 479 1484 3 5 97 479 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 479 e 3 5 97 479 1485 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1413 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 487 1413 3 5 97 487 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 487 e 3 5 97 487 1414 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1380 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 491 1380 3 5 97 491 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 491 e 3 5 97 491 1381 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1321 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 499 1321 3 5 97 499 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 499 e 3 5 97 499 1322 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1293 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 503 1293 3 5 97 503 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 503 e 3 5 97 503 1294 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1256 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 509 1256 3 5 97 509 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 509 e 3 5 97 509 1257 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1188 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 521 1188 3 5 97 521 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 521 e 3 5 97 521 1189 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1178 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 523 1178 3 5 97 523 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 523 e 3 5 97 523 1179 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1096 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 541 1096 3 5 97 541 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 541 e 3 5 97 541 1097 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1072 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 547 1072 3 5 97 547 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 547 e 3 5 97 547 1073 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t17 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 97) (hlo : 557 ≤ d) (h : d < 673) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P557_673 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 1036 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 557 1036 3 5 97 557 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 557 e 3 5 97 557 1037 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1016 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 563 1016 3 5 97 563 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 563 e 3 5 97 563 1017 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 997 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 569 997 3 5 97 569 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 569 e 3 5 97 569 998 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 991 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 571 991 3 5 97 571 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 571 e 3 5 97 571 992 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 973 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 577 973 3 5 97 577 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 577 e 3 5 97 577 974 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 946 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 587 946 3 5 97 587 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 587 e 3 5 97 587 947 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 931 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 593 931 3 5 97 593 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 593 e 3 5 97 593 932 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 916 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 599 916 3 5 97 599 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 599 e 3 5 97 599 917 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 912 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 601 912 3 5 97 601 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 601 e 3 5 97 601 913 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 898 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 607 898 3 5 97 607 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 607 e 3 5 97 607 899 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 885 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 613 885 3 5 97 613 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 613 e 3 5 97 613 886 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 877 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 617 877 3 5 97 617 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 617 e 3 5 97 617 878 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 873 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 619 873 3 5 97 619 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 619 e 3 5 97 619 874 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 850 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 631 850 3 5 97 631 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 631 e 3 5 97 631 851 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 833 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 641 833 3 5 97 641 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 641 e 3 5 97 641 834 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 829 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 643 829 3 5 97 643 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 643 e 3 5 97 643 830 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 823 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 647 823 3 5 97 647 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 647 e 3 5 97 647 824 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 813 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 653 813 3 5 97 653 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 653 e 3 5 97 653 814 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 804 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 659 804 3 5 97 659 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 659 e 3 5 97 659 805 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 801 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 661 801 3 5 97 661 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 661 e 3 5 97 661 802 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t18 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 97) (hlo : 673 ≤ d) (h : d < 724) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P673_724 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 784 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 673 784 3 5 97 673 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 673 e 3 5 97 673 785 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 779 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 677 779 3 5 97 677 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 677 e 3 5 97 677 780 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 771 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 683 771 3 5 97 683 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 683 e 3 5 97 683 772 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 761 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 691 761 3 5 97 691 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 691 e 3 5 97 691 762 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 749 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 701 749 3 5 97 701 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 701 e 3 5 97 701 750 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 740 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 709 740 3 5 97 709 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 709 e 3 5 97 709 741 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 730 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 97 719 730 3 5 97 719 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 719 e 3 5 97 719 731 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t19 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 101) (hlo : 102 ≤ d) (h : d < 389) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P102_389 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ne_of_gt (lo4t1 3 5 101 103 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 107 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 109 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 113 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 127 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 131 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 137 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 139 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 149 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 151 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 157 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 163 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 167 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 173 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 179 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 181 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 191 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 193 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 197 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 199 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 211 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 223 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 227 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 229 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 233 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 239 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 241 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 251 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 257 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 263 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 269 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 271 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 277 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 281 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 283 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 293 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 307 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 311 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 101 313 e (by norm_num [H4]))
  · rcases le_or_gt e 89068 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 317 89068 3 5 101 317 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 317 e 3 5 101 317 89069 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6959 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 331 6959 3 5 101 331 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 331 e 3 5 101 331 6960 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5073 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 337 5073 3 5 101 337 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 337 e 3 5 101 337 5074 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3545 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 347 3545 3 5 101 347 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 347 e 3 5 101 347 3546 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3350 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 349 3350 3 5 101 349 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 349 e 3 5 101 349 3351 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3023 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 353 3023 3 5 101 353 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 353 e 3 5 101 353 3024 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2646 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 359 2646 3 5 101 359 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 359 e 3 5 101 359 2647 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2282 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 367 2282 3 5 101 367 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 367 e 3 5 101 367 2283 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2075 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 373 2075 3 5 101 373 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 373 e 3 5 101 373 2076 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1908 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 379 1908 3 5 101 379 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 379 e 3 5 101 379 1909 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1813 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 383 1813 3 5 101 383 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 383 e 3 5 101 383 1814 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t20 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 101) (hlo : 389 ≤ d) (h : d < 503) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P389_503 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 1690 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 389 1690 3 5 101 389 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 389 e 3 5 101 389 1691 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1555 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 397 1555 3 5 101 397 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 397 e 3 5 101 397 1556 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1496 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 401 1496 3 5 101 401 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 401 e 3 5 101 401 1497 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1395 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 409 1395 3 5 101 409 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 409 e 3 5 101 409 1396 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1290 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 419 1290 3 5 101 419 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 419 e 3 5 101 419 1291 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1272 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 421 1272 3 5 101 421 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 421 e 3 5 101 421 1273 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1189 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 431 1189 3 5 101 431 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 431 e 3 5 101 431 1190 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1174 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 433 1174 3 5 101 433 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 433 e 3 5 101 433 1175 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1132 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 439 1132 3 5 101 439 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 439 e 3 5 101 439 1133 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1106 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 443 1106 3 5 101 443 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 443 e 3 5 101 443 1107 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1071 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 449 1071 3 5 101 449 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 449 e 3 5 101 449 1072 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1028 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 457 1028 3 5 101 457 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 457 e 3 5 101 457 1029 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1008 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 461 1008 3 5 101 461 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 461 e 3 5 101 461 1009 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 999 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 463 999 3 5 101 463 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 463 e 3 5 101 463 1000 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 981 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 467 981 3 5 101 467 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 467 e 3 5 101 467 982 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 932 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 479 932 3 5 101 479 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 479 e 3 5 101 479 933 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 903 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 487 903 3 5 101 487 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 487 e 3 5 101 487 904 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 889 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 491 889 3 5 101 491 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 491 e 3 5 101 491 890 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 864 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 499 864 3 5 101 499 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 499 e 3 5 101 499 865 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t21 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 101) (hlo : 503 ≤ d) (h : d < 631) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P503_631 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 853 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 503 853 3 5 101 503 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 503 e 3 5 101 503 854 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 836 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 509 836 3 5 101 509 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 509 e 3 5 101 509 837 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 805 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 521 805 3 5 101 521 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 521 e 3 5 101 521 806 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 801 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 523 801 3 5 101 523 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 523 e 3 5 101 523 802 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 762 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 541 762 3 5 101 541 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 541 e 3 5 101 541 763 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 750 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 547 750 3 5 101 547 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 547 e 3 5 101 547 751 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 732 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 557 732 3 5 101 557 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 557 e 3 5 101 557 733 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 722 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 563 722 3 5 101 563 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 563 e 3 5 101 563 723 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 713 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 569 713 3 5 101 569 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 569 e 3 5 101 569 714 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 709 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 571 709 3 5 101 571 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 571 e 3 5 101 571 710 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 700 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 577 700 3 5 101 577 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 577 e 3 5 101 577 701 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 686 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 587 686 3 5 101 587 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 587 e 3 5 101 587 687 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 678 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 593 678 3 5 101 593 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 593 e 3 5 101 593 679 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 670 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 599 670 3 5 101 599 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 599 e 3 5 101 599 671 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 668 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 601 668 3 5 101 601 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 601 e 3 5 101 601 669 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 661 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 607 661 3 5 101 607 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 607 e 3 5 101 607 662 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 654 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 613 654 3 5 101 613 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 613 e 3 5 101 613 655 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 649 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 617 649 3 5 101 617 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 617 e 3 5 101 617 650 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 647 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 619 647 3 5 101 619 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 619 e 3 5 101 619 648 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t22 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 101) (hlo : 631 ≤ d) (h : d < 632) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P631_632 d hd hlo h with rfl
  · rcases le_or_gt e 634 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 101 631 634 3 5 101 631 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 631 e 3 5 101 631 635 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t23 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 103) (hlo : 104 ≤ d) (h : d < 379) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P104_379 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ne_of_gt (lo4t1 3 5 103 107 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 109 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 113 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 127 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 131 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 137 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 139 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 149 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 151 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 157 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 163 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 167 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 173 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 179 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 181 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 191 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 193 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 197 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 199 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 211 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 223 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 227 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 229 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 233 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 239 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 241 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 251 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 257 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 263 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 269 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 271 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 277 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 281 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 283 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 103 293 e (by norm_num [H4]))
  · rcases le_or_gt e 10307 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 307 10307 3 5 103 307 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 307 e 3 5 103 307 10308 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 7215 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 311 7215 3 5 103 311 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 311 e 3 5 103 311 7216 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6289 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 313 6289 3 5 103 313 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 313 e 3 5 103 313 6290 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5024 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 317 5024 3 5 103 317 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 317 e 3 5 103 317 5025 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3016 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 331 3016 3 5 103 331 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 331 e 3 5 103 331 3017 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2597 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 337 2597 3 5 103 337 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 337 e 3 5 103 337 2598 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2127 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 347 2127 3 5 103 347 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 347 e 3 5 103 347 2128 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2055 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 349 2055 3 5 103 349 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 349 e 3 5 103 349 2056 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1928 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 353 1928 3 5 103 353 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 353 e 3 5 103 353 1929 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1767 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 359 1767 3 5 103 359 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 359 e 3 5 103 359 1768 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1597 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 367 1597 3 5 103 367 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 367 e 3 5 103 367 1598 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1493 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 373 1493 3 5 103 373 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 373 e 3 5 103 373 1494 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t24 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 103) (hlo : 379 ≤ d) (h : d < 491) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P379_491 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 1404 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 379 1404 3 5 103 379 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 379 e 3 5 103 379 1405 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1352 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 383 1352 3 5 103 383 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 383 e 3 5 103 383 1353 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1282 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 389 1282 3 5 103 389 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 389 e 3 5 103 389 1283 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1203 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 397 1203 3 5 103 397 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 397 e 3 5 103 397 1204 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1168 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 401 1168 3 5 103 401 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 401 e 3 5 103 401 1169 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1105 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 409 1105 3 5 103 409 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 409 e 3 5 103 409 1106 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1038 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 419 1038 3 5 103 419 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 419 e 3 5 103 419 1039 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1026 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 421 1026 3 5 103 421 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 421 e 3 5 103 421 1027 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 971 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 431 971 3 5 103 431 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 431 e 3 5 103 431 972 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 961 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 433 961 3 5 103 433 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 433 e 3 5 103 433 962 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 933 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 439 933 3 5 103 439 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 439 e 3 5 103 439 934 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 915 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 443 915 3 5 103 443 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 443 e 3 5 103 443 916 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 891 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 449 891 3 5 103 449 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 449 e 3 5 103 449 892 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 861 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 457 861 3 5 103 457 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 457 e 3 5 103 457 862 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 847 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 461 847 3 5 103 461 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 461 e 3 5 103 461 848 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 841 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 463 841 3 5 103 463 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 463 e 3 5 103 463 842 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 828 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 467 828 3 5 103 467 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 467 e 3 5 103 467 829 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 793 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 479 793 3 5 103 479 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 479 e 3 5 103 479 794 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 772 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 487 772 3 5 103 487 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 487 e 3 5 103 487 773 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t25 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 103) (hlo : 491 ≤ d) (h : d < 597) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P491_597 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 762 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 491 762 3 5 103 491 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 491 e 3 5 103 491 763 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 743 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 499 743 3 5 103 499 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 499 e 3 5 103 499 744 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 735 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 503 735 3 5 103 503 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 503 e 3 5 103 503 736 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 722 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 509 722 3 5 103 509 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 509 e 3 5 103 509 723 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 699 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 521 699 3 5 103 521 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 521 e 3 5 103 521 700 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 696 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 523 696 3 5 103 523 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 523 e 3 5 103 523 697 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 666 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 541 666 3 5 103 541 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 541 e 3 5 103 541 667 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 657 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 547 657 3 5 103 547 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 547 e 3 5 103 547 658 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 643 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 557 643 3 5 103 557 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 557 e 3 5 103 557 644 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 636 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 563 636 3 5 103 563 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 563 e 3 5 103 563 637 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 628 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 569 628 3 5 103 569 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 569 e 3 5 103 569 629 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 626 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 571 626 3 5 103 571 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 571 e 3 5 103 571 627 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 619 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 577 619 3 5 103 577 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 577 e 3 5 103 577 620 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 608 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 587 608 3 5 103 587 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 587 e 3 5 103 587 609 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 601 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 103 593 601 3 5 103 593 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 593 e 3 5 103 593 602 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t26 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 107) (hlo : 108 ≤ d) (h : d < 353) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P108_353 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ne_of_gt (lo4t1 3 5 107 109 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 113 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 127 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 131 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 137 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 139 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 149 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 151 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 157 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 163 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 167 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 173 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 179 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 181 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 191 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 193 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 197 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 199 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 211 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 223 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 227 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 229 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 233 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 239 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 241 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 251 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 257 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 263 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 107 269 e (by norm_num [H4]))
  · rcases le_or_gt e 44294 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 271 44294 3 5 107 271 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 271 e 3 5 107 271 44295 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 9821 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 277 9821 3 5 107 277 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 277 e 3 5 107 277 9822 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6545 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 281 6545 3 5 107 281 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 281 e 3 5 107 281 6546 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5626 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 283 5626 3 5 107 283 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 283 e 3 5 107 283 5627 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3362 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 293 3362 3 5 107 293 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 293 e 3 5 107 293 3363 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2212 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 307 2212 3 5 107 307 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 307 e 3 5 107 307 2213 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2026 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 311 2026 3 5 107 311 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 311 e 3 5 107 311 2027 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1945 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 313 1945 3 5 107 313 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 313 e 3 5 107 313 1946 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1805 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 317 1805 3 5 107 317 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 317 e 3 5 107 317 1806 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1456 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 331 1456 3 5 107 331 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 331 e 3 5 107 331 1457 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1351 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 337 1351 3 5 107 337 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 337 e 3 5 107 337 1352 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1211 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 347 1211 3 5 107 347 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 347 e 3 5 107 347 1212 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1188 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 349 1188 3 5 107 349 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 349 e 3 5 107 349 1189 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t27 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 107) (hlo : 353 ≤ d) (h : d < 463) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P353_463 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 1144 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 353 1144 3 5 107 353 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 353 e 3 5 107 353 1145 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1085 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 359 1085 3 5 107 359 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 359 e 3 5 107 359 1086 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1018 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 367 1018 3 5 107 367 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 367 e 3 5 107 367 1019 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 975 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 373 975 3 5 107 373 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 373 e 3 5 107 373 976 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 936 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 379 936 3 5 107 379 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 379 e 3 5 107 379 937 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 913 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 383 913 3 5 107 383 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 383 e 3 5 107 383 914 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 881 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 389 881 3 5 107 389 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 389 e 3 5 107 389 882 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 842 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 397 842 3 5 107 397 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 397 e 3 5 107 397 843 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 825 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 401 825 3 5 107 401 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 401 e 3 5 107 401 826 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 793 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 409 793 3 5 107 409 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 409 e 3 5 107 409 794 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 758 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 419 758 3 5 107 419 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 419 e 3 5 107 419 759 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 751 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 421 751 3 5 107 421 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 421 e 3 5 107 421 752 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 722 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 431 722 3 5 107 431 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 431 e 3 5 107 431 723 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 716 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 433 716 3 5 107 433 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 433 e 3 5 107 433 717 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 700 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 439 700 3 5 107 439 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 439 e 3 5 107 439 701 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 690 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 443 690 3 5 107 443 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 443 e 3 5 107 443 691 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 676 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 449 676 3 5 107 449 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 449 e 3 5 107 449 677 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 659 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 457 659 3 5 107 457 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 457 e 3 5 107 457 660 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 651 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 461 651 3 5 107 461 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 461 e 3 5 107 461 652 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t28 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 107) (hlo : 463 ≤ d) (h : d < 539) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P463_539 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 647 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 463 647 3 5 107 463 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 463 e 3 5 107 463 648 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 639 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 467 639 3 5 107 467 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 467 e 3 5 107 467 640 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 618 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 479 618 3 5 107 479 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 479 e 3 5 107 479 619 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 605 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 487 605 3 5 107 487 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 487 e 3 5 107 487 606 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 599 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 491 599 3 5 107 491 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 491 e 3 5 107 491 600 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 588 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 499 588 3 5 107 499 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 499 e 3 5 107 499 589 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 582 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 503 582 3 5 107 503 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 503 e 3 5 107 503 583 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 574 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 509 574 3 5 107 509 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 509 e 3 5 107 509 575 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 560 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 521 560 3 5 107 521 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 521 e 3 5 107 521 561 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 557 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 107 523 557 3 5 107 523 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 523 e 3 5 107 523 558 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t29 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 109) (hlo : 110 ≤ d) (h : d < 349) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P110_349 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ne_of_gt (lo4t1 3 5 109 113 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 127 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 131 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 137 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 139 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 149 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 151 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 157 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 163 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 167 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 173 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 179 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 181 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 191 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 193 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 197 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 199 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 211 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 223 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 227 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 229 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 233 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 239 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 241 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 251 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 109 257 e (by norm_num [H4]))
  · rcases le_or_gt e 12653 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 263 12653 3 5 109 263 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 263 e 3 5 109 263 12654 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6131 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 269 6131 3 5 109 269 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 269 e 3 5 109 269 6132 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 5255 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 271 5255 3 5 109 271 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 271 e 3 5 109 271 5256 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3709 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 277 3709 3 5 109 277 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 277 e 3 5 109 277 3710 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3119 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 281 3119 3 5 109 281 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 281 e 3 5 109 281 3120 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2894 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 283 2894 3 5 109 283 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 283 e 3 5 109 283 2895 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2149 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 293 2149 3 5 109 293 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 293 e 3 5 109 293 2150 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1613 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 307 1613 3 5 109 307 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 307 e 3 5 109 307 1614 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1511 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 311 1511 3 5 109 311 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 311 e 3 5 109 311 1512 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1466 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 313 1466 3 5 109 313 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 313 e 3 5 109 313 1467 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1385 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 317 1385 3 5 109 317 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 317 e 3 5 109 317 1386 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1170 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 331 1170 3 5 109 331 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 331 e 3 5 109 331 1171 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1101 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 337 1101 3 5 109 337 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 337 e 3 5 109 337 1102 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1006 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 347 1006 3 5 109 347 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 347 e 3 5 109 347 1007 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t30 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 109) (hlo : 349 ≤ d) (h : d < 461) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P349_461 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 990 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 349 990 3 5 109 349 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 349 e 3 5 109 349 991 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 959 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 353 959 3 5 109 353 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 353 e 3 5 109 353 960 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 918 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 359 918 3 5 109 359 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 359 e 3 5 109 359 919 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 869 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 367 869 3 5 109 367 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 367 e 3 5 109 367 870 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 838 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 373 838 3 5 109 373 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 373 e 3 5 109 373 839 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 809 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 379 809 3 5 109 379 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 379 e 3 5 109 379 810 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 791 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 383 791 3 5 109 383 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 383 e 3 5 109 383 792 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 767 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 389 767 3 5 109 389 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 389 e 3 5 109 389 768 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 738 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 397 738 3 5 109 397 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 397 e 3 5 109 397 739 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 724 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 401 724 3 5 109 401 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 401 e 3 5 109 401 725 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 700 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 409 700 3 5 109 409 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 409 e 3 5 109 409 701 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 672 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 419 672 3 5 109 419 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 419 e 3 5 109 419 673 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 667 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 421 667 3 5 109 421 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 421 e 3 5 109 421 668 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 643 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 431 643 3 5 109 431 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 431 e 3 5 109 431 644 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 639 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 433 639 3 5 109 433 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 433 e 3 5 109 433 640 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 626 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 439 626 3 5 109 439 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 439 e 3 5 109 439 627 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 618 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 443 618 3 5 109 443 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 443 e 3 5 109 443 619 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 607 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 449 607 3 5 109 449 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 449 e 3 5 109 449 608 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 593 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 457 593 3 5 109 457 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 457 e 3 5 109 457 594 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t31 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 109) (hlo : 461 ≤ d) (h : d < 516) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P461_516 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 586 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 461 586 3 5 109 461 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 461 e 3 5 109 461 587 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 583 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 463 583 3 5 109 463 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 463 e 3 5 109 463 584 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 577 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 467 577 3 5 109 467 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 467 e 3 5 109 467 578 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 560 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 479 560 3 5 109 479 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 479 e 3 5 109 479 561 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 549 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 487 549 3 5 109 487 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 487 e 3 5 109 487 550 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 544 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 491 544 3 5 109 491 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 491 e 3 5 109 491 545 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 535 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 499 535 3 5 109 499 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 499 e 3 5 109 499 536 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 530 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 503 530 3 5 109 503 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 503 e 3 5 109 503 531 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 524 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 109 509 524 3 5 109 509 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 509 e 3 5 109 509 525 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t32 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 113) (hlo : 114 ≤ d) (h : d < 331) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P114_331 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ne_of_gt (lo4t1 3 5 113 127 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 113 131 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 113 137 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 113 139 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 113 149 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 113 151 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 113 157 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 113 163 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 113 167 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 113 173 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 113 179 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 113 181 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 113 191 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 113 193 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 113 197 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 113 199 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 113 211 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 113 223 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 113 227 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 113 229 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 113 233 e (by norm_num [H4]))
  · rcases le_or_gt e 53724 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 239 53724 3 5 113 239 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 239 e 3 5 113 239 53725 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 18871 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 241 18871 3 5 113 241 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 241 e 3 5 113 241 18872 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4613 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 251 4613 3 5 113 251 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 251 e 3 5 113 251 4614 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3237 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 257 3237 3 5 113 257 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 257 e 3 5 113 257 3238 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2519 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 263 2519 3 5 113 263 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 263 e 3 5 113 263 2520 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2078 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 269 2078 3 5 113 269 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 269 e 3 5 113 269 2079 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1967 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 271 1967 3 5 113 271 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 271 e 3 5 113 271 1968 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1701 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 277 1701 3 5 113 277 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 277 e 3 5 113 277 1702 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1565 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 281 1565 3 5 113 281 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 281 e 3 5 113 281 1566 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1506 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 283 1506 3 5 113 283 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 283 e 3 5 113 283 1507 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1276 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 293 1276 3 5 113 293 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 293 e 3 5 113 293 1277 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1065 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 307 1065 3 5 113 307 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 307 e 3 5 113 307 1066 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1020 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 311 1020 3 5 113 311 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 311 e 3 5 113 311 1021 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 999 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 313 999 3 5 113 313 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 313 e 3 5 113 313 1000 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 961 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 317 961 3 5 113 317 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 317 e 3 5 113 317 962 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t33 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 113) (hlo : 331 ≤ d) (h : d < 443) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P331_443 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 852 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 331 852 3 5 113 331 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 331 e 3 5 113 331 853 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 815 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 337 815 3 5 113 337 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 337 e 3 5 113 337 816 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 762 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 347 762 3 5 113 347 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 347 e 3 5 113 347 763 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 752 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 349 752 3 5 113 349 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 349 e 3 5 113 349 753 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 734 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 353 734 3 5 113 353 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 353 e 3 5 113 353 735 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 710 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 359 710 3 5 113 359 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 359 e 3 5 113 359 711 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 681 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 367 681 3 5 113 367 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 367 e 3 5 113 367 682 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 661 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 373 661 3 5 113 373 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 373 e 3 5 113 373 662 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 643 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 379 643 3 5 113 379 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 379 e 3 5 113 379 644 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 632 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 383 632 3 5 113 383 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 383 e 3 5 113 383 633 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 616 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 389 616 3 5 113 389 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 389 e 3 5 113 389 617 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 597 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 397 597 3 5 113 397 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 397 e 3 5 113 397 598 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 588 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 401 588 3 5 113 401 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 401 e 3 5 113 401 589 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 572 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 409 572 3 5 113 409 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 409 e 3 5 113 409 573 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 553 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 419 553 3 5 113 419 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 419 e 3 5 113 419 554 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 550 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 421 550 3 5 113 421 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 421 e 3 5 113 421 551 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 534 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 431 534 3 5 113 431 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 431 e 3 5 113 431 535 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 531 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 433 531 3 5 113 433 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 433 e 3 5 113 433 532 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 522 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 439 522 3 5 113 439 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 439 e 3 5 113 439 523 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t34 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 113) (hlo : 443 ≤ d) (h : d < 477) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P443_477 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 516 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 443 516 3 5 113 443 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 443 e 3 5 113 443 517 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 508 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 449 508 3 5 113 449 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 449 e 3 5 113 449 509 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 498 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 457 498 3 5 113 457 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 457 e 3 5 113 457 499 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 494 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 461 494 3 5 113 461 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 461 e 3 5 113 461 495 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 492 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 463 492 3 5 113 463 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 463 e 3 5 113 463 493 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 487 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 113 467 487 3 5 113 467 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 467 e 3 5 113 467 488 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t35 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 127) (hlo : 128 ≤ d) (h : d < 283) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P128_283 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ne_of_gt (lo4t1 3 5 127 131 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 127 137 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 127 139 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 127 149 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 127 151 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 127 157 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 127 163 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 127 167 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 127 173 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 127 179 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 127 181 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 127 191 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 127 193 e (by norm_num [H4]))
  · rcases le_or_gt e 10811 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 197 10811 3 5 127 197 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 197 e 3 5 127 197 10812 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 6997 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 199 6997 3 5 127 199 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 199 e 3 5 127 199 6998 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2350 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 211 2350 3 5 127 211 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 211 e 3 5 127 211 2351 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1474 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 223 1474 3 5 127 223 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 223 e 3 5 127 223 1475 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1322 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 227 1322 3 5 127 227 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 227 e 3 5 127 227 1323 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1258 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 229 1258 3 5 127 229 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 229 e 3 5 127 229 1259 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1150 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 233 1150 3 5 127 233 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 233 e 3 5 127 233 1151 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1024 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 239 1024 3 5 127 239 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 239 e 3 5 127 239 1025 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 989 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 241 989 3 5 127 241 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 241 e 3 5 127 241 990 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 851 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 251 851 3 5 127 251 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 251 e 3 5 127 251 852 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 789 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 257 789 3 5 127 257 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 257 e 3 5 127 257 790 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 738 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 263 738 3 5 127 263 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 263 e 3 5 127 263 739 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 694 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 269 694 3 5 127 269 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 269 e 3 5 127 269 695 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 681 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 271 681 3 5 127 271 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 271 e 3 5 127 271 682 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 646 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 277 646 3 5 127 277 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 277 e 3 5 127 277 647 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 626 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 281 626 3 5 127 281 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 281 e 3 5 127 281 627 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t36 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 127) (hlo : 283 ≤ d) (h : d < 388) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P283_388 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 616 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 283 616 3 5 127 283 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 283 e 3 5 127 283 617 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 573 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 293 573 3 5 127 293 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 293 e 3 5 127 293 574 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 527 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 307 527 3 5 127 307 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 307 e 3 5 127 307 528 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 515 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 311 515 3 5 127 311 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 311 e 3 5 127 311 516 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 510 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 313 510 3 5 127 313 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 313 e 3 5 127 313 511 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 500 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 317 500 3 5 127 317 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 317 e 3 5 127 317 501 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 468 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 331 468 3 5 127 331 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 331 e 3 5 127 331 469 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 457 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 337 457 3 5 127 337 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 337 e 3 5 127 337 458 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 440 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 347 440 3 5 127 347 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 347 e 3 5 127 347 441 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 436 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 349 436 3 5 127 349 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 349 e 3 5 127 349 437 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 430 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 353 430 3 5 127 353 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 353 e 3 5 127 353 431 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 422 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 359 422 3 5 127 359 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 359 e 3 5 127 359 423 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 411 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 367 411 3 5 127 367 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 367 e 3 5 127 367 412 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 404 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 373 404 3 5 127 373 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 373 e 3 5 127 373 405 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 397 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 379 397 3 5 127 379 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 379 e 3 5 127 379 398 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 393 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 127 383 393 3 5 127 383 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 383 e 3 5 127 383 394 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t37 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 131) (hlo : 132 ≤ d) (h : d < 281) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P132_281 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ne_of_gt (lo4t1 3 5 131 137 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 131 139 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 131 149 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 131 151 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 131 157 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 131 163 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 131 167 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 131 173 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 131 179 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 131 181 e (by norm_num [H4]))
  · rcases le_or_gt e 5848 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 191 5848 3 5 131 191 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 191 e 3 5 131 191 5849 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4452 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 193 4452 3 5 131 193 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 193 e 3 5 131 193 4453 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3043 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 197 3043 3 5 131 197 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 197 e 3 5 131 197 3044 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2638 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 199 2638 3 5 131 199 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 199 e 3 5 131 199 2639 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1511 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 211 1511 3 5 131 211 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 211 e 3 5 131 211 1512 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1093 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 223 1093 3 5 131 223 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 223 e 3 5 131 223 1094 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1007 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 227 1007 3 5 131 227 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 227 e 3 5 131 227 1008 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 969 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 229 969 3 5 131 229 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 229 e 3 5 131 229 970 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 904 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 233 904 3 5 131 233 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 233 e 3 5 131 233 905 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 824 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 239 824 3 5 131 239 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 239 e 3 5 131 239 825 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 802 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 241 802 3 5 131 241 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 241 e 3 5 131 241 803 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 708 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 251 708 3 5 131 251 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 251 e 3 5 131 251 709 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 665 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 257 665 3 5 131 257 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 257 e 3 5 131 257 666 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 628 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 263 628 3 5 131 263 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 263 e 3 5 131 263 629 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 596 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 269 596 3 5 131 269 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 269 e 3 5 131 269 597 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 587 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 271 587 3 5 131 271 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 271 e 3 5 131 271 588 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 560 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 277 560 3 5 131 277 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 277 e 3 5 131 277 561 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t38 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 131) (hlo : 281 ≤ d) (h : d < 370) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P281_370 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 545 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 281 545 3 5 131 281 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 281 e 3 5 131 281 546 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 537 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 283 537 3 5 131 283 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 283 e 3 5 131 283 538 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 505 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 293 505 3 5 131 293 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 293 e 3 5 131 293 506 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 468 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 307 468 3 5 131 307 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 307 e 3 5 131 307 469 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 459 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 311 459 3 5 131 311 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 311 e 3 5 131 311 460 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 455 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 313 455 3 5 131 313 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 313 e 3 5 131 313 456 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 447 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 317 447 3 5 131 317 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 317 e 3 5 131 317 448 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 421 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 331 421 3 5 131 331 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 331 e 3 5 131 331 422 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 412 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 337 412 3 5 131 337 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 337 e 3 5 131 337 413 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 398 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 347 398 3 5 131 347 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 347 e 3 5 131 347 399 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 395 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 349 395 3 5 131 349 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 349 e 3 5 131 349 396 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 390 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 353 390 3 5 131 353 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 353 e 3 5 131 353 391 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 383 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 359 383 3 5 131 359 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 359 e 3 5 131 359 384 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 375 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 131 367 375 3 5 131 367 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 367 e 3 5 131 367 376 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t39 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 137) (hlo : 138 ≤ d) (h : d < 277) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P138_277 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ne_of_gt (lo4t1 3 5 137 139 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 137 149 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 137 151 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 137 157 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 137 163 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 137 167 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 137 173 e (by norm_num [H4]))
  · rcases le_or_gt e 6540 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 179 6540 3 5 137 179 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 179 e 3 5 137 179 6541 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 4676 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 181 4676 3 5 137 181 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 181 e 3 5 137 181 4677 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2001 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 191 2001 3 5 137 191 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 191 e 3 5 137 191 2002 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1807 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 193 1807 3 5 137 193 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 193 e 3 5 137 193 1808 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1521 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 197 1521 3 5 137 197 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 197 e 3 5 137 197 1522 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1412 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 199 1412 3 5 137 199 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 199 e 3 5 137 199 1413 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1009 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 211 1009 3 5 137 211 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 211 e 3 5 137 211 1010 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 804 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 223 804 3 5 137 223 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 223 e 3 5 137 223 805 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 756 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 227 756 3 5 137 227 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 227 e 3 5 137 227 757 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 735 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 229 735 3 5 137 229 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 229 e 3 5 137 229 736 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 697 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 233 697 3 5 137 233 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 233 e 3 5 137 233 698 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 648 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 239 648 3 5 137 239 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 239 e 3 5 137 239 649 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 634 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 241 634 3 5 137 241 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 241 e 3 5 137 241 635 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 574 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 251 574 3 5 137 251 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 251 e 3 5 137 251 575 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 545 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 257 545 3 5 137 257 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 257 e 3 5 137 257 546 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 520 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 263 520 3 5 137 263 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 263 e 3 5 137 263 521 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 498 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 269 498 3 5 137 269 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 269 e 3 5 137 269 499 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 491 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 271 491 3 5 137 271 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 271 e 3 5 137 271 492 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t40 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 137) (hlo : 277 ≤ d) (h : d < 349) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P277_349 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 473 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 277 473 3 5 137 277 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 277 e 3 5 137 277 474 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 462 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 281 462 3 5 137 281 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 281 e 3 5 137 281 463 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 456 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 283 456 3 5 137 283 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 283 e 3 5 137 283 457 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 433 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 293 433 3 5 137 293 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 293 e 3 5 137 293 434 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 405 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 307 405 3 5 137 307 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 307 e 3 5 137 307 406 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 398 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 311 398 3 5 137 311 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 311 e 3 5 137 311 399 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 395 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 313 395 3 5 137 313 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 313 e 3 5 137 313 396 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 389 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 317 389 3 5 137 317 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 317 e 3 5 137 317 390 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 370 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 331 370 3 5 137 331 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 331 e 3 5 137 331 371 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 363 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 337 363 3 5 137 337 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 337 e 3 5 137 337 364 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 352 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 137 347 352 3 5 137 347 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 347 e 3 5 137 347 353 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t41 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 139) (hlo : 140 ≤ d) (h : d < 271) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P140_271 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ne_of_gt (lo4t1 3 5 139 149 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 139 151 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 139 157 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 139 163 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 139 167 e (by norm_num [H4]))
  · rcases le_or_gt e 15394 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 173 15394 3 5 139 173 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 173 e 3 5 139 173 15395 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3904 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 179 3904 3 5 139 179 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 179 e 3 5 139 179 3905 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3153 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 181 3153 3 5 139 181 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 181 e 3 5 139 181 3154 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1658 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 191 1658 3 5 139 191 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 191 e 3 5 139 191 1659 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1523 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 193 1523 3 5 139 193 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 193 e 3 5 139 193 1524 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1314 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 197 1314 3 5 139 197 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 197 e 3 5 139 197 1315 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1232 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 199 1232 3 5 139 199 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 199 e 3 5 139 199 1233 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 913 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 211 913 3 5 139 211 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 211 e 3 5 139 211 914 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 742 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 223 742 3 5 139 223 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 223 e 3 5 139 223 743 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 701 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 227 701 3 5 139 227 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 227 e 3 5 139 227 702 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 683 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 229 683 3 5 139 229 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 229 e 3 5 139 229 684 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 650 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 233 650 3 5 139 233 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 233 e 3 5 139 233 651 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 607 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 239 607 3 5 139 239 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 239 e 3 5 139 239 608 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 595 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 241 595 3 5 139 241 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 241 e 3 5 139 241 596 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 542 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 251 542 3 5 139 251 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 251 e 3 5 139 251 543 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 516 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 257 516 3 5 139 257 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 257 e 3 5 139 257 517 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 493 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 263 493 3 5 139 263 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 263 e 3 5 139 263 494 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 474 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 269 474 3 5 139 269 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 269 e 3 5 139 269 475 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t42 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 139) (hlo : 271 ≤ d) (h : d < 343) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P271_343 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 467 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 271 467 3 5 139 271 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 271 e 3 5 139 271 468 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 451 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 277 451 3 5 139 277 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 277 e 3 5 139 277 452 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 440 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 281 440 3 5 139 281 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 281 e 3 5 139 281 441 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 436 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 283 436 3 5 139 283 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 283 e 3 5 139 283 437 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 414 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 293 414 3 5 139 293 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 293 e 3 5 139 293 415 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 389 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 307 389 3 5 139 307 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 307 e 3 5 139 307 390 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 383 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 311 383 3 5 139 311 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 311 e 3 5 139 311 384 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 380 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 313 380 3 5 139 313 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 313 e 3 5 139 313 381 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 374 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 317 374 3 5 139 317 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 317 e 3 5 139 317 375 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 356 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 331 356 3 5 139 331 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 331 e 3 5 139 331 357 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 349 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 139 337 349 3 5 139 337 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 337 e 3 5 139 337 350 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t43 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 149) (hlo : 150 ≤ d) (h : d < 269) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P150_269 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ne_of_gt (lo4t1 3 5 149 151 e (by norm_num [H4]))
  · exact ne_of_gt (lo4t1 3 5 149 157 e (by norm_num [H4]))
  · rcases le_or_gt e 5256 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 163 5256 3 5 149 163 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 163 e 3 5 149 163 5257 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2984 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 167 2984 3 5 149 167 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 167 e 3 5 149 167 2985 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1851 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 173 1851 3 5 149 173 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 173 e 3 5 149 173 1852 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1367 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 179 1367 3 5 149 179 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 179 e 3 5 149 179 1368 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1261 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 181 1261 3 5 149 181 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 181 e 3 5 149 181 1262 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 927 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 191 927 3 5 149 191 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 191 e 3 5 149 191 928 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 883 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 193 883 3 5 149 193 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 193 e 3 5 149 193 884 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 808 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 197 808 3 5 149 197 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 197 e 3 5 149 197 809 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 776 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 199 776 3 5 149 199 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 199 e 3 5 149 199 777 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 636 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 211 636 3 5 149 211 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 211 e 3 5 149 211 637 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 548 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 223 548 3 5 149 223 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 223 e 3 5 149 223 549 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 525 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 227 525 3 5 149 227 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 227 e 3 5 149 227 526 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 515 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 229 515 3 5 149 229 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 229 e 3 5 149 229 516 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 496 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 233 496 3 5 149 233 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 233 e 3 5 149 233 497 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 471 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 239 471 3 5 149 239 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 239 e 3 5 149 239 472 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 463 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 241 463 3 5 149 241 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 241 e 3 5 149 241 464 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 430 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 251 430 3 5 149 251 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 251 e 3 5 149 251 431 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 414 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 257 414 3 5 149 257 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 257 e 3 5 149 257 415 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 399 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 263 399 3 5 149 263 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 263 e 3 5 149 263 400 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t44 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 149) (hlo : 269 ≤ d) (h : d < 317) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P269_317 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 386 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 269 386 3 5 149 269 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 269 e 3 5 149 269 387 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 382 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 271 382 3 5 149 271 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 271 e 3 5 149 271 383 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 371 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 277 371 3 5 149 277 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 277 e 3 5 149 277 372 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 364 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 281 364 3 5 149 281 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 281 e 3 5 149 281 365 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 360 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 283 360 3 5 149 283 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 283 e 3 5 149 283 361 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 345 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 293 345 3 5 149 293 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 293 e 3 5 149 293 346 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 328 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 307 328 3 5 149 307 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 307 e 3 5 149 307 329 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 323 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 311 323 3 5 149 311 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 311 e 3 5 149 311 324 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 321 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 149 313 321 3 5 149 313 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 313 e 3 5 149 313 322 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t45 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 151) (hlo : 152 ≤ d) (h : d < 263) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P152_263 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 21403 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 157 21403 3 5 151 157 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 157 e 3 5 151 157 21404 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 3600 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 163 3600 3 5 151 163 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 163 e 3 5 151 163 3601 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 2365 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 167 2365 3 5 151 167 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 167 e 3 5 151 167 2366 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1593 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 173 1593 3 5 151 173 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 173 e 3 5 151 173 1594 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1220 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 179 1220 3 5 151 179 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 179 e 3 5 151 179 1221 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1136 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 181 1136 3 5 151 181 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 181 e 3 5 151 181 1137 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 857 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 191 857 3 5 151 191 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 191 e 3 5 151 191 858 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 819 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 193 819 3 5 151 193 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 193 e 3 5 151 193 820 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 755 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 197 755 3 5 151 197 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 197 e 3 5 151 197 756 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 727 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 199 727 3 5 151 199 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 199 e 3 5 151 199 728 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 603 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 211 603 3 5 151 211 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 211 e 3 5 151 211 604 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 523 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 223 523 3 5 151 223 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 223 e 3 5 151 223 524 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 502 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 227 502 3 5 151 227 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 227 e 3 5 151 227 503 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 492 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 229 492 3 5 151 229 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 229 e 3 5 151 229 493 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 475 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 233 475 3 5 151 233 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 233 e 3 5 151 233 476 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 452 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 239 452 3 5 151 239 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 239 e 3 5 151 239 453 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 445 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 241 445 3 5 151 241 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 241 e 3 5 151 241 446 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 415 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 251 415 3 5 151 251 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 251 e 3 5 151 251 416 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 399 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 257 399 3 5 151 257 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 257 e 3 5 151 257 400 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t46 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 151) (hlo : 263 ≤ d) (h : d < 312) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P263_312 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 386 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 263 386 3 5 151 263 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 263 e 3 5 151 263 387 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 373 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 269 373 3 5 151 269 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 269 e 3 5 151 269 374 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 370 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 271 370 3 5 151 271 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 271 e 3 5 151 271 371 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 359 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 277 359 3 5 151 277 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 277 e 3 5 151 277 360 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 352 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 281 352 3 5 151 281 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 281 e 3 5 151 281 353 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 349 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 283 349 3 5 151 283 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 283 e 3 5 151 283 350 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 335 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 293 335 3 5 151 293 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 293 e 3 5 151 293 336 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 319 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 307 319 3 5 151 307 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 307 e 3 5 151 307 320 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 314 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 151 311 314 3 5 151 311 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 311 e 3 5 151 311 315 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t47 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 157) (hlo : 158 ≤ d) (h : d < 269) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P158_269 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 1897 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 163 1897 3 5 157 163 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 163 e 3 5 157 163 1898 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1487 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 167 1487 3 5 157 167 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 167 e 3 5 157 167 1488 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 1139 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 173 1139 3 5 157 173 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 173 e 3 5 157 173 1140 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 935 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 179 935 3 5 157 179 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 179 e 3 5 157 179 936 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 885 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 181 885 3 5 157 181 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 181 e 3 5 157 181 886 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 706 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 191 706 3 5 157 191 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 191 e 3 5 157 191 707 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 680 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 193 680 3 5 157 193 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 193 e 3 5 157 193 681 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 635 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 197 635 3 5 157 197 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 197 e 3 5 157 197 636 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 615 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 199 615 3 5 157 199 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 199 e 3 5 157 199 616 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 523 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 211 523 3 5 157 211 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 211 e 3 5 157 211 524 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 462 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 223 462 3 5 157 223 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 223 e 3 5 157 223 463 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 446 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 227 446 3 5 157 227 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 227 e 3 5 157 227 447 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 438 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 229 438 3 5 157 229 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 229 e 3 5 157 229 439 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 424 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 233 424 3 5 157 233 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 233 e 3 5 157 233 425 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 406 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 239 406 3 5 157 239 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 239 e 3 5 157 239 407 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 400 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 241 400 3 5 157 241 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 241 e 3 5 157 241 401 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 375 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 251 375 3 5 157 251 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 251 e 3 5 157 251 376 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 363 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 257 363 3 5 157 257 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 257 e 3 5 157 257 364 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 351 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 263 351 3 5 157 263 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 263 e 3 5 157 263 352 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t48 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 157) (hlo : 269 ≤ d) (h : d < 301) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P269_301 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 341 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 269 341 3 5 157 269 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 269 e 3 5 157 269 342 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 338 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 271 338 3 5 157 271 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 271 e 3 5 157 271 339 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 329 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 277 329 3 5 157 277 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 277 e 3 5 157 277 330 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 324 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 281 324 3 5 157 281 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 281 e 3 5 157 281 325 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 321 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 283 321 3 5 157 283 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 283 e 3 5 157 283 322 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 309 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 157 293 309 3 5 157 293 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 293 e 3 5 157 293 310 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t49 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 163) (hlo : 164 ≤ d) (h : d < 271) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P164_271 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 1106 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 167 1106 3 5 163 167 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 167 e 3 5 163 167 1107 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 901 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 173 901 3 5 163 173 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 173 e 3 5 163 173 902 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 768 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 179 768 3 5 163 179 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 179 e 3 5 163 179 769 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 734 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 181 734 3 5 163 181 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 181 e 3 5 163 181 735 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 606 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 191 606 3 5 163 191 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 191 e 3 5 163 191 607 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 587 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 193 587 3 5 163 193 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 193 e 3 5 163 193 588 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 553 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 197 553 3 5 163 197 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 197 e 3 5 163 197 554 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 538 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 199 538 3 5 163 199 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 199 e 3 5 163 199 539 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 467 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 211 467 3 5 163 211 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 211 e 3 5 163 211 468 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 417 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 223 417 3 5 163 223 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 223 e 3 5 163 223 418 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 404 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 227 404 3 5 163 227 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 227 e 3 5 163 227 405 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 398 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 229 398 3 5 163 229 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 229 e 3 5 163 229 399 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 386 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 233 386 3 5 163 233 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 233 e 3 5 163 233 387 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 371 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 239 371 3 5 163 239 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 239 e 3 5 163 239 372 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 366 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 241 366 3 5 163 241 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 241 e 3 5 163 241 367 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 345 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 251 345 3 5 163 251 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 251 e 3 5 163 251 346 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 334 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 257 334 3 5 163 257 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 257 e 3 5 163 257 335 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 325 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 263 325 3 5 163 263 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 263 e 3 5 163 263 326 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 316 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 269 316 3 5 163 269 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 269 e 3 5 163 269 317 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t50 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 163) (hlo : 271 ≤ d) (h : d < 290) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P271_290 d hd hlo h with rfl | rfl | rfl | rfl
  · rcases le_or_gt e 313 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 271 313 3 5 163 271 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 271 e 3 5 163 271 314 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 306 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 277 306 3 5 163 277 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 277 e 3 5 163 277 307 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 301 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 281 301 3 5 163 281 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 281 e 3 5 163 281 302 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 299 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 163 283 299 3 5 163 283 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 283 e 3 5 163 283 300 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t51 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 167) (hlo : 168 ≤ d) (h : d < 277) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P168_277 d hd hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt e 797 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 173 797 3 5 167 173 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 173 e 3 5 167 173 798 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 691 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 179 691 3 5 167 179 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 179 e 3 5 167 179 692 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 663 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 181 663 3 5 167 181 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 181 e 3 5 167 181 664 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 557 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 191 557 3 5 167 191 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 191 e 3 5 167 191 558 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 541 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 193 541 3 5 167 193 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 193 e 3 5 167 193 542 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 512 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 197 512 3 5 167 197 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 197 e 3 5 167 197 513 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 499 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 199 499 3 5 167 199 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 199 e 3 5 167 199 500 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 437 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 211 437 3 5 167 211 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 211 e 3 5 167 211 438 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 393 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 223 393 3 5 167 223 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 223 e 3 5 167 223 394 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 381 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 227 381 3 5 167 227 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 227 e 3 5 167 227 382 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 376 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 229 376 3 5 167 229 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 229 e 3 5 167 229 377 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 366 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 233 366 3 5 167 233 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 233 e 3 5 167 233 367 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 352 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 239 352 3 5 167 239 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 239 e 3 5 167 239 353 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 348 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 241 348 3 5 167 241 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 241 e 3 5 167 241 349 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 329 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 251 329 3 5 167 251 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 251 e 3 5 167 251 330 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 319 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 257 319 3 5 167 257 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 257 e 3 5 167 257 320 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 310 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 263 310 3 5 167 263 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 263 e 3 5 167 263 311 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 302 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 269 302 3 5 167 269 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 269 e 3 5 167 269 303 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 300 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 271 300 3 5 167 271 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 271 e 3 5 167 271 301 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t52 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (ec : c = 167) (hlo : 277 ≤ d) (h : d < 284) :
    F a b c d e ≠ 1 := by
  subst ea eb ec
  rcases P277_284 d hd hlo h with rfl | rfl | rfl
  · rcases le_or_gt e 293 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 277 293 3 5 167 277 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 277 e 3 5 167 277 294 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 288 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 281 288 3 5 167 281 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 281 e 3 5 167 281 289 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt e 286 with h | h
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 167 283 286 3 5 167 283 e le_rfl le_rfl le_rfl le_rfl h))
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 283 e 3 5 167 283 287 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t53 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (hlo : 6 ≤ c) (h : c < 103) :
    F a b c d e ≠ 1 := by
  subst ea eb
  rcases P6_103 c hc hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ne_of_gt (lo3t1 3 5 7 d e (by norm_num [H3]))
  · exact ne_of_gt (lo3t1 3 5 11 d e (by norm_num [H3]))
  · exact ne_of_gt (lo3t1 3 5 13 d e (by norm_num [H3]))
  · exact ne_of_gt (lo3t1 3 5 17 d e (by norm_num [H3]))
  · exact ne_of_gt (lo3t1 3 5 19 d e (by norm_num [H3]))
  · exact ne_of_gt (lo3t1 3 5 23 d e (by norm_num [H3]))
  · exact ne_of_gt (lo3t1 3 5 29 d e (by norm_num [H3]))
  · exact ne_of_gt (lo3t1 3 5 31 d e (by norm_num [H3]))
  · exact ne_of_gt (lo3t1 3 5 37 d e (by norm_num [H3]))
  · exact ne_of_gt (lo3t1 3 5 41 d e (by norm_num [H3]))
  · exact ne_of_gt (lo3t1 3 5 43 d e (by norm_num [H3]))
  · exact ne_of_gt (lo3t1 3 5 47 d e (by norm_num [H3]))
  · exact ne_of_gt (lo3t1 3 5 53 d e (by norm_num [H3]))
  · exact ne_of_gt (lo3t1 3 5 59 d e (by norm_num [H3]))
  · exact ne_of_gt (lo3t1 3 5 61 d e (by norm_num [H3]))
  · exact ne_of_gt (lo3t1 3 5 67 d e (by norm_num [H3]))
  · exact ne_of_gt (lo3t1 3 5 71 d e (by norm_num [H3]))
  · exact ne_of_gt (lo3t1 3 5 73 d e (by norm_num [H3]))
  · exact (hs rfl).elim
  · rcases le_or_gt 1880 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 d e 3 5 83 1880 1882 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases lt_or_ge d 641 with hq | hq
      · exact t1 3 5 83 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      rcases lt_or_ge d 1013 with hq | hq
      · exact t2 3 5 83 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      rcases lt_or_ge d 1129 with hq | hq
      · exact t3 3 5 83 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      rcases lt_or_ge d 1283 with hq | hq
      · exact t4 3 5 83 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      rcases lt_or_ge d 1433 with hq | hq
      · exact t5 3 5 83 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      rcases lt_or_ge d 1559 with hq | hq
      · exact t6 3 5 83 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      rcases lt_or_ge d 1697 with hq | hq
      · exact t7 3 5 83 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      rcases lt_or_ge d 1861 with hq | hq
      · exact t8 3 5 83 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      exact t9 3 5 83 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
  · rcases le_or_gt 1078 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 d e 3 5 89 1078 1080 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases lt_or_ge d 563 with hq | hq
      · exact t10 3 5 89 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      rcases lt_or_ge d 673 with hq | hq
      · exact t11 3 5 89 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      rcases lt_or_ge d 821 with hq | hq
      · exact t12 3 5 89 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      rcases lt_or_ge d 953 with hq | hq
      · exact t13 3 5 89 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      exact t14 3 5 89 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
  · rcases le_or_gt 724 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 d e 3 5 97 724 726 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases lt_or_ge d 421 with hq | hq
      · exact t15 3 5 97 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      rcases lt_or_ge d 557 with hq | hq
      · exact t16 3 5 97 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      rcases lt_or_ge d 673 with hq | hq
      · exact t17 3 5 97 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      exact t18 3 5 97 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
  · rcases le_or_gt 632 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 d e 3 5 101 632 634 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases lt_or_ge d 389 with hq | hq
      · exact t19 3 5 101 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      rcases lt_or_ge d 503 with hq | hq
      · exact t20 3 5 101 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      rcases lt_or_ge d 631 with hq | hq
      · exact t21 3 5 101 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      exact t22 3 5 101 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)

set_option maxHeartbeats 0 in
theorem t54 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (hlo : 103 ≤ c) (h : c < 157) :
    F a b c d e ≠ 1 := by
  subst ea eb
  rcases P103_157 c hc hlo h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_or_gt 597 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 d e 3 5 103 597 599 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases lt_or_ge d 379 with hq | hq
      · exact t23 3 5 103 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      rcases lt_or_ge d 491 with hq | hq
      · exact t24 3 5 103 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      exact t25 3 5 103 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
  · rcases le_or_gt 539 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 d e 3 5 107 539 541 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases lt_or_ge d 353 with hq | hq
      · exact t26 3 5 107 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      rcases lt_or_ge d 463 with hq | hq
      · exact t27 3 5 107 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      exact t28 3 5 107 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
  · rcases le_or_gt 516 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 d e 3 5 109 516 518 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases lt_or_ge d 349 with hq | hq
      · exact t29 3 5 109 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      rcases lt_or_ge d 461 with hq | hq
      · exact t30 3 5 109 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      exact t31 3 5 109 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
  · rcases le_or_gt 477 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 d e 3 5 113 477 479 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases lt_or_ge d 331 with hq | hq
      · exact t32 3 5 113 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      rcases lt_or_ge d 443 with hq | hq
      · exact t33 3 5 113 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      exact t34 3 5 113 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
  · rcases le_or_gt 388 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 d e 3 5 127 388 390 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases lt_or_ge d 283 with hq | hq
      · exact t35 3 5 127 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      exact t36 3 5 127 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
  · rcases le_or_gt 370 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 d e 3 5 131 370 372 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases lt_or_ge d 281 with hq | hq
      · exact t37 3 5 131 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      exact t38 3 5 131 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
  · rcases le_or_gt 349 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 d e 3 5 137 349 351 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases lt_or_ge d 277 with hq | hq
      · exact t39 3 5 137 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      exact t40 3 5 137 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
  · rcases le_or_gt 343 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 d e 3 5 139 343 345 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases lt_or_ge d 271 with hq | hq
      · exact t41 3 5 139 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      exact t42 3 5 139 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
  · rcases le_or_gt 317 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 d e 3 5 149 317 319 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases lt_or_ge d 269 with hq | hq
      · exact t43 3 5 149 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      exact t44 3 5 149 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
  · rcases le_or_gt 312 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 d e 3 5 151 312 314 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases lt_or_ge d 263 with hq | hq
      · exact t45 3 5 151 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      exact t46 3 5 151 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)

set_option maxHeartbeats 0 in
theorem t55 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (hlo : 157 ≤ c) (h : c < 173) :
    F a b c d e ≠ 1 := by
  subst ea eb
  rcases P157_173 c hc hlo h with rfl | rfl | rfl
  · rcases le_or_gt 301 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 157 d e 3 5 157 301 303 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases lt_or_ge d 269 with hq | hq
      · exact t47 3 5 157 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      exact t48 3 5 157 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
  · rcases le_or_gt 290 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 163 d e 3 5 163 290 292 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases lt_or_ge d 271 with hq | hq
      · exact t49 3 5 163 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      exact t50 3 5 163 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
  · rcases le_or_gt 284 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 167 d e 3 5 167 284 286 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases lt_or_ge d 277 with hq | hq
      · exact t51 3 5 167 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)
      exact t52 3 5 167 d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl rfl (by omega) (by omega)

set_option maxHeartbeats 0 in
theorem t56 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (hlo : 173 ≤ c) (h : c < 179) :
    F a b c d e ≠ 1 := by
  subst ea eb
  rcases P173_179 c hc hlo h with rfl
  · rcases le_or_gt 276 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 173 d e 3 5 173 276 278 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases P174_276 d hd (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases le_or_gt e 605 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 173 179 605 3 5 173 179 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 173 179 e 3 5 173 179 606 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 583 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 173 181 583 3 5 173 181 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 173 181 e 3 5 173 181 584 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 500 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 173 191 500 3 5 173 191 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 173 191 e 3 5 173 191 501 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 487 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 173 193 487 3 5 173 193 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 173 193 e 3 5 173 193 488 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 463 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 173 197 463 3 5 173 197 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 173 197 e 3 5 173 197 464 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 452 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 173 199 452 3 5 173 199 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 173 199 e 3 5 173 199 453 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 401 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 173 211 401 3 5 173 211 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 173 211 e 3 5 173 211 402 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 364 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 173 223 364 3 5 173 223 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 173 223 e 3 5 173 223 365 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 354 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 173 227 354 3 5 173 227 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 173 227 e 3 5 173 227 355 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 349 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 173 229 349 3 5 173 229 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 173 229 e 3 5 173 229 350 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 340 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 173 233 340 3 5 173 233 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 173 233 e 3 5 173 233 341 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 328 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 173 239 328 3 5 173 239 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 173 239 e 3 5 173 239 329 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 324 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 173 241 324 3 5 173 241 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 173 241 e 3 5 173 241 325 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 308 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 173 251 308 3 5 173 251 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 173 251 e 3 5 173 251 309 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 299 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 173 257 299 3 5 173 257 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 173 257 e 3 5 173 257 300 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 291 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 173 263 291 3 5 173 263 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 173 263 e 3 5 173 263 292 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 284 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 173 269 284 3 5 173 269 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 173 269 e 3 5 173 269 285 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 282 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 173 271 282 3 5 173 271 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 173 271 e 3 5 173 271 283 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t57 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (hlo : 179 ≤ c) (h : c < 181) :
    F a b c d e ≠ 1 := by
  subst ea eb
  rcases P179_181 c hc hlo h with rfl
  · rcases le_or_gt 269 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 179 d e 3 5 179 269 271 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases P180_269 d hd (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases le_or_gt e 525 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 179 181 525 3 5 179 181 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 179 181 e 3 5 179 181 526 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 456 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 179 191 456 3 5 179 191 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 179 191 e 3 5 179 191 457 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 445 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 179 193 445 3 5 179 193 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 179 193 e 3 5 179 193 446 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 425 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 179 197 425 3 5 179 197 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 179 197 e 3 5 179 197 426 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 416 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 179 199 416 3 5 179 199 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 179 199 e 3 5 179 199 417 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 372 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 179 211 372 3 5 179 211 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 179 211 e 3 5 179 211 373 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 340 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 179 223 340 3 5 179 223 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 179 223 e 3 5 179 223 341 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 331 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 179 227 331 3 5 179 227 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 179 227 e 3 5 179 227 332 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 327 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 179 229 327 3 5 179 229 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 179 229 e 3 5 179 229 328 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 319 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 179 233 319 3 5 179 233 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 179 233 e 3 5 179 233 320 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 308 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 179 239 308 3 5 179 239 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 179 239 e 3 5 179 239 309 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 305 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 179 241 305 3 5 179 241 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 179 241 e 3 5 179 241 306 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 290 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 179 251 290 3 5 179 251 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 179 251 e 3 5 179 251 291 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 283 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 179 257 283 3 5 179 257 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 179 257 e 3 5 179 257 284 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 276 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 179 263 276 3 5 179 263 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 179 263 e 3 5 179 263 277 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t58 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (hlo : 181 ≤ c) (h : c < 191) :
    F a b c d e ≠ 1 := by
  subst ea eb
  rcases P181_191 c hc hlo h with rfl
  · rcases le_or_gt 267 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 181 d e 3 5 181 267 269 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases P182_267 d hd (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases le_or_gt e 443 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 181 191 443 3 5 181 191 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 181 191 e 3 5 181 191 444 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 433 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 181 193 433 3 5 181 193 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 181 193 e 3 5 181 193 434 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 414 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 181 197 414 3 5 181 197 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 181 197 e 3 5 181 197 415 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 406 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 181 199 406 3 5 181 199 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 181 199 e 3 5 181 199 407 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 364 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 181 211 364 3 5 181 211 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 181 211 e 3 5 181 211 365 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 333 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 181 223 333 3 5 181 223 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 181 223 e 3 5 181 223 334 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 324 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 181 227 324 3 5 181 227 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 181 227 e 3 5 181 227 325 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 320 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 181 229 320 3 5 181 229 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 181 229 e 3 5 181 229 321 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 313 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 181 233 313 3 5 181 233 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 181 233 e 3 5 181 233 314 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 303 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 181 239 303 3 5 181 239 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 181 239 e 3 5 181 239 304 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 299 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 181 241 299 3 5 181 241 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 181 241 e 3 5 181 241 300 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 285 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 181 251 285 3 5 181 251 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 181 251 e 3 5 181 251 286 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 278 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 181 257 278 3 5 181 257 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 181 257 e 3 5 181 257 279 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 271 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 181 263 271 3 5 181 263 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 181 263 e 3 5 181 263 272 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t59 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (hlo : 191 ≤ c) (h : c < 193) :
    F a b c d e ≠ 1 := by
  subst ea eb
  rcases P191_193 c hc hlo h with rfl
  · rcases le_or_gt 257 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 191 d e 3 5 191 257 259 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases P192_257 d hd (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases le_or_gt e 385 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 191 193 385 3 5 191 193 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 191 193 e 3 5 191 193 386 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 370 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 191 197 370 3 5 191 197 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 191 197 e 3 5 191 197 371 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 363 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 191 199 363 3 5 191 199 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 191 199 e 3 5 191 199 364 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 329 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 191 211 329 3 5 191 211 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 191 211 e 3 5 191 211 330 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 304 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 191 223 304 3 5 191 223 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 191 223 e 3 5 191 223 305 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 297 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 191 227 297 3 5 191 227 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 191 227 e 3 5 191 227 298 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 293 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 191 229 293 3 5 191 229 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 191 229 e 3 5 191 229 294 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 287 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 191 233 287 3 5 191 233 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 191 233 e 3 5 191 233 288 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 278 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 191 239 278 3 5 191 239 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 191 239 e 3 5 191 239 279 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 276 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 191 241 276 3 5 191 241 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 191 241 e 3 5 191 241 277 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 264 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 191 251 264 3 5 191 251 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 191 251 e 3 5 191 251 265 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t60 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (hlo : 193 ≤ c) (h : c < 197) :
    F a b c d e ≠ 1 := by
  subst ea eb
  rcases P193_197 c hc hlo h with rfl
  · rcases le_or_gt 255 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 193 d e 3 5 193 255 257 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases P194_255 d hd (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases le_or_gt e 363 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 193 197 363 3 5 193 197 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 193 197 e 3 5 193 197 364 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 356 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 193 199 356 3 5 193 199 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 193 199 e 3 5 193 199 357 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 323 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 193 211 323 3 5 193 211 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 193 211 e 3 5 193 211 324 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 299 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 193 223 299 3 5 193 223 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 193 223 e 3 5 193 223 300 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 292 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 193 227 292 3 5 193 227 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 193 227 e 3 5 193 227 293 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 289 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 193 229 289 3 5 193 229 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 193 229 e 3 5 193 229 290 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 283 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 193 233 283 3 5 193 233 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 193 233 e 3 5 193 233 284 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 274 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 193 239 274 3 5 193 239 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 193 239 e 3 5 193 239 275 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 272 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 193 241 272 3 5 193 241 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 193 241 e 3 5 193 241 273 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 260 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 193 251 260 3 5 193 251 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 193 251 e 3 5 193 251 261 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t61 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (hlo : 197 ≤ c) (h : c < 211) :
    F a b c d e ≠ 1 := by
  subst ea eb
  rcases P197_211 c hc hlo h with rfl | rfl
  · rcases le_or_gt 252 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 197 d e 3 5 197 252 254 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases P198_252 d hd (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases le_or_gt e 343 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 197 199 343 3 5 197 199 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 197 199 e 3 5 197 199 344 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 313 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 197 211 313 3 5 197 211 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 197 211 e 3 5 197 211 314 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 290 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 197 223 290 3 5 197 223 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 197 223 e 3 5 197 223 291 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 283 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 197 227 283 3 5 197 227 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 197 227 e 3 5 197 227 284 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 280 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 197 229 280 3 5 197 229 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 197 229 e 3 5 197 229 281 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 274 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 197 233 274 3 5 197 233 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 197 233 e 3 5 197 233 275 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 266 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 197 239 266 3 5 197 239 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 197 239 e 3 5 197 239 267 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 264 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 197 241 264 3 5 197 241 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 197 241 e 3 5 197 241 265 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 253 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 197 251 253 3 5 197 251 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 197 251 e 3 5 197 251 254 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt 250 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 199 d e 3 5 199 250 252 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases P200_250 d hd (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases le_or_gt e 308 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 199 211 308 3 5 199 211 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 199 211 e 3 5 199 211 309 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 285 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 199 223 285 3 5 199 223 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 199 223 e 3 5 199 223 286 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 279 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 199 227 279 3 5 199 227 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 199 227 e 3 5 199 227 280 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 276 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 199 229 276 3 5 199 229 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 199 229 e 3 5 199 229 277 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 271 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 199 233 271 3 5 199 233 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 199 233 e 3 5 199 233 272 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 263 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 199 239 263 3 5 199 239 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 199 239 e 3 5 199 239 264 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 261 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 199 241 261 3 5 199 241 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 199 241 e 3 5 199 241 262 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem t62 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (hs : c ≠ 79) (ea : a = 3) (eb : b = 5) (hlo : 211 ≤ c) (h : c < 229) :
    F a b c d e ≠ 1 := by
  subst ea eb
  rcases P211_229 c hc hlo h with rfl | rfl | rfl
  · rcases le_or_gt 241 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 211 d e 3 5 211 241 243 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases P212_241 d hd (by omega) h with rfl | rfl | rfl | rfl | rfl
      · rcases le_or_gt e 264 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 211 223 264 3 5 211 223 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 211 223 e 3 5 211 223 265 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 259 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 211 227 259 3 5 211 227 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 211 227 e 3 5 211 227 260 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 256 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 211 229 256 3 5 211 229 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 211 229 e 3 5 211 229 257 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 251 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 211 233 251 3 5 211 233 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 211 233 e 3 5 211 233 252 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 244 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 211 239 244 3 5 211 239 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 211 239 e 3 5 211 239 245 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt 234 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 223 d e 3 5 223 234 236 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases P224_234 d hd (by omega) h with rfl | rfl | rfl
      · rcases le_or_gt e 242 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 223 227 242 3 5 223 227 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 223 227 e 3 5 223 227 243 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 240 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 223 229 240 3 5 223 229 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 223 229 e 3 5 223 229 241 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
      · rcases le_or_gt e 236 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 223 233 236 3 5 223 233 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 223 233 e 3 5 223 233 237 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))
  · rcases le_or_gt 232 d with h | h
    · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 227 d e 3 5 227 232 234 le_rfl le_rfl le_rfl h (by omega)) (by norm_num [F]))
    · rcases P228_232 d hd (by omega) h with rfl
      · rcases le_or_gt e 236 with h | h
        · exact ne_of_gt (lt_of_lt_of_le (by norm_num [F]) (anti 3 5 227 229 236 3 5 227 229 e le_rfl le_rfl le_rfl le_rfl h))
        · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 227 229 e 3 5 227 229 237 le_rfl le_rfl le_rfl le_rfl h) (by norm_num [F]))

set_option maxHeartbeats 0 in
theorem c35 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (h3 : a = 3) (h5 : b = 5) (hs : c ≠ 79) :
    F a b c d e ≠ 1 := by
  subst h3 h5
  rcases le_or_gt 229 c with h | h
  · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 c d e 3 5 229 231 233 le_rfl le_rfl h (by omega) (by omega)) (by norm_num [F]))
  · rcases lt_or_ge c 103 with hq | hq
    · exact t53 3 5 c d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl (by omega) (by omega)
    rcases lt_or_ge c 157 with hq | hq
    · exact t54 3 5 c d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl (by omega) (by omega)
    rcases lt_or_ge c 173 with hq | hq
    · exact t55 3 5 c d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl (by omega) (by omega)
    rcases lt_or_ge c 179 with hq | hq
    · exact t56 3 5 c d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl (by omega) (by omega)
    rcases lt_or_ge c 181 with hq | hq
    · exact t57 3 5 c d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl (by omega) (by omega)
    rcases lt_or_ge c 191 with hq | hq
    · exact t58 3 5 c d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl (by omega) (by omega)
    rcases lt_or_ge c 193 with hq | hq
    · exact t59 3 5 c d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl (by omega) (by omega)
    rcases lt_or_ge c 197 with hq | hq
    · exact t60 3 5 c d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl (by omega) (by omega)
    rcases lt_or_ge c 211 with hq | hq
    · exact t61 3 5 c d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl (by omega) (by omega)
    exact t62 3 5 c d e ha hb hc hd he ma ka mb kb dab mc kc dac dbc md kd dad dbd dcd me ke dae dbe dce dde hs rfl rfl (by omega) (by omega)

theorem not_int_of_five_odd_primes (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (td : 2 < d) (te : 2 < e) (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nae : a ≠ e) (nbc : b ≠ c) (nbd : b ≠ d) (nbe : b ≠ e) (ncd : c ≠ d) (nce : c ≠ e) (nde : d ≠ e) (kb : a < b) (kc : b < c) (kd : c < d) (ke : d < e) (h3 : a = 3) (h5 : b = 5) (hs : c ≠ 79) (z : ℤ) :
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

end OMA315770F12sH2

theorem OMA.solution : OMA.R_mo_315770_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro c d e hc hd he kc kd ke hs z
  exact OMA315770F12sH2.not_int_of_five_odd_primes 3 5 c d e Nat.prime_three Nat.prime_five hc hd he (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by norm_num) kc kd ke rfl rfl hs z
