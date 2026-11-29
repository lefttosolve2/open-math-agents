import OMAReductions.R_mo_315770_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Reduction mo-315770.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step mo-315770.R1.H2.R1.H2.R1.H1.R1.H2 (MathOverflow 315770, the odd
-- remainder with at least four distinct primes, hypothesis H2 of reduction mo-315770.R1.H2.R1.H2.R1.H1.R1).
-- Each H becomes its own step once this file is accepted.
--
-- What main proves outright: the step for n = a b c d e with odd primes a < b < c < d < e, except (a, b) = (3, 5).
-- Method: the divisor sum is F a b c d e (32 explicit terms), antitone in each prime, 0 < F < 2, so it is an integer only
-- if F = 1. A case tree over prime prefixes shows F is never 1: either the terms in the fixed primes already exceed 1,
-- or past an explicit bound F < 1, or an exact threshold in the last prime (bounds by exact fractions, rechecked by
-- norm_num; prime ranges by decide +kernel).
--
-- What is left (the hypotheses of the step, split off from the tree):
--   H1: n = 3 * 5 * c * d * e with primes 5 < c < d < e and c = 79 (the largest branch of the tree).
--   H2: the same with c ≠ 79.
--   H3: the step outside n = a b c d e with odd primes a < b < c < d < e.
--
-- Tested: the step has no counterexample for 1 <= n < 6*10^10 (float search, near hits checked exactly).
-- H1, H2 and H3 are sub-cases of the step, so they are tested on the same range.
--
-- Source: Z.-W. Sun, MathOverflow 315770, conjecture (i); open.

namespace OMA315770F12



theorem lo0t1 (a b c d e : ℕ) (h : 1 ≤ ((1 / (1 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((e : ℚ) + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((e : ℚ) + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) + 1)
    + 1 / ((c : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) + 1)
    + 1 / ((b : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1)
    + 1 / ((b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) + 1)
    + 1 / ((a : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1)
    + 1 / ((a : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) := by positivity
  linarith


theorem lo1t1 (a b c d e : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((a : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((e : ℚ) + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((e : ℚ) + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) + 1)
    + 1 / ((c : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) + 1)
    + 1 / ((b : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1)
    + 1 / ((b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) := by positivity
  linarith


theorem lo2t1 (a b c d e : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((e : ℚ) + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((e : ℚ) + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) + 1)
    + 1 / ((c : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (e : ℚ) + 1)
    + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (e : ℚ) + 1)
    + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) := by positivity
  linarith


theorem lo3t1 (a b c d e : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((e : ℚ) + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((e : ℚ) + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (e : ℚ) + 1)
    + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1)
    + 1 / ((b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) := by positivity
  linarith


theorem lo4t1 (a b c d e : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((e : ℚ) + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((e : ℚ) + 1) + 1 / ((d : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) * (e : ℚ) + 1)
    + 1 / ((b : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) := by positivity
  linarith

theorem anti (a b c d e a' b' c' d' e' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) (hd : d' ≤ d) (he : e' ≤ e) :
    ((1 / (1 + 1) + 1 / ((e : ℚ) + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1)) : ℚ) ≤ ((1 / (1 + 1) + 1 / ((e' : ℚ) + 1) + 1 / ((d' : ℚ) + 1) + 1 / ((d' : ℚ) * (e' : ℚ) + 1) + 1 / ((c' : ℚ) + 1) + 1 / ((c' : ℚ) * (e' : ℚ) + 1) + 1 / ((c' : ℚ) * (d' : ℚ) + 1) + 1 / ((c' : ℚ) * (d' : ℚ) * (e' : ℚ) + 1) + 1 / ((b' : ℚ) + 1) + 1 / ((b' : ℚ) * (e' : ℚ) + 1) + 1 / ((b' : ℚ) * (d' : ℚ) + 1) + 1 / ((b' : ℚ) * (d' : ℚ) * (e' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) * (e' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) * (d' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) * (d' : ℚ) * (e' : ℚ) + 1) + 1 / ((a' : ℚ) + 1) + 1 / ((a' : ℚ) * (e' : ℚ) + 1) + 1 / ((a' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) * (d' : ℚ) * (e' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) * (e' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) * (d' : ℚ) * (e' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (e' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (d' : ℚ) * (e' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) * (e' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) * (d' : ℚ) * (e' : ℚ) + 1)) : ℚ) := by
  gcongr

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (td : 2 < d) (te : 2 < e) (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nae : a ≠ e) (nbc : b ≠ c) (nbd : b ≠ d) (nbe : b ≠ e) (ncd : c ≠ d) (nce : c ≠ e) (nde : d ≠ e) :
    ∑ d ∈ ((a * b * c * d * e : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = ((1 / (1 + 1) + 1 / ((e : ℚ) + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1)) : ℚ) := by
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
  try simp only [Function.Embedding.coeFn_mk]
  push_cast
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P3_8 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 8) : v = 3 ∨ v = 5 ∨ v = 7 := by
  have key : ∀ w, 3 ≤ w → w < 8 → (∃ m, m < 3 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 3 ∨ w = 5 ∨ w = 7 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P4_20 (v : ℕ) (hv : v.Prime) (h1 : 4 ≤ v) (h2 : v < 20) : v = 5 ∨ v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 17 ∨ v = 19 := by
  have key : ∀ w, 4 ≤ w → w < 20 → (∃ m, m < 5 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 5 ∨ w = 7 ∨ w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P6_13 (v : ℕ) (hv : v.Prime) (h1 : 6 ≤ v) (h2 : v < 13) : v = 7 ∨ v = 11 := by
  have key : ∀ w, 6 ≤ w → w < 13 → (∃ m, m < 4 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 7 ∨ w = 11 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P8_11 (v : ℕ) (hv : v.Prime) (h1 : 8 ≤ v) (h2 : v < 11) : False := by
  have key : ∀ w, 8 ≤ w → w < 11 → (∃ m, m < 4 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ False := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P8_22 (v : ℕ) (hv : v.Prime) (h1 : 8 ≤ v) (h2 : v < 22) : v = 11 ∨ v = 13 ∨ v = 17 ∨ v = 19 := by
  have key : ∀ w, 8 ≤ w → w < 22 → (∃ m, m < 5 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P8_56 (v : ℕ) (hv : v.Prime) (h1 : 8 ≤ v) (h2 : v < 56) : v = 11 ∨ v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 := by
  have key : ∀ w, 8 ≤ w → w < 56 → (∃ m, m < 8 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P12_16 (v : ℕ) (hv : v.Prime) (h1 : 12 ≤ v) (h2 : v < 16) : v = 13 := by
  have key : ∀ w, 12 ≤ w → w < 16 → (∃ m, m < 4 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 13 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P12_31 (v : ℕ) (hv : v.Prime) (h1 : 12 ≤ v) (h2 : v < 31) : v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 := by
  have key : ∀ w, 12 ≤ w → w < 31 → (∃ m, m < 6 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P12_46 (v : ℕ) (hv : v.Prime) (h1 : 12 ≤ v) (h2 : v < 46) : v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 := by
  have key : ∀ w, 12 ≤ w → w < 46 → (∃ m, m < 7 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P14_20 (v : ℕ) (hv : v.Prime) (h1 : 14 ≤ v) (h2 : v < 20) : v = 17 ∨ v = 19 := by
  have key : ∀ w, 14 ≤ w → w < 20 → (∃ m, m < 5 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 17 ∨ w = 19 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P14_27 (v : ℕ) (hv : v.Prime) (h1 : 14 ≤ v) (h2 : v < 27) : v = 17 ∨ v = 19 ∨ v = 23 := by
  have key : ∀ w, 14 ≤ w → w < 27 → (∃ m, m < 6 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 17 ∨ w = 19 ∨ w = 23 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P14_36 (v : ℕ) (hv : v.Prime) (h1 : 14 ≤ v) (h2 : v < 36) : v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 := by
  have key : ∀ w, 14 ≤ w → w < 36 → (∃ m, m < 6 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P14_99 (v : ℕ) (hv : v.Prime) (h1 : 14 ≤ v) (h2 : v < 99) : v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 ∨ v = 71 ∨ v = 73 ∨ v = 79 ∨ v = 83 ∨ v = 89 ∨ v = 97 := by
  have key : ∀ w, 14 ≤ w → w < 99 → (∃ m, m < 10 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 ∨ w = 71 ∨ w = 73 ∨ w = 79 ∨ w = 83 ∨ w = 89 ∨ w = 97 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P18_23 (v : ℕ) (hv : v.Prime) (h1 : 18 ≤ v) (h2 : v < 23) : v = 19 := by
  have key : ∀ w, 18 ≤ w → w < 23 → (∃ m, m < 5 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 19 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P18_27 (v : ℕ) (hv : v.Prime) (h1 : 18 ≤ v) (h2 : v < 27) : v = 19 ∨ v = 23 := by
  have key : ∀ w, 18 ≤ w → w < 27 → (∃ m, m < 6 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 19 ∨ w = 23 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P18_41 (v : ℕ) (hv : v.Prime) (h1 : 18 ≤ v) (h2 : v < 41) : v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 := by
  have key : ∀ w, 18 ≤ w → w < 41 → (∃ m, m < 7 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P18_55 (v : ℕ) (hv : v.Prime) (h1 : 18 ≤ v) (h2 : v < 55) : v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 := by
  have key : ∀ w, 18 ≤ w → w < 55 → (∃ m, m < 8 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P20_22 (v : ℕ) (hv : v.Prime) (h1 : 20 ≤ v) (h2 : v < 22) : False := by
  have key : ∀ w, 20 ≤ w → w < 22 → (∃ m, m < 5 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ False := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P20_25 (v : ℕ) (hv : v.Prime) (h1 : 20 ≤ v) (h2 : v < 25) : v = 23 := by
  have key : ∀ w, 20 ≤ w → w < 25 → (∃ m, m < 5 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 23 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P20_28 (v : ℕ) (hv : v.Prime) (h1 : 20 ≤ v) (h2 : v < 28) : v = 23 := by
  have key : ∀ w, 20 ≤ w → w < 28 → (∃ m, m < 6 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 23 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P20_37 (v : ℕ) (hv : v.Prime) (h1 : 20 ≤ v) (h2 : v < 37) : v = 23 ∨ v = 29 ∨ v = 31 := by
  have key : ∀ w, 20 ≤ w → w < 37 → (∃ m, m < 7 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 23 ∨ w = 29 ∨ w = 31 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P20_47 (v : ℕ) (hv : v.Prime) (h1 : 20 ≤ v) (h2 : v < 47) : v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 := by
  have key : ∀ w, 20 ≤ w → w < 47 → (∃ m, m < 7 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P20_1369 (v : ℕ) (hv : v.Prime) (h1 : 20 ≤ v) (h2 : v < 1369) : v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 ∨ v = 71 ∨ v = 73 ∨ v = 79 ∨ v = 83 ∨ v = 89 ∨ v = 97 ∨ v = 101 ∨ v = 103 ∨ v = 107 ∨ v = 109 ∨ v = 113 ∨ v = 127 ∨ v = 131 ∨ v = 137 ∨ v = 139 ∨ v = 149 ∨ v = 151 ∨ v = 157 ∨ v = 163 ∨ v = 167 ∨ v = 173 ∨ v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 ∨ v = 251 ∨ v = 257 ∨ v = 263 ∨ v = 269 ∨ v = 271 ∨ v = 277 ∨ v = 281 ∨ v = 283 ∨ v = 293 ∨ v = 307 ∨ v = 311 ∨ v = 313 ∨ v = 317 ∨ v = 331 ∨ v = 337 ∨ v = 347 ∨ v = 349 ∨ v = 353 ∨ v = 359 ∨ v = 367 ∨ v = 373 ∨ v = 379 ∨ v = 383 ∨ v = 389 ∨ v = 397 ∨ v = 401 ∨ v = 409 ∨ v = 419 ∨ v = 421 ∨ v = 431 ∨ v = 433 ∨ v = 439 ∨ v = 443 ∨ v = 449 ∨ v = 457 ∨ v = 461 ∨ v = 463 ∨ v = 467 ∨ v = 479 ∨ v = 487 ∨ v = 491 ∨ v = 499 ∨ v = 503 ∨ v = 509 ∨ v = 521 ∨ v = 523 ∨ v = 541 ∨ v = 547 ∨ v = 557 ∨ v = 563 ∨ v = 569 ∨ v = 571 ∨ v = 577 ∨ v = 587 ∨ v = 593 ∨ v = 599 ∨ v = 601 ∨ v = 607 ∨ v = 613 ∨ v = 617 ∨ v = 619 ∨ v = 631 ∨ v = 641 ∨ v = 643 ∨ v = 647 ∨ v = 653 ∨ v = 659 ∨ v = 661 ∨ v = 673 ∨ v = 677 ∨ v = 683 ∨ v = 691 ∨ v = 701 ∨ v = 709 ∨ v = 719 ∨ v = 727 ∨ v = 733 ∨ v = 739 ∨ v = 743 ∨ v = 751 ∨ v = 757 ∨ v = 761 ∨ v = 769 ∨ v = 773 ∨ v = 787 ∨ v = 797 ∨ v = 809 ∨ v = 811 ∨ v = 821 ∨ v = 823 ∨ v = 827 ∨ v = 829 ∨ v = 839 ∨ v = 853 ∨ v = 857 ∨ v = 859 ∨ v = 863 ∨ v = 877 ∨ v = 881 ∨ v = 883 ∨ v = 887 ∨ v = 907 ∨ v = 911 ∨ v = 919 ∨ v = 929 ∨ v = 937 ∨ v = 941 ∨ v = 947 ∨ v = 953 ∨ v = 967 ∨ v = 971 ∨ v = 977 ∨ v = 983 ∨ v = 991 ∨ v = 997 ∨ v = 1009 ∨ v = 1013 ∨ v = 1019 ∨ v = 1021 ∨ v = 1031 ∨ v = 1033 ∨ v = 1039 ∨ v = 1049 ∨ v = 1051 ∨ v = 1061 ∨ v = 1063 ∨ v = 1069 ∨ v = 1087 ∨ v = 1091 ∨ v = 1093 ∨ v = 1097 ∨ v = 1103 ∨ v = 1109 ∨ v = 1117 ∨ v = 1123 ∨ v = 1129 ∨ v = 1151 ∨ v = 1153 ∨ v = 1163 ∨ v = 1171 ∨ v = 1181 ∨ v = 1187 ∨ v = 1193 ∨ v = 1201 ∨ v = 1213 ∨ v = 1217 ∨ v = 1223 ∨ v = 1229 ∨ v = 1231 ∨ v = 1237 ∨ v = 1249 ∨ v = 1259 ∨ v = 1277 ∨ v = 1279 ∨ v = 1283 ∨ v = 1289 ∨ v = 1291 ∨ v = 1297 ∨ v = 1301 ∨ v = 1303 ∨ v = 1307 ∨ v = 1319 ∨ v = 1321 ∨ v = 1327 ∨ v = 1361 ∨ v = 1367 := by
  have key : ∀ w, 20 ≤ w → w < 1369 → (∃ m, m < 37 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 ∨ w = 71 ∨ w = 73 ∨ w = 79 ∨ w = 83 ∨ w = 89 ∨ w = 97 ∨ w = 101 ∨ w = 103 ∨ w = 107 ∨ w = 109 ∨ w = 113 ∨ w = 127 ∨ w = 131 ∨ w = 137 ∨ w = 139 ∨ w = 149 ∨ w = 151 ∨ w = 157 ∨ w = 163 ∨ w = 167 ∨ w = 173 ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 ∨ w = 251 ∨ w = 257 ∨ w = 263 ∨ w = 269 ∨ w = 271 ∨ w = 277 ∨ w = 281 ∨ w = 283 ∨ w = 293 ∨ w = 307 ∨ w = 311 ∨ w = 313 ∨ w = 317 ∨ w = 331 ∨ w = 337 ∨ w = 347 ∨ w = 349 ∨ w = 353 ∨ w = 359 ∨ w = 367 ∨ w = 373 ∨ w = 379 ∨ w = 383 ∨ w = 389 ∨ w = 397 ∨ w = 401 ∨ w = 409 ∨ w = 419 ∨ w = 421 ∨ w = 431 ∨ w = 433 ∨ w = 439 ∨ w = 443 ∨ w = 449 ∨ w = 457 ∨ w = 461 ∨ w = 463 ∨ w = 467 ∨ w = 479 ∨ w = 487 ∨ w = 491 ∨ w = 499 ∨ w = 503 ∨ w = 509 ∨ w = 521 ∨ w = 523 ∨ w = 541 ∨ w = 547 ∨ w = 557 ∨ w = 563 ∨ w = 569 ∨ w = 571 ∨ w = 577 ∨ w = 587 ∨ w = 593 ∨ w = 599 ∨ w = 601 ∨ w = 607 ∨ w = 613 ∨ w = 617 ∨ w = 619 ∨ w = 631 ∨ w = 641 ∨ w = 643 ∨ w = 647 ∨ w = 653 ∨ w = 659 ∨ w = 661 ∨ w = 673 ∨ w = 677 ∨ w = 683 ∨ w = 691 ∨ w = 701 ∨ w = 709 ∨ w = 719 ∨ w = 727 ∨ w = 733 ∨ w = 739 ∨ w = 743 ∨ w = 751 ∨ w = 757 ∨ w = 761 ∨ w = 769 ∨ w = 773 ∨ w = 787 ∨ w = 797 ∨ w = 809 ∨ w = 811 ∨ w = 821 ∨ w = 823 ∨ w = 827 ∨ w = 829 ∨ w = 839 ∨ w = 853 ∨ w = 857 ∨ w = 859 ∨ w = 863 ∨ w = 877 ∨ w = 881 ∨ w = 883 ∨ w = 887 ∨ w = 907 ∨ w = 911 ∨ w = 919 ∨ w = 929 ∨ w = 937 ∨ w = 941 ∨ w = 947 ∨ w = 953 ∨ w = 967 ∨ w = 971 ∨ w = 977 ∨ w = 983 ∨ w = 991 ∨ w = 997 ∨ w = 1009 ∨ w = 1013 ∨ w = 1019 ∨ w = 1021 ∨ w = 1031 ∨ w = 1033 ∨ w = 1039 ∨ w = 1049 ∨ w = 1051 ∨ w = 1061 ∨ w = 1063 ∨ w = 1069 ∨ w = 1087 ∨ w = 1091 ∨ w = 1093 ∨ w = 1097 ∨ w = 1103 ∨ w = 1109 ∨ w = 1117 ∨ w = 1123 ∨ w = 1129 ∨ w = 1151 ∨ w = 1153 ∨ w = 1163 ∨ w = 1171 ∨ w = 1181 ∨ w = 1187 ∨ w = 1193 ∨ w = 1201 ∨ w = 1213 ∨ w = 1217 ∨ w = 1223 ∨ w = 1229 ∨ w = 1231 ∨ w = 1237 ∨ w = 1249 ∨ w = 1259 ∨ w = 1277 ∨ w = 1279 ∨ w = 1283 ∨ w = 1289 ∨ w = 1291 ∨ w = 1297 ∨ w = 1301 ∨ w = 1303 ∨ w = 1307 ∨ w = 1319 ∨ w = 1321 ∨ w = 1327 ∨ w = 1361 ∨ w = 1367 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P24_31 (v : ℕ) (hv : v.Prime) (h1 : 24 ≤ v) (h2 : v < 31) : v = 29 := by
  have key : ∀ w, 24 ≤ w → w < 31 → (∃ m, m < 6 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 29 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P24_39 (v : ℕ) (hv : v.Prime) (h1 : 24 ≤ v) (h2 : v < 39) : v = 29 ∨ v = 31 ∨ v = 37 := by
  have key : ∀ w, 24 ≤ w → w < 39 → (∃ m, m < 7 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 29 ∨ w = 31 ∨ w = 37 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P24_206 (v : ℕ) (hv : v.Prime) (h1 : 24 ≤ v) (h2 : v < 206) : v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 ∨ v = 71 ∨ v = 73 ∨ v = 79 ∨ v = 83 ∨ v = 89 ∨ v = 97 ∨ v = 101 ∨ v = 103 ∨ v = 107 ∨ v = 109 ∨ v = 113 ∨ v = 127 ∨ v = 131 ∨ v = 137 ∨ v = 139 ∨ v = 149 ∨ v = 151 ∨ v = 157 ∨ v = 163 ∨ v = 167 ∨ v = 173 ∨ v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 := by
  have key : ∀ w, 24 ≤ w → w < 206 → (∃ m, m < 15 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 ∨ w = 71 ∨ w = 73 ∨ w = 79 ∨ w = 83 ∨ w = 89 ∨ w = 97 ∨ w = 101 ∨ w = 103 ∨ w = 107 ∨ w = 109 ∨ w = 113 ∨ w = 127 ∨ w = 131 ∨ w = 137 ∨ w = 139 ∨ w = 149 ∨ w = 151 ∨ w = 157 ∨ w = 163 ∨ w = 167 ∨ w = 173 ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P30_33 (v : ℕ) (hv : v.Prime) (h1 : 30 ≤ v) (h2 : v < 33) : v = 31 := by
  have key : ∀ w, 30 ≤ w → w < 33 → (∃ m, m < 6 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 31 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P30_111 (v : ℕ) (hv : v.Prime) (h1 : 30 ≤ v) (h2 : v < 111) : v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 ∨ v = 71 ∨ v = 73 ∨ v = 79 ∨ v = 83 ∨ v = 89 ∨ v = 97 ∨ v = 101 ∨ v = 103 ∨ v = 107 ∨ v = 109 := by
  have key : ∀ w, 30 ≤ w → w < 111 → (∃ m, m < 11 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 ∨ w = 71 ∨ w = 73 ∨ w = 79 ∨ w = 83 ∨ w = 89 ∨ w = 97 ∨ w = 101 ∨ w = 103 ∨ w = 107 ∨ w = 109 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P32_99 (v : ℕ) (hv : v.Prime) (h1 : 32 ≤ v) (h2 : v < 99) : v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 ∨ v = 71 ∨ v = 73 ∨ v = 79 ∨ v = 83 ∨ v = 89 ∨ v = 97 := by
  have key : ∀ w, 32 ≤ w → w < 99 → (∃ m, m < 10 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 ∨ w = 71 ∨ w = 73 ∨ w = 79 ∨ w = 83 ∨ w = 89 ∨ w = 97 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P38_79 (v : ℕ) (hv : v.Prime) (h1 : 38 ≤ v) (h2 : v < 79) : v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 ∨ v = 71 ∨ v = 73 := by
  have key : ∀ w, 38 ≤ w → w < 79 → (∃ m, m < 9 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 ∨ w = 71 ∨ w = 73 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P42_72 (v : ℕ) (hv : v.Prime) (h1 : 42 ≤ v) (h2 : v < 72) : v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 ∨ v = 71 := by
  have key : ∀ w, 42 ≤ w → w < 72 → (∃ m, m < 9 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 ∨ w = 71 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P44_69 (v : ℕ) (hv : v.Prime) (h1 : 44 ≤ v) (h2 : v < 69) : v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 := by
  have key : ∀ w, 44 ≤ w → w < 69 → (∃ m, m < 9 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P48_65 (v : ℕ) (hv : v.Prime) (h1 : 48 ≤ v) (h2 : v < 65) : v = 53 ∨ v = 59 ∨ v = 61 := by
  have key : ∀ w, 48 ≤ w → w < 65 → (∃ m, m < 9 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 53 ∨ w = 59 ∨ w = 61 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem P54_60 (v : ℕ) (hv : v.Prime) (h1 : 54 ≤ v) (h2 : v < 60) : v = 59 := by
  have key : ∀ w, 54 ≤ w → w < 60 → (∃ m, m < 8 ∧ 2 ≤ m ∧ m < w ∧ w % m = 0) ∨ w = 59 := by decide +kernel
  rcases key v h1 h2 with ⟨m, -, hm2, hmw, hmod⟩ | h
  · rcases hv.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact h

set_option maxHeartbeats 0 in
theorem c1 (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) (me : e % 2 = 1) (ke : d < e) (dae : a ≠ e) (dbe : b ≠ e) (dce : c ≠ e) (dde : d ≠ e) (h35 : ¬ (a = 3 ∧ b = 5)) :
    ((1 / (1 + 1) + 1 / ((e : ℚ) + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1)) : ℚ) ≠ 1 := by
  rcases le_or_gt 8 a with h | h
  · exact ne_of_lt (lt_of_le_of_lt (anti a b c d e 8 10 12 14 16  h (by omega) (by omega) (by omega) (by omega)) (by norm_num ))
  · rcases P3_8 a ha (by omega) h with rfl | rfl | rfl
    · rcases le_or_gt 20 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 3 b c d e 3 20 22 24 26 le_rfl h (by omega) (by omega) (by omega)) (by norm_num ))
      · rcases P4_20 b hb (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (h35 ⟨rfl, rfl⟩).elim
        · rcases le_or_gt 56 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 c d e 3 7 56 58 60 le_rfl le_rfl h (by omega) (by omega)) (by norm_num ))
          · rcases P8_56 c hc (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ne_of_gt (lo3t1 3 7 11 d e (by norm_num ))
            · exact ne_of_gt (lo3t1 3 7 13 d e (by norm_num ))
            · exact ne_of_gt (lo3t1 3 7 17 d e (by norm_num ))
            · rcases le_or_gt 1369 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 d e 3 7 19 1369 1371 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P20_1369 d hd (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ne_of_gt (lo4t1 3 7 19 23 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 29 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 31 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 37 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 41 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 43 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 47 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 53 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 59 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 61 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 67 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 71 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 73 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 79 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 83 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 89 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 97 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 101 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 103 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 107 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 109 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 113 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 127 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 131 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 137 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 139 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 149 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 151 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 157 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 163 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 167 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 173 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 179 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 181 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 191 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 193 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 197 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 199 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 211 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 223 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 227 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 229 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 233 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 239 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 241 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 251 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 257 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 263 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 269 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 271 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 277 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 281 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 283 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 293 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 307 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 311 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 313 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 317 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 331 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 337 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 347 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 349 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 353 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 359 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 367 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 373 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 379 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 383 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 389 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 397 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 401 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 409 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 419 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 421 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 431 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 433 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 439 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 443 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 449 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 457 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 461 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 463 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 467 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 479 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 487 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 491 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 499 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 503 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 509 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 521 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 523 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 541 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 547 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 557 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 563 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 569 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 571 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 577 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 587 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 593 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 599 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 601 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 607 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 613 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 617 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 619 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 631 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 641 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 643 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 647 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 653 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 659 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 661 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 673 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 677 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 19 683 e (by norm_num ))
                · rcases le_or_gt e 71459 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 691 71459 3 7 19 691 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 691 e 3 7 19 691 71460 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 28928 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 701 28928 3 7 19 701 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 701 e 3 7 19 701 28929 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 19758 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 709 19758 3 7 19 709 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 709 e 3 7 19 709 19759 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 14252 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 719 14252 3 7 19 719 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 719 e 3 7 19 719 14253 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 11706 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 727 11706 3 7 19 727 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 727 e 3 7 19 727 11707 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 10347 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 733 10347 3 7 19 733 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 733 e 3 7 19 733 10348 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 9286 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 739 9286 3 7 19 739 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 739 e 3 7 19 739 9287 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 8699 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 743 8699 3 7 19 743 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 743 e 3 7 19 743 8700 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 7737 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 751 7737 3 7 19 751 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 751 e 3 7 19 751 7738 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 7154 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 757 7154 3 7 19 757 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 757 e 3 7 19 757 7155 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 6816 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 761 6816 3 7 19 761 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 761 e 3 7 19 761 6817 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 6237 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 769 6237 3 7 19 769 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 769 e 3 7 19 769 6238 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 5986 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 773 5986 3 7 19 773 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 773 e 3 7 19 773 5987 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 5263 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 787 5263 3 7 19 787 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 787 e 3 7 19 787 5264 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 4856 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 797 4856 3 7 19 797 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 797 e 3 7 19 797 4857 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 4455 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 809 4455 3 7 19 809 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 809 e 3 7 19 809 4456 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 4395 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 811 4395 3 7 19 811 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 811 e 3 7 19 811 4396 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 4124 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 821 4124 3 7 19 821 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 821 e 3 7 19 821 4125 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 4074 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 823 4074 3 7 19 823 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 823 e 3 7 19 823 4075 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 3979 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 827 3979 3 7 19 827 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 827 e 3 7 19 827 3980 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 3933 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 829 3933 3 7 19 829 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 829 e 3 7 19 829 3934 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 3723 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 839 3723 3 7 19 839 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 839 e 3 7 19 839 3724 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 3471 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 853 3471 3 7 19 853 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 853 e 3 7 19 853 3472 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 3406 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 857 3406 3 7 19 857 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 857 e 3 7 19 857 3407 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 3375 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 859 3375 3 7 19 859 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 859 e 3 7 19 859 3376 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 3315 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 863 3315 3 7 19 863 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 863 e 3 7 19 863 3316 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 3124 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 877 3124 3 7 19 877 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 877 e 3 7 19 877 3125 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 3074 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 881 3074 3 7 19 881 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 881 e 3 7 19 881 3075 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 3050 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 883 3050 3 7 19 883 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 883 e 3 7 19 883 3051 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 3003 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 887 3003 3 7 19 887 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 887 e 3 7 19 887 3004 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2795 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 907 2795 3 7 19 907 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 907 e 3 7 19 907 2796 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2758 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 911 2758 3 7 19 911 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 911 e 3 7 19 911 2759 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2687 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 919 2687 3 7 19 919 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 919 e 3 7 19 919 2688 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2605 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 929 2605 3 7 19 929 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 929 e 3 7 19 929 2606 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2544 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 937 2544 3 7 19 937 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 937 e 3 7 19 937 2545 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2515 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 941 2515 3 7 19 941 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 941 e 3 7 19 941 2516 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2473 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 947 2473 3 7 19 947 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 947 e 3 7 19 947 2474 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2433 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 953 2433 3 7 19 953 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 953 e 3 7 19 953 2434 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2347 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 967 2347 3 7 19 967 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 967 e 3 7 19 967 2348 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2324 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 971 2324 3 7 19 971 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 971 e 3 7 19 971 2325 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2290 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 977 2290 3 7 19 977 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 977 e 3 7 19 977 2291 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2258 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 983 2258 3 7 19 983 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 983 e 3 7 19 983 2259 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2217 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 991 2217 3 7 19 991 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 991 e 3 7 19 991 2218 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2187 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 997 2187 3 7 19 997 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 997 e 3 7 19 997 2188 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2132 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1009 2132 3 7 19 1009 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1009 e 3 7 19 1009 2133 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2114 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1013 2114 3 7 19 1013 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1013 e 3 7 19 1013 2115 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2088 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1019 2088 3 7 19 1019 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1019 e 3 7 19 1019 2089 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2080 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1021 2080 3 7 19 1021 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1021 e 3 7 19 1021 2081 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2040 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1031 2040 3 7 19 1031 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1031 e 3 7 19 1031 2041 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2032 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1033 2032 3 7 19 1033 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1033 e 3 7 19 1033 2033 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2009 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1039 2009 3 7 19 1039 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1039 e 3 7 19 1039 2010 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1973 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1049 1973 3 7 19 1049 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1049 e 3 7 19 1049 1974 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1966 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1051 1966 3 7 19 1051 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1051 e 3 7 19 1051 1967 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1932 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1061 1932 3 7 19 1061 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1061 e 3 7 19 1061 1933 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1925 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1063 1925 3 7 19 1063 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1063 e 3 7 19 1063 1926 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1906 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1069 1906 3 7 19 1069 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1069 e 3 7 19 1069 1907 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1851 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1087 1851 3 7 19 1087 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1087 e 3 7 19 1087 1852 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1840 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1091 1840 3 7 19 1091 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1091 e 3 7 19 1091 1841 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1834 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1093 1834 3 7 19 1093 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1093 e 3 7 19 1093 1835 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1823 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1097 1823 3 7 19 1097 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1097 e 3 7 19 1097 1824 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1807 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1103 1807 3 7 19 1103 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1103 e 3 7 19 1103 1808 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1791 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1109 1791 3 7 19 1109 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1109 e 3 7 19 1109 1792 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1770 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1117 1770 3 7 19 1117 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1117 e 3 7 19 1117 1771 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1755 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1123 1755 3 7 19 1123 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1123 e 3 7 19 1123 1756 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1741 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1129 1741 3 7 19 1129 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1129 e 3 7 19 1129 1742 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1691 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1151 1691 3 7 19 1151 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1151 e 3 7 19 1151 1692 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1687 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1153 1687 3 7 19 1153 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1153 e 3 7 19 1153 1688 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1666 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1163 1666 3 7 19 1163 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1163 e 3 7 19 1163 1667 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1650 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1171 1650 3 7 19 1171 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1171 e 3 7 19 1171 1651 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1630 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1181 1630 3 7 19 1181 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1181 e 3 7 19 1181 1631 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1619 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1187 1619 3 7 19 1187 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1187 e 3 7 19 1187 1620 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1608 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1193 1608 3 7 19 1193 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1193 e 3 7 19 1193 1609 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1594 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1201 1594 3 7 19 1201 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1201 e 3 7 19 1201 1595 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1573 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1213 1573 3 7 19 1213 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1213 e 3 7 19 1213 1574 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1566 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1217 1566 3 7 19 1217 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1217 e 3 7 19 1217 1567 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1556 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1223 1556 3 7 19 1223 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1223 e 3 7 19 1223 1557 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1547 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1229 1547 3 7 19 1229 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1229 e 3 7 19 1229 1548 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1544 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1231 1544 3 7 19 1231 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1231 e 3 7 19 1231 1545 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1534 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1237 1534 3 7 19 1237 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1237 e 3 7 19 1237 1535 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1516 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1249 1516 3 7 19 1249 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1249 e 3 7 19 1249 1517 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1502 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1259 1502 3 7 19 1259 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1259 e 3 7 19 1259 1503 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1477 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1277 1477 3 7 19 1277 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1277 e 3 7 19 1277 1478 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1474 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1279 1474 3 7 19 1279 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1279 e 3 7 19 1279 1475 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1469 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1283 1469 3 7 19 1283 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1283 e 3 7 19 1283 1470 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1461 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1289 1461 3 7 19 1289 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1289 e 3 7 19 1289 1462 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1459 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1291 1459 3 7 19 1291 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1291 e 3 7 19 1291 1460 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1451 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1297 1451 3 7 19 1297 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1297 e 3 7 19 1297 1452 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1446 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1301 1446 3 7 19 1301 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1301 e 3 7 19 1301 1447 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1444 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1303 1444 3 7 19 1303 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1303 e 3 7 19 1303 1445 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1439 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1307 1439 3 7 19 1307 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1307 e 3 7 19 1307 1440 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1424 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1319 1424 3 7 19 1319 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1319 e 3 7 19 1319 1425 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1422 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1321 1422 3 7 19 1321 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1321 e 3 7 19 1321 1423 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1415 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1327 1415 3 7 19 1327 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1327 e 3 7 19 1327 1416 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1378 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1361 1378 3 7 19 1361 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1361 e 3 7 19 1361 1379 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1372 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 1367 1372 3 7 19 1367 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 1367 e 3 7 19 1367 1373 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt 206 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 d e 3 7 23 206 208 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P24_206 d hd (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ne_of_gt (lo4t1 3 7 23 29 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 23 31 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 23 37 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 23 41 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 23 43 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 23 47 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 23 53 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 23 59 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 23 61 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 23 67 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 23 71 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 23 73 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 23 79 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 23 83 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 23 89 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 23 97 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 23 101 e (by norm_num ))
                · rcases le_or_gt e 70566 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 103 70566 3 7 23 103 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 103 e 3 7 23 103 70567 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 2709 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 107 2709 3 7 23 107 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 107 e 3 7 23 107 2710 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1862 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 109 1862 3 7 23 109 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 109 e 3 7 23 109 1863 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 1169 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 113 1169 3 7 23 113 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 113 e 3 7 23 113 1170 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 551 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 127 551 3 7 23 127 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 127 e 3 7 23 127 552 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 487 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 131 487 3 7 23 131 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 131 e 3 7 23 131 488 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 419 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 137 419 3 7 23 137 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 137 e 3 7 23 137 420 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 402 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 139 402 3 7 23 139 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 139 e 3 7 23 139 403 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 337 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 149 337 3 7 23 149 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 149 e 3 7 23 149 338 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 327 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 151 327 3 7 23 151 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 151 e 3 7 23 151 328 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 302 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 157 302 3 7 23 157 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 157 e 3 7 23 157 303 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 282 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 163 282 3 7 23 163 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 163 e 3 7 23 163 283 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 271 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 167 271 3 7 23 167 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 167 e 3 7 23 167 272 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 257 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 173 257 3 7 23 173 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 173 e 3 7 23 173 258 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 245 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 179 245 3 7 23 179 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 179 e 3 7 23 179 246 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 241 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 181 241 3 7 23 181 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 181 e 3 7 23 181 242 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 225 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 191 225 3 7 23 191 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 191 e 3 7 23 191 226 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 222 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 193 222 3 7 23 193 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 193 e 3 7 23 193 223 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 217 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 197 217 3 7 23 197 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 197 e 3 7 23 197 218 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 215 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 199 215 3 7 23 199 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 199 e 3 7 23 199 216 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt 111 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 29 d e 3 7 29 111 113 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P30_111 d hd (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ne_of_gt (lo4t1 3 7 29 31 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 29 37 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 29 41 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 29 43 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 29 47 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 29 53 e (by norm_num ))
                · rcases le_or_gt e 838 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 29 59 838 3 7 29 59 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 29 59 e 3 7 29 59 839 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 578 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 29 61 578 3 7 29 61 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 29 61 e 3 7 29 61 579 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 317 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 29 67 317 3 7 29 67 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 29 67 e 3 7 29 67 318 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 251 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 29 71 251 3 7 29 71 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 29 71 e 3 7 29 71 252 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 230 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 29 73 230 3 7 29 73 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 29 73 e 3 7 29 73 231 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 186 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 29 79 186 3 7 29 79 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 29 79 e 3 7 29 79 187 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 167 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 29 83 167 3 7 29 83 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 29 83 e 3 7 29 83 168 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 147 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 29 89 147 3 7 29 89 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 29 89 e 3 7 29 89 148 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 130 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 29 97 130 3 7 29 97 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 29 97 e 3 7 29 97 131 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 123 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 29 101 123 3 7 29 101 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 29 101 e 3 7 29 101 124 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 120 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 29 103 120 3 7 29 103 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 29 103 e 3 7 29 103 121 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 115 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 29 107 115 3 7 29 107 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 29 107 e 3 7 29 107 116 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 113 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 29 109 113 3 7 29 109 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 29 109 e 3 7 29 109 114 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt 99 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 31 d e 3 7 31 99 101 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P32_99 d hd (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ne_of_gt (lo4t1 3 7 31 37 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 31 41 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 31 43 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 7 31 47 e (by norm_num ))
                · rcases le_or_gt e 710 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 31 53 710 3 7 31 53 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 31 53 e 3 7 31 53 711 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 307 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 31 59 307 3 7 31 59 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 31 59 e 3 7 31 59 308 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 263 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 31 61 263 3 7 31 61 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 31 61 e 3 7 31 61 264 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 191 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 31 67 191 3 7 31 67 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 31 67 e 3 7 31 67 192 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 165 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 31 71 165 3 7 31 71 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 31 71 e 3 7 31 71 166 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 155 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 31 73 155 3 7 31 73 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 31 73 e 3 7 31 73 156 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 134 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 31 79 134 3 7 31 79 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 31 79 e 3 7 31 79 135 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 124 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 31 83 124 3 7 31 83 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 31 83 e 3 7 31 83 125 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 112 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 31 89 112 3 7 31 89 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 31 89 e 3 7 31 89 113 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 102 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 31 97 102 3 7 31 97 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 31 97 e 3 7 31 97 103 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt 79 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 37 d e 3 7 37 79 81 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P38_79 d hd (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · rcases le_or_gt e 965 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 37 41 965 3 7 37 41 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 37 41 e 3 7 37 41 966 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 473 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 37 43 473 3 7 37 43 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 37 43 e 3 7 37 43 474 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 249 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 37 47 249 3 7 37 47 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 37 47 e 3 7 37 47 250 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 158 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 37 53 158 3 7 37 53 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 37 53 e 3 7 37 53 159 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 122 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 37 59 122 3 7 37 59 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 37 59 e 3 7 37 59 123 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 114 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 37 61 114 3 7 37 61 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 37 61 e 3 7 37 61 115 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 98 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 37 67 98 3 7 37 67 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 37 67 e 3 7 37 67 99 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 90 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 37 71 90 3 7 37 71 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 37 71 e 3 7 37 71 91 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 87 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 37 73 87 3 7 37 73 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 37 73 e 3 7 37 73 88 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt 72 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 41 d e 3 7 41 72 74 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P42_72 d hd (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · rcases le_or_gt e 216 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 41 43 216 3 7 41 43 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 41 43 e 3 7 41 43 217 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 153 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 41 47 153 3 7 41 47 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 41 47 e 3 7 41 47 154 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 113 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 41 53 113 3 7 41 53 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 41 53 e 3 7 41 53 114 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 93 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 41 59 93 3 7 41 59 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 41 59 e 3 7 41 59 94 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 88 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 41 61 88 3 7 41 61 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 41 61 e 3 7 41 61 89 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 78 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 41 67 78 3 7 41 67 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 41 67 e 3 7 41 67 79 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 73 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 41 71 73 3 7 41 71 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 41 71 e 3 7 41 71 74 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt 69 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 43 d e 3 7 43 69 71 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P44_69 d hd (by omega) h with rfl | rfl | rfl | rfl | rfl
                · rcases le_or_gt e 131 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 43 47 131 3 7 43 47 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 43 47 e 3 7 43 47 132 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 100 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 43 53 100 3 7 43 53 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 43 53 e 3 7 43 53 101 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 84 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 43 59 84 3 7 43 59 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 43 59 e 3 7 43 59 85 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 80 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 43 61 80 3 7 43 61 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 43 61 e 3 7 43 61 81 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 72 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 43 67 72 3 7 43 67 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 43 67 e 3 7 43 67 73 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt 65 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 47 d e 3 7 47 65 67 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P48_65 d hd (by omega) h with rfl | rfl | rfl
                · rcases le_or_gt e 84 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 47 53 84 3 7 47 53 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 47 53 e 3 7 47 53 85 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 72 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 47 59 72 3 7 47 59 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 47 59 e 3 7 47 59 73 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 69 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 47 61 69 3 7 47 61 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 47 61 e 3 7 47 61 70 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt 60 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 53 d e 3 7 53 60 62 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P54_60 d hd (by omega) h with rfl
                · rcases le_or_gt e 61 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 53 59 61 3 7 53 59 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 53 59 e 3 7 53 59 62 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt 31 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 c d e 3 11 31 33 35 le_rfl le_rfl h (by omega) (by omega)) (by norm_num ))
          · rcases P12_31 c hc (by omega) h with rfl | rfl | rfl | rfl | rfl
            · rcases le_or_gt 99 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 13 d e 3 11 13 99 101 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P14_99 d hd (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ne_of_gt (lo4t1 3 11 13 17 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 11 13 19 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 11 13 23 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 11 13 29 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 11 13 31 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 11 13 37 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 11 13 41 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 11 13 43 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 11 13 47 e (by norm_num ))
                · rcases le_or_gt e 665 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 13 53 665 3 11 13 53 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 13 53 e 3 11 13 53 666 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 298 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 13 59 298 3 11 13 59 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 13 59 e 3 11 13 59 299 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 257 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 13 61 257 3 11 13 61 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 13 61 e 3 11 13 61 258 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 188 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 13 67 188 3 11 13 67 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 13 67 e 3 11 13 67 189 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 162 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 13 71 162 3 11 13 71 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 13 71 e 3 11 13 71 163 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 153 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 13 73 153 3 11 13 73 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 13 73 e 3 11 13 73 154 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 132 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 13 79 132 3 11 13 79 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 13 79 e 3 11 13 79 133 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 122 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 13 83 122 3 11 13 83 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 13 83 e 3 11 13 83 123 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 111 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 13 89 111 3 11 13 89 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 13 89 e 3 11 13 89 112 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 101 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 13 97 101 3 11 13 97 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 13 97 e 3 11 13 97 102 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt 55 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 17 d e 3 11 17 55 57 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P18_55 d hd (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ne_of_gt (lo4t1 3 11 17 19 e (by norm_num ))
                · exact ne_of_gt (lo4t1 3 11 17 23 e (by norm_num ))
                · rcases le_or_gt e 447 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 17 29 447 3 11 17 29 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 17 29 e 3 11 17 29 448 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 232 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 17 31 232 3 11 17 31 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 17 31 e 3 11 17 31 233 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 108 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 17 37 108 3 11 17 37 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 17 37 e 3 11 17 37 109 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 84 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 17 41 84 3 11 17 41 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 17 41 e 3 11 17 41 85 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 77 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 17 43 77 3 11 17 43 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 17 43 e 3 11 17 43 78 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 67 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 17 47 67 3 11 17 47 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 17 47 e 3 11 17 47 68 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 58 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 17 53 58 3 11 17 53 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 17 53 e 3 11 17 53 59 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt 47 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 19 d e 3 11 19 47 49 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P20_47 d hd (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ne_of_gt (lo4t1 3 11 19 23 e (by norm_num ))
                · rcases le_or_gt e 129 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 19 29 129 3 11 19 29 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 19 29 e 3 11 19 29 130 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 101 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 19 31 101 3 11 19 31 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 19 31 e 3 11 19 31 102 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 67 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 19 37 67 3 11 19 37 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 19 37 e 3 11 19 37 68 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 57 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 19 41 57 3 11 19 41 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 19 41 e 3 11 19 41 58 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 53 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 19 43 53 3 11 19 43 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 19 43 e 3 11 19 43 54 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt 39 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 23 d e 3 11 23 39 41 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P24_39 d hd (by omega) h with rfl | rfl | rfl
                · rcases le_or_gt e 62 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 23 29 62 3 11 23 29 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 23 29 e 3 11 23 29 63 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 54 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 23 31 54 3 11 23 31 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 23 31 e 3 11 23 31 55 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 42 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 23 37 42 3 11 23 37 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 23 37 e 3 11 23 37 43 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt 33 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 29 d e 3 11 29 33 35 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P30_33 d hd (by omega) h with rfl
                · rcases le_or_gt e 37 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 29 31 37 3 11 29 31 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 29 31 e 3 11 29 31 38 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt 27 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 c d e 3 13 27 29 31 le_rfl le_rfl h (by omega) (by omega)) (by norm_num ))
          · rcases P14_27 c hc (by omega) h with rfl | rfl | rfl
            · rcases le_or_gt 41 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 17 d e 3 13 17 41 43 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P18_41 d hd (by omega) h with rfl | rfl | rfl | rfl | rfl
                · exact ne_of_gt (lo4t1 3 13 17 19 e (by norm_num ))
                · rcases le_or_gt e 181 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 17 23 181 3 13 17 23 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 17 23 e 3 13 17 23 182 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 71 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 17 29 71 3 13 17 29 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 17 29 e 3 13 17 29 72 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 62 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 17 31 62 3 13 17 31 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 17 31 e 3 13 17 31 63 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 47 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 17 37 47 3 13 17 37 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 17 37 e 3 13 17 37 48 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt 37 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 19 d e 3 13 19 37 39 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P20_37 d hd (by omega) h with rfl | rfl | rfl
                · rcases le_or_gt e 90 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 19 23 90 3 13 19 23 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 19 23 e 3 13 19 23 91 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 51 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 19 29 51 3 13 19 29 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 19 29 e 3 13 19 29 52 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 46 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 19 31 46 3 13 19 31 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 19 31 e 3 13 19 31 47 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt 31 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 23 d e 3 13 23 31 33 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P24_31 d hd (by omega) h with rfl
                · rcases le_or_gt e 35 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 23 29 35 3 13 23 29 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 23 29 e 3 13 23 29 36 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt 23 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 17 c d e 3 17 23 25 27 le_rfl le_rfl h (by omega) (by omega)) (by norm_num ))
          · rcases P18_23 c hc (by omega) h with rfl
            · rcases le_or_gt 28 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 17 19 d e 3 17 19 28 30 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P20_28 d hd (by omega) h with rfl
                · rcases le_or_gt e 36 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 17 19 23 36 3 17 19 23 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 3 17 19 23 e 3 17 19 23 37 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt 22 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 19 c d e 3 19 22 24 26 le_rfl le_rfl h (by omega) (by omega)) (by norm_num ))
          · exact (P20_22 c hc (by omega) h).elim
    · rcases le_or_gt 13 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 5 b c d e 5 13 15 17 19 le_rfl h (by omega) (by omega) (by omega)) (by norm_num ))
      · rcases P6_13 b hb (by omega) h with rfl | rfl
        · rcases le_or_gt 22 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 c d e 5 7 22 24 26 le_rfl le_rfl h (by omega) (by omega)) (by norm_num ))
          · rcases P8_22 c hc (by omega) h with rfl | rfl | rfl | rfl
            · rcases le_or_gt 46 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 11 d e 5 7 11 46 48 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P12_46 d hd (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ne_of_gt (lo4t1 5 7 11 13 e (by norm_num ))
                · exact ne_of_gt (lo4t1 5 7 11 17 e (by norm_num ))
                · exact ne_of_gt (lo4t1 5 7 11 19 e (by norm_num ))
                · rcases le_or_gt e 1838 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 11 23 1838 5 7 11 23 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 11 23 e 5 7 11 23 1839 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 113 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 11 29 113 5 7 11 29 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 11 29 e 5 7 11 29 114 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 91 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 11 31 91 5 7 11 31 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 11 31 e 5 7 11 31 92 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 62 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 11 37 62 5 7 11 37 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 11 37 e 5 7 11 37 63 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 53 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 11 41 53 5 7 11 41 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 11 41 e 5 7 11 41 54 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 50 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 11 43 50 5 7 11 43 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 11 43 e 5 7 11 43 51 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt 36 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 13 d e 5 7 13 36 38 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P14_36 d hd (by omega) h with rfl | rfl | rfl | rfl | rfl
                · exact ne_of_gt (lo4t1 5 7 13 17 e (by norm_num ))
                · rcases le_or_gt e 258 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 13 19 258 5 7 13 19 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 13 19 e 5 7 13 19 259 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 81 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 13 23 81 5 7 13 23 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 13 23 e 5 7 13 23 82 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 48 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 13 29 48 5 7 13 29 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 13 29 e 5 7 13 29 49 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 43 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 13 31 43 5 7 13 31 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 13 31 e 5 7 13 31 44 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt 27 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 17 d e 5 7 17 27 29 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P18_27 d hd (by omega) h with rfl | rfl
                · rcases le_or_gt e 50 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 17 19 50 5 7 17 19 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 17 19 e 5 7 17 19 51 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 35 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 17 23 35 5 7 17 23 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 17 23 e 5 7 17 23 36 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt 25 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 19 d e 5 7 19 25 27 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P20_25 d hd (by omega) h with rfl
                · rcases le_or_gt e 29 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 19 23 29 5 7 19 23 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 19 23 e 5 7 19 23 30 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt 16 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 5 11 c d e 5 11 16 18 20 le_rfl le_rfl h (by omega) (by omega)) (by norm_num ))
          · rcases P12_16 c hc (by omega) h with rfl
            · rcases le_or_gt 20 d with h | h
              · exact ne_of_lt (lt_of_le_of_lt (anti 5 11 13 d e 5 11 13 20 22 le_rfl le_rfl le_rfl h (by omega)) (by norm_num ))
              · rcases P14_20 d hd (by omega) h with rfl | rfl
                · rcases le_or_gt e 25 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 11 13 17 25 5 11 13 17 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 5 11 13 17 e 5 11 13 17 26 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
                · rcases le_or_gt e 21 with h | h
                  · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 11 13 19 21 5 11 13 19 e le_rfl le_rfl le_rfl le_rfl h))
                  · exact ne_of_lt (lt_of_le_of_lt (anti 5 11 13 19 e 5 11 13 19 22 le_rfl le_rfl le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 11 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 7 b c d e 7 11 13 15 17 le_rfl h (by omega) (by omega) (by omega)) (by norm_num ))
      · exact (P8_11 b hb (by omega) h).elim

theorem not_int_of_five_odd_primes (a b c d e : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (td : 2 < d) (te : 2 < e) (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nae : a ≠ e) (nbc : b ≠ c) (nbd : b ≠ d) (nbe : b ≠ e) (ncd : c ≠ d) (nce : c ≠ e) (nde : d ≠ e) (kb : a < b) (kc : b < c) (kd : c < d) (ke : d < e) (h35 : ¬ (a = 3 ∧ b = 5)) (z : ℤ) :
    ∑ d ∈ ((a * b * c * d * e : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq a b c d e ha hb hc hd he ta tb tc td te nab nac nad nae nbc nbd nbe ncd nce nde] at hz
  have ma : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two (by omega))
  have mb : b % 2 = 1 := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
  have mc : c % 2 = 1 := Nat.odd_iff.mp (hc.odd_of_ne_two (by omega))
  have md : d % 2 = 1 := Nat.odd_iff.mp (hd.odd_of_ne_two (by omega))
  have me : e % 2 = 1 := Nat.odd_iff.mp (he.odd_of_ne_two (by omega))
  have h0 : 0 < ((1 / (1 + 1) + 1 / ((e : ℚ) + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1)) : ℚ) := by
    positivity
  have h2' : ((1 / (1 + 1) + 1 / ((e : ℚ) + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (e : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (e : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) * (e : ℚ) + 1)) : ℚ) < 2 :=
    lt_of_le_of_lt (anti a b c d e 3 5 7 9 11 (by omega) (by omega) (by omega) (by omega) (by omega)) (by norm_num )
  have hne1 := c1 a b c d e ha hb hc hd he ma (by omega) mb kb nab mc kc nac nbc md kd nad nbd ncd me ke nae nbe nce nde h35
  rw [hz] at h0 h2' hne1
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 2 := by exact_mod_cast h2'
  have e1 : z ≠ 1 := by
    rintro rfl
    exact hne1 (by norm_num)
  omega

end OMA315770F12

namespace OMA.R_mo_315770_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Five odd primes 3 < 5 < c < d < e with c = 79.
def H1 : Prop :=
  ∀ c d e : ℕ, c.Prime → d.Prime → e.Prime → 5 < c → c < d → d < e → c = 79 →
    ∀ z : ℤ, ∑ m ∈ (3 * 5 * c * d * e).divisors, (1 : ℚ) / ((m : ℚ) + 1) ≠ z

-- Five odd primes 3 < 5 < c < d < e with c ≠ 79.
def H2 : Prop :=
  ∀ c d e : ℕ, c.Prime → d.Prime → e.Prime → 5 < c → c < d → d < e → c ≠ 79 →
    ∀ z : ℤ, ∑ m ∈ (3 * 5 * c * d * e).divisors, (1 : ℚ) / ((m : ℚ) + 1) ≠ z

-- The step outside n = a b c d e with odd primes a < b < c < d < e.
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → 3 ≤ n.primeFactors.card →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 2 * p * q) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 4 * p * q) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ n = 2 * p * q * r) →
    (¬ ∃ k q e : ℕ, k ∣ n ∧ q.Prime ∧ 0 < e ∧ q ^ e ∣ n / k + 1 ∧ k ≤ q ^ e ∧
      n < (q ^ e + k) * (q ^ e - 1)) →
    Odd n →
    (¬ ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ r < s ∧
      n = p * q * r * s) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ 2 < r ∧ p ≠ r ∧ q ≠ r ∧
      n = p * q * r ^ 2) →
    (¬ ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧
      (n = a * b ^ 2 * c ^ 2 ∨ n = a ^ 2 * b * c ^ 2 ∨ n = a ^ 2 * b ^ 2 * c)) →
    (¬ ∃ a b c e : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ e.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧ c < e ∧
      (n = a ^ 2 * b * c * e ∨ n = a * b ^ 2 * c * e ∨ n = a * b * c ^ 2 * e ∨ n = a * b * c * e ^ 2)) →
    (¬ ∃ a b c k : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧ 3 ≤ k ∧
      (n = a * b * c ^ k ∨ n = a * b ^ k * c ∨ n = a ^ k * b * c)) →
    (¬ ∃ a b c d e : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ e.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧ c < d ∧
      d < e ∧ n = a * b * c * d * e) →
    4 ≤ n.primeFactors.card →
    ∀ z : ℤ, ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z

theorem main : H1 → H2 → H3 → OMA.R_mo_315770_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 n hn hcard x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 h4 z
  by_cases kf : ∃ a b c d e : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ e.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧ c < d ∧
      d < e ∧ n = a * b * c * d * e
  · obtain ⟨a, b, c, d, e, ha, hb, hc, hd, he, ta, kb, kc, kd, ke, rfl⟩ := kf
    by_cases h35 : a = 3 ∧ b = 5
    · obtain ⟨rfl, rfl⟩ := h35
      by_cases hs : c = 79
      · exact h1 c d e hc hd he kc kd ke hs z
      · exact h2 c d e hc hd he kc kd ke hs z
    · exact OMA315770F12.not_int_of_five_odd_primes a b c d e ha hb hc hd he ta (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) kb kc kd ke h35 z
  · exact h3 n hn hcard x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 kf h4 z

end OMA.R_mo_315770_R1_H2_R1_H2_R1_H1_R1_H2_R1
