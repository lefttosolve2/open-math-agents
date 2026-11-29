import OMAReductions.R_mo_487119_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step H1 of mo-487119.R1.H2.R1.H2.R1.H2.R1.H1.R1: n = 7q, q > 7 prime, q = 1 (mod 3).
-- The d-walk d_0 = 1, d_(j+1) = d_j + 1 + gcd(d_j, n) of n = 7q does not see q while d < q:
-- it is 1, 3, 5, 7, 15, ..., hitting 7, 21, 35, 49, 63, 77 at j = 3, 7, ..., 23, so d_24 = 85.
-- The test at j = 24 is gcd(2n + d_24 - 1, 49) = gcd(14q + 84, 49), divisible by 7 (the prime 7
-- of n itself: after the hit 77 = 7 * 11 the walk is 1 mod 7 and the test index is 49).
-- This needs q > 83 (every d_j, j < 24, is below q); the nine primes q = 1 (mod 3) with
-- 7 < q < 85 are checked by kernel evaluation of finalB.

namespace OMA.P487119p7
open OMA.S_mo_487119

theorem gq (q d : ℕ) (hq : q.Prime) (hd0 : 0 < d) (hdq : d < q) :
    Nat.gcd d (7 * q) = Nat.gcd d 7 :=
  Nat.Coprime.gcd_mul_right_cancel_right 7
    ((Nat.Prime.coprime_iff_not_dvd hq).2 (Nat.not_dvd_of_pos_of_lt hd0 hdq))

theorem stp (q d j e : ℕ) (hq : q.Prime)
    (h : Classical.choose MO487119N.dseq_ex (7 * q) j = d) (hd0 : 0 < d) (hdq : d < q)
    (he : d + 1 + Nat.gcd d 7 = e) :
    Classical.choose MO487119N.dseq_ex (7 * q) (j + 1) = e := by
  rw [MO487119N.dseq_succ, h, gq q d hq hd0 hdq, he]

theorem big (q : ℕ) (hq : q.Prime) (h85 : 85 ≤ q) : finalB (7 * q) ≠ 7 * q := by
  intro hfin
  have h0 : Classical.choose MO487119N.dseq_ex (7 * q) 0 = 1 := MO487119N.dseq_zero _
  have h1 : Classical.choose MO487119N.dseq_ex (7 * q) 1 = 3 :=
    stp q 1 0 3 hq h0 (by omega) (by omega) (by decide)
  have h2 : Classical.choose MO487119N.dseq_ex (7 * q) 2 = 5 :=
    stp q 3 1 5 hq h1 (by omega) (by omega) (by decide)
  have h3 : Classical.choose MO487119N.dseq_ex (7 * q) 3 = 7 :=
    stp q 5 2 7 hq h2 (by omega) (by omega) (by decide)
  have h4 : Classical.choose MO487119N.dseq_ex (7 * q) 4 = 15 :=
    stp q 7 3 15 hq h3 (by omega) (by omega) (by decide)
  have h5 : Classical.choose MO487119N.dseq_ex (7 * q) 5 = 17 :=
    stp q 15 4 17 hq h4 (by omega) (by omega) (by decide)
  have h6 : Classical.choose MO487119N.dseq_ex (7 * q) 6 = 19 :=
    stp q 17 5 19 hq h5 (by omega) (by omega) (by decide)
  have h7 : Classical.choose MO487119N.dseq_ex (7 * q) 7 = 21 :=
    stp q 19 6 21 hq h6 (by omega) (by omega) (by decide)
  have h8 : Classical.choose MO487119N.dseq_ex (7 * q) 8 = 29 :=
    stp q 21 7 29 hq h7 (by omega) (by omega) (by decide)
  have h9 : Classical.choose MO487119N.dseq_ex (7 * q) 9 = 31 :=
    stp q 29 8 31 hq h8 (by omega) (by omega) (by decide)
  have h10 : Classical.choose MO487119N.dseq_ex (7 * q) 10 = 33 :=
    stp q 31 9 33 hq h9 (by omega) (by omega) (by decide)
  have h11 : Classical.choose MO487119N.dseq_ex (7 * q) 11 = 35 :=
    stp q 33 10 35 hq h10 (by omega) (by omega) (by decide)
  have h12 : Classical.choose MO487119N.dseq_ex (7 * q) 12 = 43 :=
    stp q 35 11 43 hq h11 (by omega) (by omega) (by decide)
  have h13 : Classical.choose MO487119N.dseq_ex (7 * q) 13 = 45 :=
    stp q 43 12 45 hq h12 (by omega) (by omega) (by decide)
  have h14 : Classical.choose MO487119N.dseq_ex (7 * q) 14 = 47 :=
    stp q 45 13 47 hq h13 (by omega) (by omega) (by decide)
  have h15 : Classical.choose MO487119N.dseq_ex (7 * q) 15 = 49 :=
    stp q 47 14 49 hq h14 (by omega) (by omega) (by decide)
  have h16 : Classical.choose MO487119N.dseq_ex (7 * q) 16 = 57 :=
    stp q 49 15 57 hq h15 (by omega) (by omega) (by decide)
  have h17 : Classical.choose MO487119N.dseq_ex (7 * q) 17 = 59 :=
    stp q 57 16 59 hq h16 (by omega) (by omega) (by decide)
  have h18 : Classical.choose MO487119N.dseq_ex (7 * q) 18 = 61 :=
    stp q 59 17 61 hq h17 (by omega) (by omega) (by decide)
  have h19 : Classical.choose MO487119N.dseq_ex (7 * q) 19 = 63 :=
    stp q 61 18 63 hq h18 (by omega) (by omega) (by decide)
  have h20 : Classical.choose MO487119N.dseq_ex (7 * q) 20 = 71 :=
    stp q 63 19 71 hq h19 (by omega) (by omega) (by decide)
  have h21 : Classical.choose MO487119N.dseq_ex (7 * q) 21 = 73 :=
    stp q 71 20 73 hq h20 (by omega) (by omega) (by decide)
  have h22 : Classical.choose MO487119N.dseq_ex (7 * q) 22 = 75 :=
    stp q 73 21 75 hq h21 (by omega) (by omega) (by decide)
  have h23 : Classical.choose MO487119N.dseq_ex (7 * q) 23 = 77 :=
    stp q 75 22 77 hq h22 (by omega) (by omega) (by decide)
  have h24 : Classical.choose MO487119N.dseq_ex (7 * q) 24 = 85 :=
    stp q 77 23 85 hq h23 (by omega) (by omega) (by decide)
  have hg := MO487119N.reform (7 * q) (by omega) hfin 24 (by omega)
  rw [h24] at hg
  have h7 : 7 ∣ Nat.gcd (2 * (7 * q) + 85 - 1) (2 * 24 + 1) :=
    Nat.dvd_gcd (by omega) (by decide)
  rw [hg] at h7
  omega

theorem small (q : ℕ) (hq : q.Prime) (h7 : 7 < q) (h85 : q < 85) (h3 : q % 3 = 1) :
    finalB (7 * q) ≠ 7 * q := by
  interval_cases q <;> first | omega | (exfalso; revert hq; decide) | decide +kernel

end OMA.P487119p7

theorem OMA.solution : OMA.R_mo_487119_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro q hq h7 h3
  rcases Nat.lt_or_ge q 85 with h | h
  · exact OMA.P487119p7.small q hq h7 h h3
  · exact OMA.P487119p7.big q hq h
