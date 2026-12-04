import OMAReductions.R_oeis_a066888_R1
import Mathlib

/-!
# Proof of `oeis-a066888.R1.H1`

`H1` is the range `n <= 40` of the A066888 conjecture: the interval `T n < p <= T (n + 1)`
contains a prime, so `a n`, which counts the primes there, is positive. One prime per interval is
enough, and the table below gives one for every `n` from 1 to 40. Each of the three side
conditions per case is a numeral fact: primality by `norm_num`, and the two interval bounds by the
kernel. This is the Legendre-type statement on triangular intervals, so the finite range is exactly
the part a rig can close.
-/

namespace OMA.Proof_oeis_a066888

open OMA.S_oeis_a066888

/-- A prime in the triangular interval puts a member in the counted `Finset`. -/
theorem pos_of_prime {n p : ℕ} (hp : Nat.Prime p) (hlt : T n < p) (hle : p ≤ T (n + 1)) :
    0 < a n := by
  unfold a
  refine Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, hle⟩, hp⟩⟩

end OMA.Proof_oeis_a066888

theorem OMA.solution : OMA.R_oeis_a066888_R1.H1 := by
  intro n hn hpos
  interval_cases n
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 2) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 5) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 7) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 11) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 17) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 23) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 29) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 37) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 47) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 59) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 67) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 79) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 97) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 107) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 127) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 137) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 157) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 173) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 191) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 211) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 233) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 257) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 277) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 307) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 331) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 353) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 379) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 409) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 439) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 467) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 499) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 541) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 563) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 599) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 631) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 673) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 709) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 743) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 787) (by norm_num) (by decide) (by decide)
  · refine OMA.Proof_oeis_a066888.pos_of_prime (p := 821) (by norm_num) (by decide) (by decide)
