import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R4.H1.R1.H1.R3.H2.R2.H2
-- Credit: @soumynona-dev
--
-- A prime of order d divides 2^d - 1. Distinct such primes are coprime, so
-- their product still divides the same Mersenne number.

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3_H2_R2.H2 := by
  intro d hd s hs
  classical
  suffices ∀ t, t ⊆ s → (∏ p ∈ t, p) ∣ 2 ^ d - 1 by
    exact this s (Finset.Subset.refl _)
  intro t ht
  induction t using Finset.induction with
  | empty => simp
  | insert p u hpu ih =>
    rw [Finset.prod_insert hpu]
    have hp := hs p (ht (Finset.mem_insert_self p u))
    have hu : ∀ q ∈ u, q.Prime ∧ orderOf (2 : ZMod q) = d :=
      fun q hq => hs q (ht (Finset.mem_insert_of_mem hq))
    have hrest : (∏ q ∈ u, q) ∣ 2 ^ d - 1 := ih (fun q hq => ht (Finset.mem_insert_of_mem hq))
    have hprime : p.Prime := hp.1
    haveI : Fact p.Prime := ⟨hprime⟩
    have hpow : (2 : ZMod p) ^ d = 1 := by
      simpa [hp.2] using pow_orderOf_eq_one (2 : ZMod p)
    have hunit : (2 : ZMod p) ≠ 0 := by
      intro h0
      have : (0 : ZMod p) ^ d = 1 := by simpa [h0] using hpow
      rw [zero_pow hd.ne'] at this
      exact one_ne_zero this.symm
    have hone : 1 ≤ 2 ^ d := one_le_pow₀ (by decide)
    have hzero : ((2 ^ d - 1 : ℕ) : ZMod p) = 0 := by
      have hcast : ((2 ^ d : ℕ) : ZMod p) = (2 : ZMod p) ^ d := by
        simpa using (Nat.cast_pow (2 : ℕ) d : ((2 ^ d : ℕ) : ZMod p) = (2 : ZMod p) ^ d)
      rw [Nat.cast_sub hone, Nat.cast_one, hcast]
      exact sub_eq_zero.mpr hpow
    have hpdiv : p ∣ 2 ^ d - 1 := (ZMod.natCast_eq_zero_iff (2 ^ d - 1) p).mp hzero
    have hcop : Nat.Coprime p (∏ q ∈ u, q) := by
      refine Nat.coprime_prod_right_iff.mpr ?_
      intro q hq
      have hqprime : q.Prime := (hu q hq).1
      have hne : p ≠ q := by
        intro h
        exact hpu (h ▸ hq)
      exact (Nat.coprime_primes hprime hqprime).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd hpdiv hrest
