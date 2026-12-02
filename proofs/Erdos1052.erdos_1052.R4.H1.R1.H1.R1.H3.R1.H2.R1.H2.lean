import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R4.H1.R1.H1.R1.H3.R1.H2.R1.H2
-- Credit: @soumynona-dev
--
-- Primes of order d multiply into 2^d - 1. If each is large enough that
-- p^C ≥ 2^d, fewer than C of them can fit under that product.

namespace Ord

lemma prod_dvd (d : ℕ) (hd : 0 < d) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ orderOf (2 : ZMod p) = d) :
    (∏ p ∈ s, p) ∣ 2 ^ d - 1 := by
  classical
  suffices ∀ t, t ⊆ s → (∏ p ∈ t, p) ∣ 2 ^ d - 1 by
    exact this s (Finset.Subset.refl _)
  intro t ht
  induction t using Finset.induction with
  | empty => simp
  | insert p u hpu ih =>
    rw [Finset.prod_insert hpu]
    have hp := hs p (ht (Finset.mem_insert_self p u))
    have hrest := ih (fun q hq => ht (Finset.mem_insert_of_mem hq))
    have hprime : p.Prime := hp.1
    haveI : Fact p.Prime := ⟨hprime⟩
    have hpow : (2 : ZMod p) ^ d = 1 := by
      simpa [hp.2] using pow_orderOf_eq_one (2 : ZMod p)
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
      have hqprime : q.Prime := (hs q (ht (Finset.mem_insert_of_mem hq))).1
      exact (Nat.coprime_primes hprime hqprime).mpr (by
        intro h
        exact hpu (h ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd hpdiv hrest

end Ord

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro C d hd S hS
  classical
  by_cases hS0 : S = ∅
  · simp [hS0]
  have hprod := Ord.prod_dvd d hd S (fun p hp =>
    ⟨(hS p hp).1, (hS p hp).2.1⟩)
  let P := ∏ p ∈ S, p
  have hPpos : 0 < P := by
    dsimp [P]
    exact Finset.prod_pos (fun p hp => (hS p hp).1.pos)
  have hMpos : 0 < 2 ^ d - 1 := by
    have : 1 < 2 ^ d := Nat.one_lt_pow hd.ne' (by decide)
    omega
  have hPle : P ≤ 2 ^ d - 1 := Nat.le_of_dvd hMpos hprod
  have hPbig : 2 ≤ P := by
    obtain ⟨p, hp⟩ := Finset.nonempty_of_ne_empty hS0
    have hprime : p.Prime := (hS p hp).1
    have hmem : p ∣ P := Finset.dvd_prod_of_mem _ hp
    have : p ≤ P := Nat.le_of_dvd hPpos hmem
    exact le_trans hprime.two_le this
  by_cases hC : C = 0
  · obtain ⟨p, hp⟩ := Finset.nonempty_of_ne_empty hS0
    have hbig : 2 ^ d ≤ p ^ C := (hS p hp).2.2
    simp [hC, pow_zero] at hbig
    omega
  have hpow : 2 ^ (d * S.card) ≤ P ^ C := by
    calc
      2 ^ (d * S.card) = (2 ^ d) ^ S.card := by rw [pow_mul]
      _ = ∏ _p ∈ S, 2 ^ d := by simp [Finset.prod_const]
      _ ≤ ∏ p ∈ S, p ^ C := by
          refine Finset.prod_le_prod' ?_
          intro p hp
          exact (hS p hp).2.2
      _ = (∏ p ∈ S, p) ^ C := by rw [Finset.prod_pow]
      _ = P ^ C := rfl
  have hlt : P ^ C < 2 ^ (d * C) := by
    have hbase : P < 2 ^ d := by omega
    calc
      P ^ C < (2 ^ d) ^ C := Nat.pow_lt_pow_left hbase hC
      _ = 2 ^ (d * C) := by rw [← pow_mul]
  have hexp : d * S.card < d * C := by
    have h2 : 2 ^ (d * S.card) < 2 ^ (d * C) := lt_of_le_of_lt hpow hlt
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
  have hcard : S.card < C := by
    exact Nat.lt_of_mul_lt_mul_left hexp
  omega
