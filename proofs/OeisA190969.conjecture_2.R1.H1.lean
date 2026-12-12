import OMAReductions.R_OeisA190969_conjecture_2_R1
import Mathlib

-- Proof of OeisA190969.conjecture_2.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `OeisA190969.conjecture_2.R1.H1`

1. Eliminates $p < 11$ for odd primes with $p \bmod 7 \in \{1, 2, 4\}$.
2. Proves `-4096 : ZMod (p ^ 3)` is a unit whenever $p$ is an odd prime (`Nat.Coprime 4096 (p^3)`).
3. Multiplies `sMod p 3` by `(-4096 : ZMod (p ^ 3)) ^ (p - 1)`, drops the `k = 0` term (`a 0 = 0`),
   and bridges `= 0` in `ZMod (p ^ 3)` to `((p : ℤ) ^ 3) ∣ _` via `ZMod.intCast_zmod_eq_zero_iff_dvd`.
-/

namespace OMA.P_OeisA190969_conjecture_2_R1_H1

open OeisA190969

private lemma isUnit_neg4096 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    IsUnit (-4096 : ZMod (p ^ 3)) := by
  have hcop2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
  have hcop : Nat.Coprime 4096 (p ^ 3) := by
    have h4096 : (4096 : ℕ) = 2 ^ 12 := by norm_num
    rw [h4096]
    exact (hcop2.pow_left 12).pow_right 3
  have hu : IsUnit (4096 : ZMod (p ^ 3)) := (ZMod.isUnit_iff_coprime 4096 (p ^ 3)).mpr hcop
  simpa using hu.neg

private lemma sMod_eq_zero_iff_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    sMod p 3 = 0 ↔
    ((p : ℤ) ^ 3) ∣ ∑ k ∈ Finset.Ico 1 p,
      a (4 * k) * ((2 * k).choose k : ℤ) ^ 3 * (-4096 : ℤ) ^ (p - 1 - k) := by
  have hu := isUnit_neg4096 hp hp2
  have hu_pow : IsUnit ((-4096 : ZMod (p ^ 3)) ^ (p - 1)) := hu.pow (p - 1)
  have hmul : sMod p 3 * (-4096 : ZMod (p ^ 3)) ^ (p - 1) =
      ((∑ k ∈ Finset.Ico 1 p,
        a (4 * k) * ((2 * k).choose k : ℤ) ^ 3 * (-4096 : ℤ) ^ (p - 1 - k) : ℤ) : ZMod (p ^ 3)) := by
    unfold sMod
    rw [Finset.sum_mul, Int.cast_sum]
    have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have := hp.pos
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hzero : (a (4 * 0) : ZMod (p ^ 3)) * ((2 * 0).choose 0 : ZMod (p ^ 3)) ^ 3 *
        ((-4096 : ZMod (p ^ 3)) ^ 0)⁻¹ * (-4096 : ZMod (p ^ 3)) ^ (p - 1) = 0 := by
      simp [a]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < p := (Finset.mem_Ico.mp hk).2
    have hpow_eq : (-4096 : ZMod (p ^ 3)) ^ (p - 1) =
        (-4096 : ZMod (p ^ 3)) ^ k * (-4096 : ZMod (p ^ 3)) ^ (p - 1 - k) := by
      rw [← pow_add, show k + (p - 1 - k) = p - 1 by omega]
    have hinv : ((-4096 : ZMod (p ^ 3)) ^ k)⁻¹ * (-4096 : ZMod (p ^ 3)) ^ k = 1 :=
      ZMod.inv_mul_of_unit _ (hu.pow k)
    rw [hpow_eq]
    calc (a (4 * k) : ZMod (p ^ 3)) * ((2 * k).choose k : ZMod (p ^ 3)) ^ 3 *
          ((-4096 : ZMod (p ^ 3)) ^ k)⁻¹ *
          ((-4096 : ZMod (p ^ 3)) ^ k * (-4096 : ZMod (p ^ 3)) ^ (p - 1 - k))
        = (a (4 * k) : ZMod (p ^ 3)) * ((2 * k).choose k : ZMod (p ^ 3)) ^ 3 *
          (((-4096 : ZMod (p ^ 3)) ^ k)⁻¹ * (-4096 : ZMod (p ^ 3)) ^ k) *
          (-4096 : ZMod (p ^ 3)) ^ (p - 1 - k) := by ring
      _ = (a (4 * k) : ZMod (p ^ 3)) * ((2 * k).choose k : ZMod (p ^ 3)) ^ 3 *
          (-4096 : ZMod (p ^ 3)) ^ (p - 1 - k) := by rw [hinv, mul_one]
      _ = ((a (4 * k) * ((2 * k).choose k : ℤ) ^ 3 * (-4096 : ℤ) ^ (p - 1 - k) : ℤ) :
          ZMod (p ^ 3)) := by push_cast; ring
  constructor
  · intro h0
    have hcast : ((∑ k ∈ Finset.Ico 1 p,
        a (4 * k) * ((2 * k).choose k : ℤ) ^ 3 * (-4096 : ℤ) ^ (p - 1 - k) : ℤ) :
        ZMod (p ^ 3)) = 0 := by
      rw [← hmul, h0, zero_mul]
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 3)).mp hcast
    simpa using hdvd
  · intro hdvd
    have hcast : ((∑ k ∈ Finset.Ico 1 p,
        a (4 * k) * ((2 * k).choose k : ℤ) ^ 3 * (-4096 : ℤ) ^ (p - 1 - k) : ℤ) :
        ZMod (p ^ 3)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 3)).mpr (by simpa using hdvd)
    rw [← hmul] at hcast
    exact hu_pow.mul_left_eq_zero.mp hcast

theorem proof : OMA.R_OeisA190969_conjecture_2_R1.H1 := by
  constructor
  · intro h p hp hp11 h7
    exact (sMod_eq_zero_iff_dvd hp (by omega)).mp (h p hp (by omega) h7)
  · intro h p hp hp2 h7
    have hp11 : 11 ≤ p := by
      by_contra hlt
      push_neg at hlt
      interval_cases p
      all_goals
        first
        | exact absurd hp (by decide)
        | exact absurd h7 (by decide)
        | omega
    exact (sMod_eq_zero_iff_dvd hp hp2).mpr (h p hp hp11 h7)

end OMA.P_OeisA190969_conjecture_2_R1_H1

theorem OMA.solution : OMA.R_OeisA190969_conjecture_2_R1.H1 :=
  OMA.P_OeisA190969_conjecture_2_R1_H1.proof
