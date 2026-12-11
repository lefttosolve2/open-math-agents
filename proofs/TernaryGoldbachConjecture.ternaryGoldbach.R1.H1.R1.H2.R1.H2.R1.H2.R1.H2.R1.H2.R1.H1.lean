import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `TernaryGoldbachConjecture...H2.R1.H2.R1.H2.R1.H2.R1.H1` (`0 sorryAx`)

Proves that any sequence `w` supported on primes `> Q` vanishes identically on all non-coprime
residue classes `¬ Nat.Coprime res q` for `1 ≤ q ≤ Q`.
-/

namespace AuxMajorArcCoprimeFilter

open Finset
open scoped BigOperators

lemma coprime_mod_of_prime_gt {q a : ℕ} (hq : 1 ≤ q) (hqa : q < a) (hp : a.Prime) :
    Nat.Coprime (a % q) q := by
  have hndvd : ¬ a ∣ q := Nat.not_dvd_of_pos_of_lt (by omega : 0 < q) hqa
  have hcop : Nat.Coprime a q := hp.coprime_iff_not_dvd.mpr hndvd
  rw [Nat.Coprime, ← Nat.gcd_rec q a, Nat.gcd_comm]
  exact hcop

end AuxMajorArcCoprimeFilter

open Finset AuxMajorArcCoprimeFilter in
open scoped BigOperators in
theorem OMA.solution : OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro Q q r0 n w β hq hqQ hw
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun res _ => ?_
  split_ifs with hcop
  · rfl
  · suffices hzero : (∑ a ∈ (Finset.Ioc 0 n).filter (fun a => a % q = res),
        w a * fourier (T := (1 : ℝ)) (a : ℤ) (β : AddCircle (1 : ℝ))) = 0 by
      rw [hzero, mul_zero]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.mem_filter] at ha
    by_cases hcond : a ≤ Q ∨ ¬ a.Prime
    · rw [hw a hcond, zero_mul]
    · push_neg at hcond
      have hcop_a : Nat.Coprime (a % q) q := coprime_mod_of_prime_gt hq (by omega) hcond.2
      rw [ha.2] at hcop_a
      exact absurd hcop_a hcop
