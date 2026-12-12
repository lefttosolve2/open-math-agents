import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H1_R2
import Mathlib

/-!
Incidence bound for one odd prime. If `d` is an odd prime and `F` is the set of primes `r ∈ S`
with `d ∣ r + 1`, then `d ^ |F|` divides `∏ r ∈ S, (1 + r)`, hence divides
`2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p`. The power of two is coprime to `d`. A product of distinct
primes is not divisible by `d ^ 2`, so the `d`-adic valuation of the right side is at most
`e + 1` when `d = q` and at most `1` otherwise. Hence `|F| ≤ e + 1`.
-/

open scoped BigOperators

namespace OMA.Erdos1052IncidenceStep

-- not_dvd_prod_primes is the second branch of the merged lemma not_sq_dvd_prod_primes in
-- reductions/Erdos1052.erdos_1052.R2.H2.R2.H2.R1.lean, pulled out.
/-- A prime `d` outside a finite set of primes does not divide their product. -/
lemma not_dvd_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {d : ℕ} (hd : d.Prime)
    (hdS : d ∉ S) : ¬ d ∣ ∏ p ∈ S, p := by
  intro h
  obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finsetProd_iff hd.prime _).mp h
  have hpd := (Nat.prime_dvd_prime_iff_eq hd (hS p hp)).mp hdp
  exact hdS (hpd ▸ hp)

-- not_sq_dvd_prod_primes is adapted from reductions/Erdos1052.erdos_1052.R2.H2.R2.H2.R1.lean (merged).
/-- The square of a prime never divides a product of distinct primes. -/
lemma not_sq_dvd_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {d : ℕ} (hd : d.Prime) :
    ¬ d ^ 2 ∣ ∏ p ∈ S, p := by
  intro h
  by_cases hdS : d ∈ S
  · rw [← Finset.mul_prod_erase S _ hdS, pow_two] at h
    have h' := Nat.dvd_of_mul_dvd_mul_left hd.pos h
    exact not_dvd_prod_primes (fun p hp => hS p (Finset.mem_of_mem_erase hp)) hd
      (Finset.notMem_erase d S) h'
  · exact not_dvd_prod_primes hS hd hdS ((dvd_pow_self d two_ne_zero).trans h)

end OMA.Erdos1052IncidenceStep

open OMA.Erdos1052IncidenceStep in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H1_R2.H2 := by
  intro q e a hq he S hS hdiv d hd hd2
  set F := S.filter (fun r => d ∣ r + 1) with hF
  -- `d ^ |F|` divides the product of the successors over `F`, hence over `S`
  have h1 : d ^ F.card ∣ ∏ r ∈ F, (1 + r) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro r hr
    rw [add_comm]
    exact (Finset.mem_filter.mp hr).2
  have h2 : ∏ r ∈ F, (1 + r) ∣ ∏ r ∈ S, (1 + r) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have h3 : d ^ F.card ∣ (2 * (2 ^ a * q ^ e)) * ∏ p ∈ S, p := (h1.trans h2).trans hdiv
  -- strip the power of two, which is coprime to the odd prime `d`
  have hcop2 : Nat.Coprime (d ^ F.card) (2 * 2 ^ a) := by
    apply Nat.Coprime.pow_left
    have hd2' : Nat.Coprime d 2 := (Nat.coprime_primes hd Nat.prime_two).mpr hd2
    exact Nat.Coprime.mul_right hd2' (Nat.Coprime.pow_right _ hd2')
  have h4 : d ^ F.card ∣ q ^ e * ∏ p ∈ S, p := by
    have hre : (2 * (2 ^ a * q ^ e)) * ∏ p ∈ S, p = (2 * 2 ^ a) * (q ^ e * ∏ p ∈ S, p) := by
      ring
    rw [hre] at h3
    exact hcop2.dvd_of_dvd_mul_left h3
  by_cases hdq : d = q
  · -- `d = q`: the valuation is at most `e + 1`
    subst hdq
    by_contra hlt
    have h5 : d ^ (e + 2) ∣ d ^ e * ∏ p ∈ S, p :=
      (Nat.pow_dvd_pow d (by omega)).trans h4
    rw [pow_add] at h5
    exact not_sq_dvd_prod_primes hS hd (Nat.dvd_of_mul_dvd_mul_left (pow_pos hd.pos e) h5)
  · -- `d ≠ q`: the valuation is at most `1`
    have hcopq : Nat.Coprime (d ^ F.card) (q ^ e) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes hd hq).mpr hdq)
    have h5 : d ^ F.card ∣ ∏ p ∈ S, p := hcopq.dvd_of_dvd_mul_left h4
    by_contra hlt
    exact not_sq_dvd_prod_primes hS hd ((Nat.pow_dvd_pow d (by omega)).trans h5)
