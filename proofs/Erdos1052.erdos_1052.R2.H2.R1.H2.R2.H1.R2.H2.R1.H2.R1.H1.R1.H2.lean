import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Incidence bound for one odd prime `d`.

Let `F` be the set of `r ∈ S` with `d ∣ r + 1`. Then `d ^ |F|` divides `∏ r ∈ S, (1 + r)`,
which divides `R = 2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p`. Since `R ≠ 0`, `|F|` is at most the
`d`-adic valuation of `R`. That valuation is `0` on the powers of two (as `d ≠ 2`), at most `e`
on `q ^ e` (as `q` is prime), and at most `1` on the product of the distinct primes of `S`.
Hence `|F| ≤ e + 1`.
-/

open scoped BigOperators

namespace OMA.Erdos1052IncidenceR1

/-- The `d`-adic valuation of a product of distinct primes is at most one. -/
theorem factorization_prod_primes_le_one (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (d : ℕ) :
    (∏ p ∈ S, p).factorization d ≤ 1 := by
  classical
  rw [Nat.factorization_prod (fun p hp => (hS p hp).ne_zero), Finset.sum_apply']
  have h : ∀ p ∈ S, p.factorization d = if p = d then 1 else 0 := by
    intro p hp
    rw [(hS p hp).factorization, Finsupp.single_apply]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  split_ifs <;> omega

end OMA.Erdos1052IncidenceR1

open OMA.Erdos1052IncidenceR1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro q e a hq he S hS hdiv d hd hd2
  set F := S.filter (fun r => d ∣ r + 1) with hF
  -- `d ^ |F|` divides the product of the successors over `F`, hence over `S`
  have h1 : d ^ F.card ∣ ∏ r ∈ S, (1 + r) := by
    have hF1 : d ^ F.card ∣ ∏ r ∈ F, (1 + r) := by
      rw [← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro r hr
      rw [add_comm]
      exact (Finset.mem_filter.mp hr).2
    exact hF1.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have hP : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).ne_zero)
  have h2a : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
  have hqe : q ^ e ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hR : (2 * (2 ^ a * q ^ e)) * ∏ p ∈ S, p ≠ 0 := by positivity
  -- compare with the `d`-adic valuation of the right-hand side
  have h3 := (hd.pow_dvd_iff_le_factorization hR).mp (h1.trans hdiv)
  rw [Nat.factorization_mul (by positivity) hP, Nat.factorization_mul two_ne_zero (by positivity),
    Nat.factorization_mul h2a hqe] at h3
  simp only [Finsupp.add_apply] at h3
  have hd2' : (2 : ℕ).factorization d = 0 := by
    rw [Nat.prime_two.factorization, Finsupp.single_apply]
    simp [Ne.symm hd2]
  have hda : ((2 : ℕ) ^ a).factorization d = 0 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, hd2', smul_zero]
  have hdq : (q ^ e).factorization d ≤ e := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, hq.factorization, Finsupp.single_apply]
    split_ifs <;> simp
  have hdp := factorization_prod_primes_le_one S hS d
  omega
