import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R1.H1.R1.H1.R1.H2.R1
-- Credit: @muhuuh
-- Each counted p has an odd prime r of d·c dividing 1 + p. For a fixed r, r^k divides ∏ (1 + p) over the k such
-- p, hence divides 2^(a+1) · c · ∏ p by the balance, hence c · ∏ p; so k ≤ v_r(c) + [r ∈ S]. If r ∈ S then r ∤ c,
-- so r | d. Summing over the primes of d·c gives at most Ω(c) + ω(d).

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro a c u d S hc hd hu hS hbal
  have hdc0 : d * c ≠ 0 := Nat.mul_ne_zero hd.pos.ne' hc.pos.ne'
  have hdcodd : Odd (d * c) := hd.mul hc
  have hRodd : ∀ r ∈ (d * c).primeFactors, r.Prime ∧ Odd r := fun r hr =>
    ⟨Nat.prime_of_mem_primeFactors hr, Odd.of_dvd_nat hdcodd (Nat.dvd_of_mem_primeFactors hr)⟩
  have hsub : S.filter (fun p => ¬ Nat.Coprime (1 + p) (d * c)) ⊆
      (d * c).primeFactors.biUnion (fun r => S.filter (fun p => r ∣ 1 + p)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨r, hr, hr1, hr2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hp.2
    exact Finset.mem_biUnion.mpr
      ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hr2, hdc0⟩, Finset.mem_filter.mpr ⟨hp.1, hr1⟩⟩
  have hX : ∏ p ∈ S, (1 + p) ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have h := dvd_mul_left (∏ p ∈ S, (1 + p)) u
    rw [hbal] at h
    have e : 2 * (2 ^ a * c) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by ring
    rwa [e] at h
  have hY0 : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have hYf : ∀ r, (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
    intro r
    rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finset.sum_apply']
    rw [Finset.sum_congr rfl (g := fun p => if p = r then 1 else 0)
      (fun p hp => by rw [(hS p hp).1.factorization, Finsupp.single_apply])]
    exact Finset.sum_ite_eq' S r (fun _ => 1)
  have hcount : ∀ r ∈ (d * c).primeFactors,
      (S.filter (fun p => r ∣ 1 + p)).card ≤ c.factorization r + (if r ∈ S then 1 else 0) := by
    intro r hr
    obtain ⟨hrp, hro⟩ := hRodd r hr
    have h1 : r ^ (S.filter (fun p => r ∣ 1 + p)).card ∣ ∏ p ∈ S, (1 + p) := by
      rw [← Finset.prod_const]
      refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => (Finset.mem_filter.mp hp).2)) ?_
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    have hcop : Nat.Coprime (r ^ (S.filter (fun p => r ∣ 1 + p)).card) (2 ^ (a + 1)) :=
      Nat.Coprime.pow _ _ (Nat.coprime_two_right.mpr hro)
    have h2 := hcop.dvd_of_dvd_mul_left (h1.trans hX)
    have h3 := (hrp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hc.pos.ne' hY0)).mp h2
    rw [Nat.factorization_mul hc.pos.ne' hY0, Finsupp.add_apply, hYf r] at h3
    exact h3
  calc (S.filter (fun p => ¬ Nat.Coprime (1 + p) (d * c))).card
      ≤ ((d * c).primeFactors.biUnion (fun r => S.filter (fun p => r ∣ 1 + p))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ r ∈ (d * c).primeFactors, (S.filter (fun p => r ∣ 1 + p)).card := Finset.card_biUnion_le
    _ ≤ ∑ r ∈ (d * c).primeFactors, (c.factorization r + (if r ∈ S then 1 else 0)) :=
        Finset.sum_le_sum hcount
    _ = ∑ r ∈ (d * c).primeFactors, c.factorization r +
          ∑ r ∈ (d * c).primeFactors, (if r ∈ S then 1 else 0) := Finset.sum_add_distrib
    _ ≤ (∑ q ∈ c.primeFactors, c.factorization q) + d.primeFactors.card := by
      apply Nat.add_le_add
      · apply le_of_eq
        symm
        apply Finset.sum_subset (Nat.primeFactors_mono (dvd_mul_left c d) hdc0)
        intro r hrR hr
        exact Nat.factorization_eq_zero_of_not_dvd (fun h => hr
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hrR, h, hc.pos.ne'⟩))
      · rw [← Finset.card_filter]
        apply Finset.card_le_card
        intro r hr
        rw [Finset.mem_filter] at hr
        have hrc : ¬ r ∣ c := (hS r hr.2).2
        have hrdc := Nat.dvd_of_mem_primeFactors hr.1
        have hrp := Nat.prime_of_mem_primeFactors hr.1
        exact Nat.mem_primeFactors.mpr ⟨hrp, (hrp.dvd_mul.mp hrdc).resolve_right hrc, hd.pos.ne'⟩
