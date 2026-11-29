import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R3
-- Credit: @heftystepon123-bit

open scoped BigOperators in
open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1.H1 := by
  intro n ⟨hs, hpos⟩
  have hn0 : n ≠ 0 := hpos.ne'
  refine ⟨hpos, ?_⟩
  let U := n.divisors.filter fun d => Nat.Coprime d (n / d)
  have hU : ∀ d, d ∈ U ↔ d ∣ n ∧ d.Coprime (n / d) := fun d => by
    simp [U, Nat.mem_divisors, hn0]
  have hnU : n ∈ U := (hU n).mpr ⟨dvd_rfl, by rw [Nat.div_self hpos]; exact Nat.coprime_one_right n⟩
  have hprop : Erdos1052.properUnitaryDivisors n = U.erase n := by
    ext d; simp only [Erdos1052.properUnitaryDivisors, mem_filter, mem_Ico, mem_erase, hU]
    constructor
    · rintro ⟨⟨_, h2⟩, hd, hc⟩; exact ⟨h2.ne, hd, hc⟩
    · rintro ⟨hne, hd, hc⟩
      have hd0 : d ≠ 0 := fun h => hn0 (zero_dvd_iff.mp (h ▸ hd))
      exact ⟨⟨Nat.pos_of_ne_zero hd0, lt_of_le_of_ne (Nat.le_of_dvd hpos hd) hne⟩, hd, hc⟩
  have hsum : ∑ d ∈ U, d = 2 * n := by
    rw [← sum_erase_add _ _ hnU, ← hprop, hs]; ring
  have hpp0 : ∀ S ⊆ n.primeFactors, ∏ p ∈ S, p ^ n.factorization p ≠ 0 := fun S hS =>
    prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero
  have hpf : ∀ S ⊆ n.primeFactors, ∀ q,
      (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
    intro S hS q
    rw [Nat.factorization_prod fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero,
      Finsupp.finsetSum_apply,
      sum_congr rfl fun p hp => by rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply],
      sum_ite_eq']
  have heq : ∀ d ∈ U, d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
    intro d hdU
    obtain ⟨hd, hc⟩ := (hU d).mp hdU
    have hd0 : d ≠ 0 := fun h => hn0 (zero_dvd_iff.mp (h ▸ hd))
    have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hpos hd) (Nat.pos_of_ne_zero hd0)).ne'
    have hsub := Nat.primeFactors_mono hd hn0
    refine Nat.eq_of_factorization_eq hd0 (hpp0 _ hsub) fun q => ?_
    rw [hpf _ hsub]
    split_ifs with hq
    · have hnd : ¬ q ∣ n / d := fun h => (Nat.prime_of_mem_primeFactors hq).not_dvd_one
        (hc.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) h)
      conv_rhs => rw [← Nat.mul_div_cancel' hd]
      rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
    · by_contra h'; exact hq (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')
  rw [← hsum, prod_one_add]
  refine (sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => mem_powerset.mpr (Nat.primeFactors_mono ((hU d).mp hd).1 hn0))
    (fun S hS => ?_) (fun d hd => (heq d hd).symm) (fun S hS => ?_) heq).symm
  · have hS' := mem_powerset.mp hS
    have h0 := hpp0 S hS'
    have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n :=
      (Nat.factorization_le_iff_dvd h0 hn0).mp fun q => by rw [hpf S hS']; split_ifs <;> simp
    refine (hU _).mpr ⟨hdvd, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
    have hq0 : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd hpos hdvd) (Nat.pos_of_ne_zero h0)).ne'
    have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
    have e2 := (hp.dvd_iff_one_le_factorization hq0).mp h2
    rw [hpf S hS'] at e1; rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, hpf S hS'] at e2
    split_ifs at e1 e2 <;> omega
  · have hS' := mem_powerset.mp hS
    ext q; rw [← Nat.support_factorization, Finsupp.mem_support_iff, hpf S hS']
    split_ifs with h
    · simp only [h, iff_true]; exact Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hS' h)
    · simp [h]
