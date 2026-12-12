import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H2_R1
import Mathlib
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (mem_udiv self_mem_udiv proper_eq_erase sum_udiv_eq_sum_proper_add factorization_of_mem_udiv ppart_ne_zero factorization_ppart primeFactors_ppart ppart_mem_udiv eq_ppart_of_mem_udiv)


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8de755eb6a3441c60f16627980ba1cc2c7cd5ca9/proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.lean#L7-L124 (via LTS Wiki)
namespace HarvestUnitaryProduct

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

end HarvestUnitaryProduct

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H2_R1.H2 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := HarvestUnitaryProduct.sum_udiv_of_isUnitaryPerfect hn
  rw [HarvestUnitaryProduct.sum_udiv_eq_prod hpos.ne'] at hsum
  constructor
  · by_contra h2
    have hall : ∀ p ∈ n.primeFactors, p ≠ 2 := by
      intro p hp h
      exact h2 (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have h1 : (2 : ℕ) ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      rw [← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two (hall p hp)).pow
      exact even_iff_two_dvd.mp (by simpa [add_comm] using hodd.add_one)
    rw [hsum] at h1
    have h3 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp h1
    rw [Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd h2] at h3
    obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp h3
    rcases Finset.subset_singleton_iff.mp hx with he | he
    · rw [he] at hsum
      simp at hsum
      omega
    · rw [he] at hsum
      simp only [Finset.prod_singleton] at hsum
      have hd : x ^ n.factorization x ∣ n := Nat.ordProj_dvd n x
      have hd2 : x ^ n.factorization x ∣ 1 + x ^ n.factorization x := by
        rw [hsum]
        exact Dvd.dvd.mul_left hd 2
      have hd1 : x ^ n.factorization x ∣ 1 := (Nat.dvd_add_left (dvd_refl _)).mp hd2
      have h1' : x ^ n.factorization x = 1 := Nat.dvd_one.mp hd1
      rw [h1'] at hsum
      have hn1 : n = 1 := by omega
      have hxm : x ∈ n.primeFactors := by rw [he]; exact Finset.mem_singleton_self x
      rw [hn1] at hxm
      simp at hxm
  · by_contra hno
    push Not at hno
    have hsub : n.primeFactors ⊆ {2} := fun p hp => Finset.mem_singleton.mpr (hno p hp)
    rcases Finset.subset_singleton_iff.mp hsub with he | he
    · rw [he] at hsum
      simp at hsum
      omega
    · rw [he] at hsum
      simp only [Finset.prod_singleton] at hsum
      have h2m : 2 ∈ n.primeFactors := by rw [he]; exact Finset.mem_singleton_self 2
      have hfac : 1 ≤ n.factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors h2m)
      obtain ⟨k, hk⟩ : (2 : ℕ) ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      omega
