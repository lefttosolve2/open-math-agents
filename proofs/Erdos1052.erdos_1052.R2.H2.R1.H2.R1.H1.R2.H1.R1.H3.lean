import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H1_R1
import Mathlib
open OMA.R_Erdos1052_erdos_1052_R2 (mem_udiv self_mem_udiv factorization_of_mem_udiv ppart_ne_zero factorization_ppart primeFactors_ppart ppart_mem_udiv eq_ppart_of_mem_udiv sum_udiv_eq_prod prod_primeFactors_pow_self)

-- Attribution: the helper lemmas in this file (mem_udiv through prod_eq_two_mul) are taken from
-- reductions/Erdos1052.erdos_1052.R18.lean on upstream main (pull request #99959, by GitHub user Cameron-Lyons),
-- reused under the Apache License 2.0.

namespace OMAH1052U

lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

lemma sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [← Finset.sum_erase_add _ _ (self_mem_udiv hpos.ne'), ← proper_eq_erase, hs]
  ring

lemma prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

end OMAH1052U

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H1_R1.H3 := by
  intro n hn
  exact ⟨hn.2, OMAH1052U.prod_eq_two_mul hn⟩
