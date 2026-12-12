import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2

/-! Count qualifying primes by covering witness pairs and bounding each covered source. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R3

open Finset
open OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2

/-- A bounded set meets every pair where the shift valuation exceeds the
contribution from the exponent by at least two. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∃ S : Finset ℕ, S.card ≤ K ∧
      ∀ q ∈ n.primeFactors, ∀ p ∈ n.primeFactors, p ≠ 2 →
        (n.factorization q).factorization p + 2 ≤
          (q ^ n.factorization q + 1).factorization p → q ∈ S ∨ p ∈ S

/-- Bound the number of excess valuations in any single component shift. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    (n.primeFactors.filter (fun p => p ≠ 2 ∧
      (n.factorization q).factorization p + 2 ≤
        (q ^ n.factorization q + 1).factorization p)).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2.H3 := by
  rintro ⟨K, hK⟩ ⟨D, hD⟩
  refine ⟨K + K * D, fun n hn => ?_⟩
  obtain ⟨S, hS, hcover⟩ := hK n hn
  let T := S ∩ n.primeFactors
  let F := fun q : ℕ => n.primeFactors.filter (fun p => p ≠ 2 ∧
    (n.factorization q).factorization p + 2 ≤ (q ^ n.factorization q + 1).factorization p)
  apply le_trans (card_le_card (t := S ∪ T.biUnion F) ?_)
  · apply (card_union_le _ _).trans
    apply Nat.add_le_add hS
    calc
      _ ≤ ∑ q ∈ T, (F q).card := card_biUnion_le
      _ ≤ ∑ _q ∈ T, D := sum_le_sum fun q hq => hD n hn q (mem_inter.mp hq).2
      _ ≤ K * D := by
        simp only [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right D ((card_le_card inter_subset_left).trans hS)
  · intro p h
    obtain ⟨hp, hp2, q, hq, hd, hw⟩ := mem_filter.mp h
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqp := Nat.prime_of_mem_primeFactors hq
    have he := (hqp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)).ne'
    have hlt := one_lt_pow₀ hqp.one_lt (Nat.sub_pos_of_lt hpp.one_lt).ne'
    have hval := (hpp.pow_dvd_iff_le_factorization
      (by omega : q ^ (p - 1) - 1 ≠ 0)).mp hw
    have hx := valuation_of_shift hpp hp2 hqp.one_lt he hd
    have hex : (n.factorization q).factorization p + 2 ≤
        (q ^ n.factorization q + 1).factorization p := by omega
    rcases hcover q hq p hp hp2 hex with hqs | hps
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨q, mem_inter.mpr ⟨hqs, hq⟩, mem_filter.mpr ⟨hp, hp2, hex⟩⟩)
    · exact mem_union_left _ hps

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R3
