import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ p e q : ℕ, p.Prime → 0 < e → q.Prime → q ≠ 2 → q ∣ p ^ e + 1 →
    ∃ t ∈ e.divisors, Odd t ∧ orderOf (p : ZMod q) = 2 * e / t

def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2,
      ((n.factorization p).divisors.filter fun t => Odd t).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro h₁ h₂
  obtain ⟨D, hD⟩ := h₂
  refine ⟨D, ?_⟩
  intro n hn hk p hp
  let e := n.factorization p
  have hmem := Finset.mem_of_mem_erase hp
  have he : 0 < e := by
    change 0 < n.factorization p
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
  let T := e.divisors.filter fun t => Odd t
  apply le_trans (Finset.card_le_card (t := T.image fun t => 2 * e / t) ?_)
  · exact le_trans Finset.card_image_le (hD n hn hk p hp)
  · intro d hd
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hq₂, hqmem⟩ := Finset.mem_erase.mp hq
    obtain ⟨t, ht, hodd, hord⟩ := h₁ p e q (Nat.prime_of_mem_primeFactors hmem) he
      (Nat.prime_of_mem_primeFactors hqmem) hq₂ (Nat.dvd_of_mem_primeFactors hqmem)
    exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hodd⟩, hord.symm⟩

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
