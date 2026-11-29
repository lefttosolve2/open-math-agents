import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => q % 3 = 1 ∧ n.factorization (2 * q - 1) = 1 ∧
      ∃ r ∈ n.primeFactors, 2 ≤ n.factorization r ∧ Odd (n.factorization r) ∧ q ∣ r + 1)).card ≤ C

def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => q % 3 = 1 ∧ n.factorization (2 * q - 1) = 1 ∧
      ∃ r ∈ n.primeFactors, 2 ≤ n.factorization r ∧ Odd (n.factorization r) ∧
        q ∣ (r ^ n.factorization r + 1) / (r + 1))).card ≤ C

def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => q % 3 = 1 ∧ n.factorization (2 * q - 1) = 1 ∧
      ∃ r ∈ n.primeFactors, 2 ≤ n.factorization r ∧ Even (n.factorization r) ∧
        q ∣ (r ^ (n.factorization r / 2)) ^ 2 + 1)).card ≤ C

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R1_H3_R1.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨A + B + C, fun n hn => ?_⟩
  have hAB := (Finset.card_union_le _ _).trans (Nat.add_le_add (hA n hn) (hB n hn))
  refine le_trans (Finset.card_le_card ?_)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hAB (hC n hn)))
  intro q hq
  obtain ⟨hq, hm, hp, r, hr, he, hd⟩ := Finset.mem_filter.mp hq
  rcases Nat.even_or_odd (n.factorization r) with ⟨k, hk⟩ | ho
  · apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨hq, hm, hp, r, hr, he, ⟨k, hk⟩, ?_⟩
    have hh : n.factorization r / 2 = k := by omega
    rw [hh]
    simpa [hk, pow_add, pow_two] using hd
  · apply Finset.mem_union_left
    have hf : r + 1 ∣ r ^ n.factorization r + 1 := by
      simpa using (Odd.nat_add_dvd_pow_add_pow (x := r) (y := 1) ho)
    rw [← Nat.div_mul_cancel hf] at hd
    rcases (Nat.prime_of_mem_primeFactors hq).dvd_mul.mp hd with hd | hd
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hm, hp, r, hr, he, ho, hd⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hm, hp, r, hr, he, ho, hd⟩)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R1_H3_R1_H3_R1
