import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H2_R1

/-! A decomposition by the first exponent attaining minus one. -/

open scoped Classical

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H2_R1_H3_R2

/-- The first exponent reaching minus one modulo the prime square divides
the source exponent and is half the multiplicative order. -/
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ≠ 2 → q^(p-1) % (p^2) = 1 →
    p ∣ 1 + q^e → ∃ d : ℕ, 0 < d ∧ d ∣ e ∧ 2*d ∣ p-1 ∧
      p^2 ∣ 1 + q^d ∧ ∀ j : ℕ, 0 < j → j < d → ¬ p ∣ 1 + q^j

/-- Order two gives a square divisor of the shifted source prime. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors.filter (fun p => ∃ q ∈ n.primeFactors,
      p^2 ∣ 1 + q)).image Nat.log2).card ≤ A

/-- Higher orders give primitive minus-one divisors at proper orders
greater than two, indexed by divisors of the source exponent. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors.filter (fun p => ∃ q ∈ n.primeFactors,
      ∃ d ∈ (n.factorization q).divisors, 1 < d ∧ 2*d ∣ p-1 ∧
        p^2 ∣ 1 + q^d ∧ ∀ j : ℕ, 0 < j → j < d → ¬ p ∣ 1 + q^j)).image Nat.log2).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H2_R1.H3 := by
  rintro extract ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A+B, fun n hn => ?_⟩
  specialize ha n hn
  specialize hb n hn
  apply le_trans _ (Nat.add_le_add ha hb)
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro b h
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨pm, oddp, q, qm, fermat, edge⟩ := Finset.mem_filter.mp hp
  obtain ⟨d, pos, div, order, square, firstHit⟩ :=
    extract p q _ (Nat.mem_primeFactors.mp pm).1 oddp fermat edge
  by_cases one : d = 1
  · apply Finset.mem_union_left
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨pm, q, qm, by simpa [one] using square⟩)
  · apply Finset.mem_union_right
    have ne : n.factorization q ≠ 0 := by
      simpa only [← Nat.support_factorization, Finsupp.mem_support_iff] using qm
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨pm, q, qm, d, Nat.mem_divisors.mpr ⟨div, ne⟩, by omega, order, square, firstHit⟩)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H2_R1_H3_R2
