import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R1_H2_R1_H1_R1

-- High shifted valuations force a prime into a single congruence class.
def H1 : Prop :=
  ∀ p e B : ℕ, p.Prime → B + 1 < (1 + p ^ e).factorization 2 →
    2 ^ (B + 2) ∣ p + 1

-- Bound the number of prime divisors in a fixed deep congruence class.
def H2 : Prop :=
  ∃ C B K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors.erase 2,
      2 * padicValNat 2 n < q →
      (1 + q ^ n.factorization q).factorization 2 + C < padicValNat 2 n →
      (1 + q ^ n.factorization q).factorization 2 + ((n.primeFactors.erase 2).erase q).card ≤
        padicValNat 2 n + 1 →
      ((n.factorization q = 1 ∧
        ((1 + q).factorization 2).Prime ∧
        q = 2 ^ (1 + q).factorization 2 - 1 ∧
        q % 4 = 3 ∧
        2 * padicValNat 2 n + 2 ≤ 2 ^ (1 + q).factorization 2) ∨
       (∃ r ∈ (n.primeFactors.erase 2).erase q,
        r ∣ (1 + q ^ n.factorization q) / 2 ^ (1 + q ^ n.factorization q).factorization 2 ∧
        2 ^ (1 + q ^ n.factorization q).factorization 2 * r ≤ 1 + q ^ n.factorization q)) →
      q ^ n.factorization q ∣ (∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p)) →
      (n.primeFactors.filter fun p => 2 ^ (B + 2) ∣ p + 1).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R1_H2_R1.H1 := by
  rintro hl ⟨C, B, K, hc⟩
  refine ⟨C, B + 2 + K, ?_⟩
  intro n hn q hq ha hb hd he hf
  let v (p : ℕ) := (1 + p ^ n.factorization p).factorization 2
  let S := n.primeFactors.filter fun p => 2 ^ (B + 2) ∣ p + 1
  have hs : S.card ≤ K := hc n hn q hq ha hb hd he hf
  have hsub : n.primeFactors.image v ⊆ Finset.range (B + 2) ∪ S.image v := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    by_cases h : v p < B + 2
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
    · have hx := hl p (n.factorization p) B (Nat.prime_of_mem_primeFactors hp)
          (show B + 1 < v p by omega)
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_filter.mpr ⟨hp, hx⟩))
  calc
    (n.primeFactors.image v).card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ B + 2 + K := by
      rw [Finset.card_range]
      exact Nat.add_le_add_left (Finset.card_image_le.trans hs) _

end OMA.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R1_H2_R1_H1_R1
