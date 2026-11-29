import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H2_R1_H2_R1

/-! Cover the represented orders by divisor sets of selected source periods. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H2_R1_H2_R1_H1_R1

/- A bounded selection of source half-exponents covers the class by divisibility. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ r ∈ n.primeFactors.erase 2, 2 ≤ n.factorization r → r % 4 = 1 →
      ∀ (t : ℕ) (x : ZMod r), x ^ 2 = -1 →
        let S := ((n.primeFactors.filter
          (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))).filter
          (fun q => (n.factorization q).factorization 2 = t ∧
            (q : ZMod r) ^ (n.factorization q / 2) = x))
        ∃ T ⊆ S, T.card ≤ D ∧ ∀ q ∈ S, ∃ p ∈ T,
          n.factorization q / 2 ∣ n.factorization p / 2

/- Bound the divisor count of the period supplied by each source. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ r ∈ n.primeFactors.erase 2, 2 ≤ n.factorization r → r % 4 = 1 →
      ∀ (t : ℕ) (x : ZMod r), x ^ 2 = -1 →
        let S := ((n.primeFactors.filter
          (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))).filter
          (fun q => (n.factorization q).factorization 2 = t ∧
            (q : ZMod r) ^ (n.factorization q / 2) = x))
        ∀ p ∈ S, ((n.factorization p / 2 * 4).divisors).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  rintro ⟨K, hK⟩ ⟨M, hM⟩
  refine ⟨K * M, fun n hn hs r hr he hm t x hx => ?_⟩
  dsimp only
  obtain ⟨T, hTS, hsize, hcover⟩ := hK n hn hs r hr he hm t x hx
  let F := fun p : ℕ => (n.factorization p / 2 * 4).divisors
  calc
    _ ≤ (T.biUnion F).card := by
      apply Finset.card_le_card
      intro d hd
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨p, hp, hdiv⟩ := hcover q hq
      apply Finset.mem_biUnion.mpr
      refine ⟨p, hp, Nat.mem_divisors.mpr ⟨?_, ?_⟩⟩
      · apply dvd_trans _ (mul_dvd_mul hdiv (dvd_refl 4))
        apply orderOf_dvd_of_pow_eq_one
        rw [pow_mul, (Finset.mem_filter.mp hq).2.2]
        calc
          x ^ 4 = (x ^ 2) ^ 2 := by ring
          _ = 1 := by rw [hx]; simp
      · have hpos := (Finset.mem_filter.mp (Finset.mem_filter.mp (hTS hp)).1).2.2.1
        omega
    _ ≤ ∑ p ∈ T, (F p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ T, M := Finset.sum_le_sum fun p hp => hM n hn hs r hr he hm t x hx p (hTS hp)
    _ = T.card * M := by simp
    _ ≤ K * M := Nat.mul_le_mul_right M hsize

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H2_R1_H2_R1_H1_R1
