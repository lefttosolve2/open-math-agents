import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2

/-! Cover the common prime divisors by intervals centered at a maximal separated subset. -/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1

-- Bound the length of a sequence of common prime factors that doubles at each step.
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2, ∀ d : ℕ,
      d ∣ 2 * n.factorization p → ¬ d ∣ n.factorization p →
      ∀ T ⊆ (n.gcd ((Polynomial.cyclotomic d ℤ).eval (p : ℤ)).natAbs).primeFactors,
        (∀ a ∈ T, ∀ b ∈ T, a < b → 2 * a ≤ b) → T.card ≤ C

-- Bound the concentration of common prime factors around one scale.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2, ∀ d : ℕ,
      d ∣ 2 * n.factorization p → ¬ d ∣ n.factorization p →
      ∀ r : ℕ, ((n.gcd ((Polynomial.cyclotomic d ℤ).eval (p : ℤ)).natAbs).primeFactors.filter
        (fun q => q < 2 * r ∧ r < 2 * q)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, ?_⟩
  intro n hn hk p hp d hd he
  specialize hA n hn hk p hp d hd he
  specialize hB n hn hk p hp d hd he
  let S := (n.gcd ((Polynomial.cyclotomic d ℤ).eval (p : ℤ)).natAbs).primeFactors
  let sep (T : Finset ℕ) := ∀ a ∈ T, ∀ b ∈ T, a < b → 2 * a ≤ b
  let V := S.powerset.filter sep
  have emptyMem : ∅ ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.empty_subset _), by simp [sep]⟩
  obtain ⟨T, ht, hmax⟩ := Finset.exists_max_image V Finset.card ⟨_, emptyMem⟩
  obtain ⟨hts, hsep⟩ := Finset.mem_filter.mp ht
  have sub := Finset.mem_powerset.mp hts
  let near (r : ℕ) := S.filter (fun q => q < 2 * r ∧ r < 2 * q)
  have cover : S ⊆ T.biUnion near := by
    intro q hq
    by_contra h
    have far (r : ℕ) (hr : r ∈ T) : ¬ (q < 2 * r ∧ r < 2 * q) := fun close =>
      h (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨hq, close⟩⟩)
    have pos := (Nat.prime_of_mem_primeFactors hq).pos
    have fresh : q ∉ T := fun hqt => far q hqt (by omega)
    have enlarged : insert q T ∈ V := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hq sub), ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haT
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · omega
        · have := far b hb
          omega
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · have := far a haT
          omega
        · exact hsep a haT b hb hab
    have bad := hmax _ enlarged
    simp [Finset.card_insert_of_notMem fresh] at bad
  calc
    S.card ≤ (T.biUnion near).card := Finset.card_le_card cover
    _ ≤ ∑ r ∈ T, (near r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ T, B := Finset.sum_le_sum fun r _ => hB r
    _ = T.card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right B (hA T sub hsep)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1
