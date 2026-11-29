import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1

-- Each odd prime occurring to exponent one contributes its shifted factor
-- to the unitary divisor sum, in addition to the factor from the power of two.
def H1 : Prop :=
  ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    (1 + 2 ^ (n.factorization 2)).factorization q +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
        q ∣ 1 + p)).card ≤ n.factorization q

-- A large surplus at q forces the q-free part of the exponent of two
-- into a bounded range in the square-size regime.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    let a := n.factorization 2
    let b := ordCompl[q] a
    (2 * q - 1) ^ 2 ≤ 1 + 2 ^ b →
    (1 + 2 ^ a).factorization q + B + 2 ≤ n.factorization q → b ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1.H2 := by
  classical
  intro hcount
  rintro ⟨B, hB⟩
  refine ⟨max (B + 1) (1 + 2 ^ B), ?_⟩
  intro n q hn ha hq hne
  dsimp only
  intro hv hs d hd
  by_cases hz : d = 0
  · subst d
    apply le_trans (Finset.card_filter_le _ _)
    change (2 : ℕ).primeFactors.card ≤ _
    rw [Nat.prime_two.primeFactors]
    simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
  by_cases h : (1 + 2 ^ (n.factorization 2)).factorization q + B + 2 ≤ n.factorization q
  · have hdB := hd.trans (hB n q hn ha hq hne hs h)
    apply le_trans (Finset.card_filter_le _ _)
    apply le_trans _ (le_max_right _ _)
    calc
      _ ≤ 1 + 2 ^ (k+1) := by
        apply le_trans (Finset.card_le_card (show (1 + 2 ^ (k+1) : ℕ).primeFactors ⊆
          Finset.Icc 1 (1 + 2 ^ (k+1)) from ?_))
        · simp
        · intro p hp
          exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
            Nat.le_of_dvd (by positivity) (Nat.dvd_of_mem_primeFactors hp)⟩
      _ ≤ _ := by gcongr <;> omega
  · have hc := hcount n q hn ha hq hne
    apply le_trans _ (le_max_left _ _)
    apply le_trans (Finset.card_le_card ?_) (show
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
        q ∣ 1 + p)).card ≤ B + 1 by omega)
    intro p hp
    obtain ⟨hp, _, _, he, hshift, _⟩ := Finset.mem_filter.mp hp
    have hmem : p ∈ n.primeFactors := by
      by_contra hnot
      apply hnot
      change p ∈ n.factorization.support
      exact Finsupp.mem_support_iff.mpr (by omega)
    have hpne : p ≠ 2 := by
      rintro rfl
      have hm := Nat.dvd_of_mem_primeFactors hp
      rw [pow_succ] at hm
      omega
    exact Finset.mem_filter.mpr ⟨hmem, hpne, he, hshift⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1
