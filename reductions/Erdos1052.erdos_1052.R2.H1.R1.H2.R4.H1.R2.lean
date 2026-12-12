import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R4.H1.R2 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R4.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R2

def H1 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    (S.filter (fun p => q ∣ p + 1)).card ≤ C

def H2 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    ∀ p ∈ S, q ∣ p + 1 → q ^ (p + 1).factorization q ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4.H1 := by
  rintro ⟨M, hM⟩ ⟨C, hC⟩
  refine ⟨(max C 1) ^ M, ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq hodd hk hsq hforced hval
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let T := S.filter (fun p => q ∣ p + 1)
  have hcard : T.card ≤ M := hM n q hn hs hr ha hq hodd hk hsq hforced hval
  have hlocal := hC n q hn hs hr ha hq hodd hk hsq hforced hval
  have hsum : ∑ p ∈ T, (p + 1).factorization q = ∑ p ∈ S, (p + 1).factorization q := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hx
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun hd => hx (Finset.mem_filter.mpr ⟨hp, hd⟩)
  change q ^ (∑ p ∈ S, (p + 1).factorization q) ≤ _
  rw [← hsum, ← Finset.prod_pow_eq_pow_sum]
  calc
    _ ≤ ∏ _p ∈ T, max C 1 := by
      apply Finset.prod_le_prod'
      intro p hp
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hd : q ∣ p + 1 := (Finset.mem_filter.mp hp).2
      exact (hlocal p hpS hd).trans (le_max_left _ _)
    _ = (max C 1) ^ T.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hcard

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R2
