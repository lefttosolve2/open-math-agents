import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H1_R1_H1_R1

/-- Uniform bound on the ternary valuation. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 3 ≤ A

/-- Bound doubling sequences in the split residue class modulo three. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p ∈ S, p ∈ n.primeFactors ∧ n.factorization p = 1 ∧ p % 3 = 1) →
    (∀ p ∈ S, ∀ q ∈ S, p < q → 2 * p ≤ q) → S.card ≤ B

lemma ternary_charge {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p ∈ n.primeFactors ∧ n.factorization p = 1 ∧ p % 3 = 2) :
    S.card ≤ n.factorization 3 := by
  have he := congrArg (fun m : ℕ => m.factorization 3)
    (OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 : ℕ) ∣ 2), zero_add] at he
  calc
    S.card = ∑ _p ∈ S, 1 := by simp
    _ ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 3 := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨_, h1, h2⟩ := hs p hp
      rw [h1, pow_one]
      exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp (by omega)
    _ ≤ _ := he ▸ Finset.sum_le_sum_of_subset (fun p hp => (hs p hp).1)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H1_R1.H1 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A + B + 1, ?_⟩
  intro n hn T ht sep
  let S := T.filter (fun p => p % 3 = 1)
  let U := T.filter (fun p => p % 3 = 2)
  have s := hb n hn S (fun p hp => by
    obtain ⟨h, e⟩ := Finset.mem_filter.mp hp
    exact ⟨(ht p h).1, (ht p h).2, e⟩)
    (fun p hp q hq => sep p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1)
  have u := (ternary_charge hn U (fun p hp => by
    obtain ⟨h, e⟩ := Finset.mem_filter.mp hp
    exact ⟨(ht p h).1, (ht p h).2, e⟩)).trans (ha n hn)
  have sub : T ⊆ insert 3 (S ∪ U) := by
    intro p hp
    by_cases h : 3 ∣ p
    · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three
          (Nat.prime_of_mem_primeFactors (ht p hp).1)).mp h
      simp [eq]
    · have hm : p % 3 = 1 ∨ p % 3 = 2 := by omega
      simpa [S, U, hp] using (show p = 3 ∨ p % 3 = 1 ∨ p % 3 = 2 from Or.inr hm)
  have := Finset.card_le_card sub
  have := Finset.card_insert_le 3 (S ∪ U)
  have := Finset.card_union_le S U
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H1_R1_H1_R1
