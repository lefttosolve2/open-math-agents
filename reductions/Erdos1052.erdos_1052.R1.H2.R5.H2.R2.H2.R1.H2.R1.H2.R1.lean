import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R1_H2_R1_H2_R1

/-- Reach the repeated prime factors from two in uniformly bounded time. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n p c r s : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ¬ Squarefree (n / 2 ^ a) → p ∈ n.primeFactors → 7 ≤ p →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) →
    n.factorization p = 1 → p + 1 = 2 ^ c → 3 ≤ c → Odd c → c ≤ a →
    4 ∣ a → ¬ 3 ∣ n → ¬ 5 ∣ n →
    (∀ q ∈ n.primeFactors, ¬ 3 ∣ 1 + q ^ n.factorization q ∧ ¬ 5 ∣ 1 + q ^ n.factorization q) →
    r ∈ n.primeFactors → p < r → r % 3 = 2 →
    2 ^ (padicValNat 2 a + 1) ∣ r - 1 →
    Odd ((1 + 2 ^ a).factorization r) → Even (n.factorization r) →
    s ∈ n.primeFactors → p < s → s ≠ r → r ∣ 1 + s ^ n.factorization s →
    let F := fun S : Finset ℕ => S ∪ S.biUnion (fun q => (1 + q ^ n.factorization q).primeFactors)
    ∀ q ∈ n.primeFactors, 1 < n.factorization q → q ∈ F^[D] {2}

/-- Starting at two and the repeated factors, reach all factors of exponent one. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n p c r s : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ¬ Squarefree (n / 2 ^ a) → p ∈ n.primeFactors → 7 ≤ p →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) →
    n.factorization p = 1 → p + 1 = 2 ^ c → 3 ≤ c → Odd c → c ≤ a →
    4 ∣ a → ¬ 3 ∣ n → ¬ 5 ∣ n →
    (∀ q ∈ n.primeFactors, ¬ 3 ∣ 1 + q ^ n.factorization q ∧ ¬ 5 ∣ 1 + q ^ n.factorization q) →
    r ∈ n.primeFactors → p < r → r % 3 = 2 →
    2 ^ (padicValNat 2 a + 1) ∣ r - 1 →
    Odd ((1 + 2 ^ a).factorization r) → Even (n.factorization r) →
    s ∈ n.primeFactors → p < s → s ≠ r → r ∣ 1 + s ^ n.factorization s →
    let F := fun S : Finset ℕ => S ∪ S.biUnion (fun q => (1 + q ^ n.factorization q).primeFactors)
    let S := insert 2 (n.primeFactors.filter fun q => 1 < n.factorization q)
    ∀ q ∈ n.primeFactors, n.factorization q = 1 → q ∈ F^[D] S

/-- Component primes of a unitary perfect number divide twice the number. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ insert 2 n.primeFactors,
    (1 + q ^ n.factorization q).primeFactors ⊆ insert 2 n.primeFactors

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R1_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ hclosed
  refine ⟨B + A, ?_⟩
  intro n p c r s hn a hsq hp hp7 hmin he hc hc3 ho hca h4 h3 h5 hall hr hpr hm hd hor her hs hps hsr hdiv
  specialize hA n p c r s hn hsq hp hp7 hmin he hc hc3 ho hca h4 h3 h5 hall hr hpr hm hd hor her hs hps hsr hdiv
  specialize hB n p c r s hn hsq hp hp7 hmin he hc hc3 ho hca h4 h3 h5 hall hr hpr hm hd hor her hs hps hsr hdiv
  let F := fun S : Finset ℕ => S ∪ S.biUnion (fun q => (1 + q ^ n.factorization q).primeFactors)
  let S := insert 2 (n.primeFactors.filter fun q => 1 < n.factorization q)
  let T := insert 2 n.primeFactors
  have grows (U : Finset ℕ) : U ⊆ F U := Finset.subset_union_left
  have keep (U : Finset ℕ) (k : ℕ) : U ⊆ F^[k] U := by
    induction k with
    | zero => exact Finset.Subset.rfl
    | succ k ih => exact ih.trans (by rw [Function.iterate_succ_apply']; apply grows)
  have monoF : Monotone F := by
    intro U V huv x hx
    rcases Finset.mem_union.mp hx with hu | hu
    · exact Finset.mem_union_left _ (huv hu)
    · obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, huv hq, hxq⟩)
  have seed : S ⊆ F^[A] {2} := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hf
    · exact keep {2} A (by simp)
    · obtain ⟨hq, heq⟩ := Finset.mem_filter.mp hf
      exact hA q hq heq
  have cover : T ⊆ F^[B] S := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hf
    · exact keep S B (Finset.mem_insert_self _ _)
    · have hnz : n.factorization q ≠ 0 := by
        simpa [← Nat.support_factorization, Finsupp.mem_support_iff] using hf
      by_cases heq : n.factorization q = 1
      · exact hB q hf heq
      · exact keep S B (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hf, by omega⟩))
  have closed : F T ⊆ T := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hx
    · obtain ⟨q, hq, hx⟩ := Finset.mem_biUnion.mp hx
      exact hclosed n hn q hq hx
  have upper (k : ℕ) : F^[k] {2} ⊆ T := by
    induction k with
    | zero => simpa [T] using (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self 2 n.primeFactors))
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (monoF ih).trans closed
  change F (F^[B + A] {2}) = F^[B + A] {2}
  apply Finset.Subset.antisymm _ (grows _)
  apply ((monoF (upper _)).trans closed).trans
  rw [Function.iterate_add_apply]
  exact cover.trans ((monoF.iterate B) seed)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R1_H2_R1_H2_R1
