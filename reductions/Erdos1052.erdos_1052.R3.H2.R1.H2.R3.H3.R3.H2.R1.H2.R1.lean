import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1

/-! A cover of the odd prime divisors by component neighborhoods. -/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1

/-- Bound sets of odd components with no internal cross-divisibility. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ T ⊆ n.primeFactors.erase 2,
      (∀ p ∈ T, ∀ q ∈ T, p ∣ q ^ n.factorization q + 1 → p = q) → T.card ≤ A

/-- Bound the closed neighborhood of each odd component in the graph
of divisibility between prime bases and successors of prime powers. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2, ((n.primeFactors.erase 2).filter fun q =>
      q = p ∨ q ∣ p ^ n.factorization p + 1 ∨ p ∣ q ^ n.factorization q + 1).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1.H2 := by
  classical
  rintro ⟨A, ha⟩ ⟨D, hd⟩
  refine ⟨A * D + 1, ?_⟩
  intro n hn hk
  let S := n.primeFactors.erase 2
  let F := S.powerset.filter fun T =>
    ∀ p ∈ T, ∀ q ∈ T, p ∣ q ^ n.factorization q + 1 → p = q
  have memF (U : Finset ℕ) : U ∈ F ↔ U ⊆ S ∧
      (∀ p ∈ U, ∀ q ∈ U, p ∣ q ^ n.factorization q + 1 → p = q) := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
  have empty_mem : ∅ ∈ F := by simp [F]
  obtain ⟨T, ht, hmax⟩ := F.exists_max_image Finset.card ⟨∅, empty_mem⟩
  obtain ⟨hsub, hind⟩ := (memF T).mp ht
  have hTS : T ⊆ S := hsub
  let N := fun p : ℕ => S.filter fun q =>
    q = p ∨ q ∣ p ^ n.factorization p + 1 ∨ p ∣ q ^ n.factorization q + 1
  have cover : S ⊆ T.biUnion N := by
    intro x hx
    by_contra hmiss
    have disj (p : ℕ) (hp : p ∈ T) :
        ¬ (x = p ∨ x ∣ p ^ n.factorization p + 1 ∨ p ∣ x ^ n.factorization x + 1) :=
      fun h => hmiss (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hx, h⟩⟩)
    have hxT : x ∉ T := fun h => disj x h (Or.inl rfl)
    have hins : insert x T ∈ F := by
      refine (memF _).mpr ⟨Finset.insert_subset hx hTS, ?_⟩
      intro p hp q hq hdiv
      rcases Finset.mem_insert.mp hp with hpx | hpT
      · rcases Finset.mem_insert.mp hq with hqx | hqT
        · exact hpx.trans hqx.symm
        · exact (disj q hqT (Or.inr (Or.inl (hpx ▸ hdiv)))).elim
      · rcases Finset.mem_insert.mp hq with hqx | hqT
        · exact (disj p hpT (Or.inr (Or.inr (hqx ▸ hdiv)))).elim
        · exact hind p hpT q hqT hdiv
    have hle := hmax _ hins
    rw [Finset.card_insert_of_notMem hxT] at hle
    omega
  have hcard : S.card ≤ A * D := calc
    S.card ≤ (T.biUnion N).card := Finset.card_le_card cover
    _ ≤ ∑ p ∈ T, (N p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ T, D := Finset.sum_le_sum fun p hp => hd n hn hk p (hTS hp)
    _ = T.card * D := by simp
    _ ≤ A * D := Nat.mul_le_mul_right D (ha n hn hk T hTS hind)
  by_cases htwo : 2 ∈ n.primeFactors
  · have he : S.card + 1 = n.primeFactors.card := Finset.card_erase_add_one htwo
    omega
  · simpa [S, Finset.erase_eq_of_notMem htwo] using hcard.trans (Nat.le_succ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1
