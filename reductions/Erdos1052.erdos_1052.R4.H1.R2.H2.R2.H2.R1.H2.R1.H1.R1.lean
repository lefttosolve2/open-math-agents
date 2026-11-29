import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1

/-- In the branch with three simple odd primes, one of them is uniformly small. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∃ p ∈ n.primeFactors, p ≤ P ∧ p ≠ 2 ∧ n.factorization p = 1

/-- Fixing a simple odd prime bounds the support in the three-prime branch. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.factorization p = 1 →
    3 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    n.primeFactors.card ≤ k

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R1_H2_R1.H1 := by
  rintro ⟨P, hP⟩ h
  classical
  let S := (Finset.range (P + 1)).filter (fun p => p.Prime ∧ p ≠ 2)
  let k (p : ℕ) := if hp : p.Prime ∧ p ≠ 2 then (h p hp.1 hp.2).choose else 0
  refine ⟨S.sup k, fun n hn ht => ?_⟩
  obtain ⟨p, hp, hb, ho, he⟩ := hP n hn ht
  have ha : p.Prime ∧ p ≠ 2 := ⟨Nat.prime_of_mem_primeFactors hp, ho⟩
  have hm : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha⟩
  have hk : n.primeFactors.card ≤ k p := by
    simpa [k, ha] using (h p ha.1 ha.2).choose_spec n hn he ht
  exact hk.trans (Finset.le_sup hm)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1
