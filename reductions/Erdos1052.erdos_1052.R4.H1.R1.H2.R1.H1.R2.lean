import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H1_R2

/-- Count shifted primes that share a factor with the product of the simple odd primes. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    (S.filter (fun q => ¬ Nat.Coprime (1 + q) (∏ p ∈ S, p))).card ≤ B

/-- A finite transversal bounds the size of a disjoint family. -/
def H2 : Prop :=
  ∀ (F : Finset (Finset ℕ)) (T : Finset ℕ), (F : Set (Finset ℕ)).Pairwise Disjoint →
    (∀ e ∈ F, ∃ x ∈ e, x ∈ T) → F.card ≤ T.card

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1.H1 := by
  classical
  rintro ⟨B, hB⟩ hT
  refine ⟨B, ?_⟩
  intro n hn S F hdis hedges
  apply le_trans (hT F _ hdis ?_) (hB n hn)
  intro e he
  obtain ⟨p, hp, q, hq, hd, rfl⟩ := hedges e he
  refine ⟨q, by simp, Finset.mem_filter.mpr ⟨hq, ?_⟩⟩
  intro hc
  have hprod := Finset.dvd_prod_of_mem (fun x : ℕ => x) hp
  have hone := Nat.dvd_gcd hd hprod
  rw [hc.gcd_eq_one] at hone
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).not_dvd_one hone

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H1_R2
