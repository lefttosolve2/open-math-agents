import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-! An odd prime is split when it appears in at least two numerators y+1
of the unitary Euler product. Their reciprocal sum has a uniform positive
lower bound outside three small exceptions. Apply this on the residual
branch requiring at least four paths. -/
namespace OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ (n=6 ∨ n=60 ∨ n=87360) →
    1/(10^12 : ℚ) ≤ ∑ p ∈ n.primeFactors.filter (fun p => p≠2 ∧
      2 ≤ (((n.primeFactors.image (fun q => q^n.factorization q)).sort).toFinset.filter
        (fun y => p∣y+1)).card), 1/(p:ℚ)

def H2 : Prop :=
  {n : ℕ | ((Erdos1052.IsUnitaryPerfect n ∧ 5 ≤ n.primeFactors.card ∧ 3 ∣ n ∧
    6 ≤ padicValNat 2 n ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1 ∧
    ¬ (∃ u v : List ℕ, ((n.primeFactors.image (fun p => p^n.factorization p)).sort).Perm (u++v) ∧
      u.IsChain (fun x y : ℕ => x ∣ y+1) ∧ v.IsChain (fun x y : ℕ => x ∣ y+1))) ∧
    ¬ (∃ ps : List (List ℕ), ps.length=3 ∧ ((n.primeFactors.image (fun p => p ^ n.factorization p)).sort).Perm ps.flatten ∧ (∀ p∈ps, p.IsChain (fun x y : ℕ => x ∣ y+1)))) ∧
    1/(10^12 : ℚ) ≤ ∑ p ∈ n.primeFactors.filter (fun p => p≠2 ∧
      2 ≤ (((n.primeFactors.image (fun q => q^n.factorization q)).sort).toFinset.filter
        (fun y => p∣y+1)).card), 1/(p:ℚ)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro bound residual
  have small : ({6,60,87360} : Set ℕ).Finite := by
    exact ((Set.finite_singleton 87360).insert 60).insert 6
  apply (small.union residual).subset
  intro n hn
  by_cases known : n=6 ∨ n=60 ∨ n=87360
  · exact Or.inl (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using known)
  · exact Or.inr ⟨hn,bound n hn.1.1 known⟩

end OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
