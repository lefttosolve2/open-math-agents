import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1_H2_R1

/-! In every three-path cover of a unitary perfect integer outside the four
small examples, the exact power of three is 3, it has a successor, and the exponent of two is even.
This treats every terminal set simultaneously, with arbitrary path lengths. -/
namespace OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ ((n=6 ∨ n=60 ∨ n=90) ∨ n=87360) → (∀ ps : List (List ℕ), ps.length=3 →
    ((n.primeFactors.image (fun p => p ^ n.factorization p)).sort).Perm ps.flatten →
    (∀ p ∈ ps, p.IsChain (fun x y : ℕ => x ∣ y+1)) →
    n.factorization 3=1 ∧ Even (n.factorization 2) ∧
    ¬3∣(ps.map (fun xs : List ℕ => xs.foldl (fun _ x => x) 1)).prod ∧
    ∃ y∈(n.primeFactors.image (fun p => p ^ n.factorization p)).sort, 3^n.factorization 3 ∣ y+1)

def H2 : Prop :=
  {n : ℕ | (((Erdos1052.IsUnitaryPerfect n ∧ 5 ≤ n.primeFactors.card ∧ 3 ∣ n ∧
    6 ≤ padicValNat 2 n ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1 ∧
    ¬ (∃ u v : List ℕ, ((n.primeFactors.image (fun p => p^n.factorization p)).sort).Perm (u++v) ∧
      u.IsChain (fun x y : ℕ => x ∣ y+1) ∧ v.IsChain (fun x y : ℕ => x ∣ y+1))) ∧
    ¬ ((∃ ps : List (List ℕ), ps.length = 3 ∧
      ((n.primeFactors.image (fun p => p ^ n.factorization p)).sort).Perm ps.flatten ∧
      (∀ q ∈ ps, q.IsChain (fun x y : ℕ => x ∣ y+1)) ∧
      (ps.map (fun q : List ℕ => q.foldl (fun _ x => x) 1)).prod.primeFactors = ({2,3,5} : Finset ℕ)) ∨ (∃ ps : List (List ℕ), ps.length = 3 ∧
      ((n.primeFactors.image (fun p => p ^ n.factorization p)).sort).Perm ps.flatten ∧
      (∀ q ∈ ps, q.IsChain (fun x y : ℕ => x ∣ y+1)) ∧
      (ps.map (fun q : List ℕ => q.foldl (fun _ x => x) 1)).prod.primeFactors = ({2,11,13} : Finset ℕ)))) ∧ ¬ (∃ ps : List (List ℕ), ps.length = 3 ∧
    ((n.primeFactors.image (fun p => p ^ n.factorization p)).sort).Perm ps.flatten ∧
    (∀ q ∈ ps, q.IsChain (fun x y : ℕ => x ∣ y+1)) ∧
    (ps.map (fun q : List ℕ => q.foldl (fun _ x => x) 1)).prod.primeFactors = ({2,5,17} : Finset ℕ))) ∧ (∀ ps : List (List ℕ), ps.length=3 →
    ((n.primeFactors.image (fun p => p ^ n.factorization p)).sort).Perm ps.flatten →
    (∀ p ∈ ps, p.IsChain (fun x y : ℕ => x ∣ y+1)) →
    n.factorization 3=1 ∧ Even (n.factorization 2) ∧
    ¬3∣(ps.map (fun xs : List ℕ => xs.foldl (fun _ x => x) 1)).prod ∧
    ∃ y∈(n.primeFactors.image (fun p => p ^ n.factorization p)).sort, 3^n.factorization 3 ∣ y+1)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro bound residual
  have small : ({6,60,90,87360} : Set ℕ).Finite := by
    exact (((Set.finite_singleton 87360).insert 90).insert 60).insert 6
  apply (small.union residual).subset
  intro n hn
  by_cases known : ((n=6 ∨ n=60 ∨ n=90) ∨ n=87360)
  · exact Or.inl (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,or_assoc] using known)
  · exact Or.inr ⟨hn,bound n hn.1.1.1 known⟩

end OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
