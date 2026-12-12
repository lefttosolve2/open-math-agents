import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-! The full three-path branch reduces to two explicit Euler products.
Each remaining list is strictly increasing and all new powers are 1 modulo 3.
The fourth child concerns only integers needing at least four paths. -/
namespace OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ ((n=6 ∨ n=60 ∨ n=90) ∨ n=87360) →
    ∀ ps : List (List ℕ), ps.length=3 → ((n.primeFactors.image (fun p => p ^ n.factorization p)).sort).Perm ps.flatten →
    (∀ p∈ps, p.IsChain (fun x y : ℕ => x ∣ y+1)) →
    (∃ xs u v : List ℕ, n=15*(xs++(u++v)).prod ∧
      24*((xs++(u++v)).map (·+1)).prod=2*n ∧
      (xs++(u++v)).Pairwise Nat.Coprime ∧
      (∀ z∈xs++(u++v), 5<z ∧ z%3=1 ∧ IsPrimePow z ∧ Nat.Coprime 15 z) ∧
      (5::xs).IsChain (fun x y : ℕ => x ∣ y+1) ∧ (1::u).IsChain (fun x y : ℕ => x ∣ y+1) ∧
      (1::v).IsChain (fun x y : ℕ => x ∣ y+1) ∧
      xs.Pairwise (·<·) ∧ u.Pairwise (·<·) ∧ v.Pairwise (·<·)) ∨
    (∃ xs u v : List ℕ, n=3003*(xs++(u++v)).prod ∧
      5376*((xs++(u++v)).map (·+1)).prod=2*n ∧
      (xs++(u++v)).Pairwise Nat.Coprime ∧
      (∀ z∈xs++(u++v), 13<z ∧ z%3=1 ∧ IsPrimePow z ∧ Nat.Coprime 3003 z) ∧
      (11::xs).IsChain (fun x y : ℕ => x ∣ y+1) ∧ (13::u).IsChain (fun x y : ℕ => x ∣ y+1) ∧
      (1::v).IsChain (fun x y : ℕ => x ∣ y+1) ∧
      xs.Pairwise (·<·) ∧ u.Pairwise (·<·) ∧ v.Pairwise (·<·))

def H2 : Prop :=
  ∀ n : ℕ, (∃ xs u v : List ℕ, n=15*(xs++(u++v)).prod ∧
      24*((xs++(u++v)).map (·+1)).prod=2*n ∧
      (xs++(u++v)).Pairwise Nat.Coprime ∧
      (∀ z∈xs++(u++v), 5<z ∧ z%3=1 ∧ IsPrimePow z ∧ Nat.Coprime 15 z) ∧
      (5::xs).IsChain (fun x y : ℕ => x ∣ y+1) ∧ (1::u).IsChain (fun x y : ℕ => x ∣ y+1) ∧
      (1::v).IsChain (fun x y : ℕ => x ∣ y+1) ∧
      xs.Pairwise (·<·) ∧ u.Pairwise (·<·) ∧ v.Pairwise (·<·)) → n=87360

def H3 : Prop :=
  ∀ n : ℕ, ¬ (∃ xs u v : List ℕ, n=3003*(xs++(u++v)).prod ∧
      5376*((xs++(u++v)).map (·+1)).prod=2*n ∧
      (xs++(u++v)).Pairwise Nat.Coprime ∧
      (∀ z∈xs++(u++v), 13<z ∧ z%3=1 ∧ IsPrimePow z ∧ Nat.Coprime 3003 z) ∧
      (11::xs).IsChain (fun x y : ℕ => x ∣ y+1) ∧ (13::u).IsChain (fun x y : ℕ => x ∣ y+1) ∧
      (1::v).IsChain (fun x y : ℕ => x ∣ y+1) ∧
      xs.Pairwise (·<·) ∧ u.Pairwise (·<·) ∧ v.Pairwise (·<·))

def H4 : Prop :=
  {n : ℕ | (Erdos1052.IsUnitaryPerfect n ∧ 5 ≤ n.primeFactors.card ∧ 3 ∣ n ∧
    6 ≤ padicValNat 2 n ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1 ∧
    ¬ (∃ u v : List ℕ, ((n.primeFactors.image (fun p => p^n.factorization p)).sort).Perm (u++v) ∧
      u.IsChain (fun x y : ℕ => x ∣ y+1) ∧ v.IsChain (fun x y : ℕ => x ∣ y+1))) ∧
    ¬ (∃ ps : List (List ℕ), ps.length=3 ∧ ((n.primeFactors.image (fun p => p ^ n.factorization p)).sort).Perm ps.flatten ∧ (∀ p∈ps, p.IsChain (fun x y : ℕ => x ∣ y+1)))}.Finite

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro split five eleven residual
  have small : ({6,60,90,87360} : Set ℕ).Finite := by
    exact (((Set.finite_singleton 87360).insert 90).insert 60).insert 6
  apply (small.union residual).subset
  intro n hn
  by_cases known : ((n=6 ∨ n=60 ∨ n=90) ∨ n=87360)
  · exact Or.inl (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,or_assoc] using known)
  · refine Or.inr ⟨hn.1.1.1,?_⟩
    rintro ⟨ps,len,perm,chains⟩
    rcases split n hn.1.1.1.1 known ps len perm chains with h|h
    · exact known (Or.inr (five n h))
    · exact eleven n h

end OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
