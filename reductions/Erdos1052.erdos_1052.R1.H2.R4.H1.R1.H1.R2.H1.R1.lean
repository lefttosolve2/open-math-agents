import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2_H1_R1

/-- Bound families of pairwise coprime odd cofactors with distinct least factors. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ (T : Finset ℕ) (p : ℕ → ℕ),
    let c := fun a => (1 + p a) / 2 ^ k
    (∀ a ∈ T, p a ∈ n.primeFactors ∧ p a ≠ 2 ∧ n.factorization (p a) = 1 ∧
      (1 + p a).factorization 2 = k ∧ (c a).minFac = a) →
    (∀ a ∈ T, ∀ b ∈ T, a ≠ b → Nat.Coprime (c a) (c b)) → T.card ≤ B

/-- Bound families whose odd cofactors intersect pairwise in a prime divisor,
while their least prime factors are distinct. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ (T : Finset ℕ) (p : ℕ → ℕ),
    let c := fun a => (1 + p a) / 2 ^ k
    (∀ a ∈ T, p a ∈ n.primeFactors ∧ p a ≠ 2 ∧ n.factorization (p a) = 1 ∧
      (1 + p a).factorization 2 = k ∧ (c a).minFac = a) →
    (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ Nat.Coprime (c a) (c b)) → T.card ≤ B

/-- Finite two-colour Ramsey bound in the clique and independent set formulation. -/
def H3 : Prop :=
  ∀ A B : ℕ, ∃ N : ℕ, ∀ (S : Finset ℕ) (r : ℕ → ℕ → Prop), Symmetric r →
    (∀ T ⊆ S, (∀ a ∈ T, ∀ b ∈ T, a ≠ b → r a b) → T.card ≤ A) →
    (∀ T ⊆ S, (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ r a b) → T.card ≤ B) →
    S.card ≤ N

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2.H1 := by
  classical
  intro coprime intersect ramsey k
  obtain ⟨A, hA⟩ := coprime k
  obtain ⟨B, hB⟩ := intersect k
  obtain ⟨N, hN⟩ := ramsey A B
  refine ⟨N, fun n hn hns => ?_⟩
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) |>.filter
    (fun p => (1 + p).factorization 2 = k)
  let label := fun p : ℕ => ((1 + p) / 2 ^ k).minFac
  let L := S.image label
  change L.card ≤ N
  have witnesses : ∀ a ∈ L, ∃ p ∈ S, label p = a := fun _ ha => Finset.mem_image.mp ha
  let p := fun a => if ha : a ∈ L then (witnesses a ha).choose else 0
  let c := fun a => (1 + p a) / 2 ^ k
  have valid : ∀ a ∈ L, p a ∈ n.primeFactors ∧ p a ≠ 2 ∧ n.factorization (p a) = 1 ∧
      (1 + p a).factorization 2 = k ∧ (c a).minFac = a := by
    intro a ha
    have hs : p a ∈ S ∧ label (p a) = a := by
      simpa only [p, dif_pos ha] using (witnesses a ha).choose_spec
    obtain ⟨hbase, hk⟩ := Finset.mem_filter.mp hs.1
    obtain ⟨hprime, hodd, hone⟩ := Finset.mem_filter.mp hbase
    exact ⟨hprime, hodd, hone, hk, hs.2⟩
  apply hN L (fun a b => Nat.Coprime (c a) (c b)) (fun _ _ h => h.symm)
  · intro T hT
    exact hA n hn hns T p (fun a ha => valid a (hT ha))
  · intro T hT
    exact hB n hn hns T p (fun a ha => valid a (hT ha))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2_H1_R1
