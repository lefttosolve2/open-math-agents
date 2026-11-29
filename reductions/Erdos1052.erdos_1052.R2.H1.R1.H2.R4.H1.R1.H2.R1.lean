import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H2_R1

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
    n.primeFactors.card ≤ C

def H2 : Prop :=
  ∀ m : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ m → n ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1.H2 := by
  rintro ⟨m, hm⟩ hb
  obtain ⟨B, hB⟩ := hb m
  refine ⟨B + 1, ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq ho hk hsq hf hv p hp _
  have hsize := hB n hn (hm n q hn hs hr ha hq ho hk hsq hf hv)
  have hmem := (Finset.mem_filter.mp hp).1
  have hpn := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hmem).2.2)
    (Nat.mem_primeFactors.mp hmem).2.1
  exact (Nat.le_of_dvd (Nat.succ_pos p) (Nat.ordProj_dvd _ _)).trans (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H2_R1
