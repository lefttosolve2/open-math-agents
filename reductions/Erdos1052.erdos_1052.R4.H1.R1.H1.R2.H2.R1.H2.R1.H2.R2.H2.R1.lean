import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H2_R2_H2_R1

-- Take the q-valuation of the unitary divisor product.
def H1 : Prop :=
  ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    n.factorization q = (1 + 2 ^ n.factorization 2).factorization q +
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ q ∣ 1 + p ^ n.factorization p),
        (1 + p ^ n.factorization p).factorization q

-- Bound the number of contributing odd prime powers.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    let b := ordCompl[q] (n.factorization 2)
    (2 * q - 1) ^ 2 ≤ 1 + 2 ^ b → C < b →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ q ∣ 1 + p ^ n.factorization p)).card ≤ C

-- Bound the multiplicity contributed by any one odd prime power.
def H3 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    let b := ordCompl[q] (n.factorization 2)
    (2 * q - 1) ^ 2 ≤ 1 + 2 ^ b → C < b →
    ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ q ∣ 1 + p ^ n.factorization p),
      (1 + p ^ n.factorization p).factorization q ≤ C

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H2_R2.H2 := by
  classical
  intro hval
  rintro ⟨K, hK⟩ ⟨L, hL⟩
  refine ⟨K + L + K * L, ?_⟩
  intro n q hn ha hq hne
  dsimp only
  intro hs hv
  by_contra! h
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ q ∣ 1 + p ^ n.factorization p)
  have hc : S.card ≤ K := hK n q hn ha hq hne hs (by omega)
  have hw : ∀ p ∈ S, (1 + p ^ n.factorization p).factorization q ≤ L :=
    hL n q hn ha hq hne hs (by omega)
  have hsum : (∑ p ∈ S, (1 + p ^ n.factorization p).factorization q) ≤ K * L := calc
    _ ≤ ∑ _p ∈ S, L := Finset.sum_le_sum hw
    _ = S.card * L := by simp
    _ ≤ K * L := Nat.mul_le_mul_right L hc
  have he := hval n q hn ha hq hne
  change n.factorization q = _ + ∑ p ∈ S, (1 + p ^ n.factorization p).factorization q at he
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H2_R2_H2_R1
