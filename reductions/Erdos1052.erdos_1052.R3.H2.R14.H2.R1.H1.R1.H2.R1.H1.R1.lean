import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R1_H2_R1_H1_R1

-- Bound the available multiplicity of three.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → 5 ≤ P → (∀ q ∈ n.primeFactors, q ≤ P) →
    n.factorization P = 1 → P ∣ 2 ^ padicValNat 2 n + 1 →
    r.Prime → 3 ≤ r → r < P → r ^ 2 ∣ n →
    n.factorization 3 ≤ K

-- Count the local factors that consume no factor of three.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → 5 ≤ P → (∀ q ∈ n.primeFactors, q ≤ P) →
    n.factorization P = 1 → P ∣ 2 ^ padicValNat 2 n + 1 →
    r.Prime → 3 ≤ r → r < P → r ^ 2 ∣ n →
    (n.primeFactors.filter fun q => ¬ 3 ∣ 1 + q ^ n.factorization q).card ≤ K

-- Every local factor divisible by three consumes at least one unit of its multiplicity.
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter fun q => 3 ∣ 1 + q ^ n.factorization q).card ≤ n.factorization 3

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ hcount
  refine ⟨A + B, ?_⟩
  intro n P r hn hP h5 hmax he hd hr h3 hlt hsq
  have ha := hA n P r hn hP h5 hmax he hd hr h3 hlt hsq
  have hb := hB n P r hn hP h5 hmax he hd hr h3 hlt hsq
  have hc := hcount n hn
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := n.primeFactors) (fun q => 3 ∣ 1 + q ^ n.factorization q)
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R1_H2_R1_H1_R1
