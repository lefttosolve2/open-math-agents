import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R2_H2_R1

-- Lift the component congruence and transfer its odd square to the unitary perfect number.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + q ^ n.factorization q →
    (q : ZMod (p ^ 2)) ^ (p - 1) = 1 → p ^ 2 ∣ n

-- Bound the number of distinct factors in the family with a repeated odd prime.
def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) → n.primeFactors.card ≤ k

-- Fixed prime-factor count gives a uniform size bound for unitary perfect numbers.
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ k → n ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R2.H2 := by
  rintro hlift ⟨k, hcount⟩ hsize
  obtain ⟨B, hB⟩ := hsize k
  refine ⟨B, ?_⟩
  intro n hn hf q hq p hp hodd hd hw
  have hs := hlift n hn q hq p hp hodd hd hw
  have hpn := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hs
  exact (Nat.le_of_dvd hn.2 hpn).trans (hB n hn (hcount n hn hf ⟨p, hp, hodd, hs⟩))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R2_H2_R1
