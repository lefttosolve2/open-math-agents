import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- Collect the common even and odd factors from the shifted primes. -/
def H1 : Prop :=
  ∀ (T : Finset ℕ) (q : ℕ), q.Prime → q ≠ 2 →
    (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
    (2 * q) ^ (T.filter (fun p => q ∣ p + 1)).card ∣ ∏ p ∈ T, (p + 1)

/-- Uniformly bound simultaneous powers of two and an odd prime
in twice a unitary perfect number. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q : ℕ, q.Prime → q ≠ 2 →
    ∀ k : ℕ, (2 * q) ^ k ∣ 2 * n → k ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro hcollect ⟨B, hbound⟩
  refine ⟨B, ?_⟩
  intro n S hn _ _ _ T hT hd _ _ e _ q hq hodd
  apply hbound n hn q hq hodd
  apply dvd_trans _ hd
  apply hcollect T q hq hodd
  intro p hp
  have hm := Finset.mem_filter.mp (hT hp)
  exact ⟨Nat.prime_of_mem_primeFactors hm.1, hm.2.1⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
