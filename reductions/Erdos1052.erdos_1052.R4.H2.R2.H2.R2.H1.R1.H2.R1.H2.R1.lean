import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R1_H2_R1_H2_R1

open Finset

/-- Two distinct shift factors supply two copies of an odd common prime. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors, r ≠ q →
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ q ^ n.factorization q + 1 →
        p ∣ r ^ n.factorization r + 1 → p ^ 2 ∣ n

/-- Uniform local bound on square divisors of n with prime base in one shift. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    (((q ^ n.factorization q + 1).primeFactors.erase 2).filter
      (fun p => p ^ 2 ∣ n)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R1_H2_R1.H2 := by
  rintro hsq ⟨B, hB⟩
  refine ⟨B, fun n hn q hq => (card_le_card ?_).trans (hB n hn q hq)⟩
  intro p hp
  obtain ⟨hshift, r, hr, hd⟩ := mem_filter.mp hp
  obtain ⟨hne, hrn⟩ := mem_erase.mp hr
  obtain ⟨hodd, hfac⟩ := mem_erase.mp hshift
  obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hfac
  exact mem_filter.mpr ⟨hshift, hsq n hn q hq r hrn hne p hprime hodd hdiv hd⟩

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R1_H2_R1_H2_R1
