import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1

/-!
# Split the global 2-adic bound into support width and fixed-support height

H1 is the uniform prime-support bound.  H2 is the fixed-support exponent bound.
Together they give the target uniform bound on `v_2(n)`.
-/

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R1.H2
-- Credit: @stoyanov-x

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1_H2_R1

/-- Uniform width of the prime support. -/
def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ K

/-- Uniform height after fixing the width of the prime support. -/
def H2 : Prop := ∀ K : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ K → n.factorization 2 ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1.H2 := by
  rintro ⟨K, hK⟩ hA
  obtain ⟨A, hA⟩ := hA K
  exact ⟨A, fun n hn => hA n hn (hK n hn)⟩

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1_H2_R1
