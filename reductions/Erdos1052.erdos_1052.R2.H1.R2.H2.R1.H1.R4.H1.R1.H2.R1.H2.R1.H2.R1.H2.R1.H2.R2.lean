import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

-- Count the distinct multiplicative orders realized among the prime divisors.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    ∀ (a : ZMod p) (e : ℕ), orderOf a ∣ e + e → ¬ orderOf a ∣ e →
      ∀ r ∈ n.primeFactors,
        ((((n.primeFactors.filter (fun q => q ≠ p ∧ (q : ZMod p) = a ∧ n.factorization q = e)).filter
          (fun q => q ∣ r ^ n.factorization r + 1))).image (fun q : ℕ => orderOf (r : ZMod q))).card ≤ B

-- Bound the multiplicity of a single order among the eligible prime divisors.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    ∀ (a : ZMod p) (e : ℕ), orderOf a ∣ e + e → ¬ orderOf a ∣ e →
      ∀ r ∈ n.primeFactors,
        ∀ d : ℕ, ((((n.primeFactors.filter (fun q => q ≠ p ∧ (q : ZMod p) = a ∧ n.factorization q = e)).filter
          (fun q => q ∣ r ^ n.factorization r + 1))).filter (fun q => orderOf (r : ZMod q) = d)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B + A * B, ?_⟩
  intro n hn hc p hp ho hm he a e hd hnd r hr
  specialize hA n hn hc p hp ho hm (by omega) a e hd hnd r hr
  specialize hB n hn hc p hp ho hm (by omega) a e hd hnd r hr
  let S := (((n.primeFactors.filter (fun q => q ≠ p ∧ (q : ZMod p) = a ∧ n.factorization q = e)).filter
          (fun q => q ∣ r ^ n.factorization r + 1)))
  let ord := (fun q : ℕ => orderOf (r : ZMod q))
  let D := S.image ord
  let F := fun d : ℕ => S.filter (fun q => ord q = d)
  have cover : S ⊆ D.biUnion F := by
    intro q hq
    exact Finset.mem_biUnion.mpr ⟨ord q, Finset.mem_image_of_mem ord hq,
      Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
  calc
    S.card ≤ (D.biUnion F).card := Finset.card_le_card cover
    _ ≤ ∑ d ∈ D, (F d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ D, B := Finset.sum_le_sum fun d _ => hB d
    _ = D.card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right B hA
    _ ≤ A + B + A * B := by omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2
