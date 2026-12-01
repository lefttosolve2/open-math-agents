import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1

-- Bound the number of occupied binary magnitude classes.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    ∀ (a : ZMod p) (e : ℕ), orderOf a ∣ e + e → ¬ orderOf a ∣ e →
      ∀ r ∈ n.primeFactors,
        let D := ((((n.primeFactors.filter (fun q => q ≠ p ∧ (q : ZMod p) = a ∧ n.factorization q = e)).filter
          (fun q => q ∣ r ^ n.factorization r + 1))).image (fun q : ℕ => orderOf (r : ZMod q)))
      (D.image Nat.log2).card ≤ B

-- Bound the concentration of distinct orders at any one binary magnitude.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    ∀ (a : ZMod p) (e : ℕ), orderOf a ∣ e + e → ¬ orderOf a ∣ e →
      ∀ r ∈ n.primeFactors,
        let D := ((((n.primeFactors.filter (fun q => q ≠ p ∧ (q : ZMod p) = a ∧ n.factorization q = e)).filter
          (fun q => q ∣ r ^ n.factorization r + 1))).image (fun q : ℕ => orderOf (r : ZMod q)))
      ∀ j : ℕ, (D.filter (fun d => d.log2 = j)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B + A * B, ?_⟩
  intro n hn hc p hp ho hm he a e hd hnd r hr
  specialize hA n hn hc p hp ho hm (by omega) a e hd hnd r hr
  specialize hB n hn hc p hp ho hm (by omega) a e hd hnd r hr
  let D := ((((n.primeFactors.filter (fun q => q ≠ p ∧ (q : ZMod p) = a ∧ n.factorization q = e)).filter
          (fun q => q ∣ r ^ n.factorization r + 1))).image (fun q : ℕ => orderOf (r : ZMod q)))
  let J := D.image Nat.log2
  let F := fun j : ℕ => D.filter (fun d => d.log2 = j)
  have cover : D ⊆ J.biUnion F := by
    intro d hd
    exact Finset.mem_biUnion.mpr ⟨d.log2, Finset.mem_image_of_mem Nat.log2 hd,
      Finset.mem_filter.mpr ⟨hd, rfl⟩⟩
  calc
    D.card ≤ (J.biUnion F).card := Finset.card_le_card cover
    _ ≤ ∑ j ∈ J, (F j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ J, B := Finset.sum_le_sum fun j _ => hB j
    _ = J.card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right B hA
    _ ≤ A + B + A * B := by omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1
