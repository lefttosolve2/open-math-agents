import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H3_R1_H2_R1

/-- Common prime scales of the total residual and linear products. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors
    let F := fun q : ℕ => 1 + q ^ n.factorization q
    let L := fun q : ℕ => Nat.gcd (1 + q) (F q)
    let D := fun q : ℕ => F q / L q
    ((S.filter (fun p => p ∣ Nat.gcd (∏ q ∈ S, D q) (∏ q ∈ S, L q))).image Nat.log2).card ≤ A

/-- Prime scales in the square part of the total residual product. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors
    let F := fun q : ℕ => 1 + q ^ n.factorization q
    let D := fun q : ℕ => F q / Nat.gcd (1 + q) (F q)
    ((S.filter (fun p => p ^ 2 ∣ ∏ q ∈ S, D q)).image Nat.log2).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H3_R1.H2 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A + B, fun n hn => ?_⟩
  classical
  let S := n.primeFactors
  let F := fun q : ℕ => 1 + q ^ n.factorization q
  let L := fun q : ℕ => Nat.gcd (1 + q) (F q)
  let D := fun q : ℕ => F q / L q
  let U := S.filter (fun p => p ∣ Nat.gcd (∏ q ∈ S, D q) (∏ q ∈ S, L q))
  let V := S.filter (fun p => p ^ 2 ∣ ∏ q ∈ S, D q)
  have cover : S.filter (fun p => ∃ q ∈ S, ∃ r ∈ S,
      q ≠ r ∧ p ∣ D q ∧ p ∣ F r) ⊆ U ∪ V := by
    intro p hp
    obtain ⟨pm, q, hq, r, hr, ne, dq, fr⟩ := Finset.mem_filter.mp hp
    have mul : p ∣ D r * L r := by
      rwa [Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
    rcases (Nat.prime_of_mem_primeFactors pm).dvd_mul.mp mul with dr | lr
    · apply Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨pm, ?_⟩)
      rw [pow_two, ← Finset.mul_prod_erase S D hq]
      exact Nat.mul_dvd_mul dq (dr.trans (Finset.dvd_prod_of_mem D
        (Finset.mem_erase.mpr ⟨ne.symm, hr⟩)))
    · apply Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨pm, ?_⟩)
      exact Nat.dvd_gcd (dq.trans (Finset.dvd_prod_of_mem D hq))
        (lr.trans (Finset.dvd_prod_of_mem L hr))
  have hc := Finset.card_le_card (Finset.image_subset_image (f := Nat.log2) cover)
  rw [Finset.image_union] at hc
  exact hc.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (ha n hn) (hb n hn)))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H3_R1_H2_R1
