import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
    let e := n.factorization q
    let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
    let P := (Nat.gcd s (1 + q ^ e)).primeFactors
    ∀ d ∈ (2 * e).divisors,
      let F := P.filter (fun p => orderOf (q : ZMod p) = d)
      (∏ p ∈ F.filter (fun p => p ≤ q), p) ≤ (d + 1) ^ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
    let e := n.factorization q
    let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
    let P := (Nat.gcd s (1 + q ^ e)).primeFactors
    ∀ d ∈ (2 * e).divisors,
      let F := P.filter (fun p => orderOf (q : ZMod p) = d)
      (∏ p ∈ F.filter (fun p => q < p), p) ≤ q ^ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, fun n hn q hq hodd he d hd => ?_⟩
  let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
  let P := (Nat.gcd s (1 + q ^ n.factorization q)).primeFactors
  let F := P.filter (fun p => orderOf (q : ZMod p) = d)
  let L := F.filter (fun p => p ≤ q)
  let U := F.filter (fun p => q < p)
  have hdpos := Nat.pos_of_mem_divisors hd
  have hL : (d + 1) ^ L.card ≤ ∏ p ∈ L, p := by
    apply Finset.pow_card_le_prod
    intro p hp
    have hpF : p ∈ F := (Finset.mem_filter.mp hp).1
    obtain ⟨hpP, hord⟩ := Finset.mem_filter.mp hpF
    have hprime := Nat.prime_of_mem_primeFactors hpP
    haveI : Fact p.Prime := ⟨hprime⟩
    have hne : (q : ZMod p) ≠ 0 := by
      intro hz
      simp [hz] at hord
      omega
    have hdiv := ZMod.orderOf_dvd_card_sub_one hne
    rw [hord] at hdiv
    have := Nat.le_of_dvd (by have := hprime.two_le; omega : 0 < p - 1) hdiv
    omega
  have hU : q ^ U.card ≤ ∏ p ∈ U, p := Finset.pow_card_le_prod U _ q
    (fun p hp => Nat.le_of_lt (Finset.mem_filter.mp hp).2)
  have hcL : L.card ≤ A := (Nat.pow_le_pow_iff_right (by omega : 1 < d + 1)).mp
    (hL.trans (hA n hn q hq hodd he d hd))
  have hcU : U.card ≤ B := (Nat.pow_le_pow_iff_right (Nat.prime_of_mem_primeFactors hq).one_lt).mp
    (hU.trans (hB n hn q hq hodd he d hd))
  have hcover : F ⊆ L ∪ U := by
    intro p hp
    rcases le_or_gt p q with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
  exact Finset.card_image_le.trans ((Finset.card_le_card hcover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hcL hcU)))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
