import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2,
      (ordCompl[2] (n.factorization p)).primeFactors.card ≤ A

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2,
      let m := ordCompl[2] (n.factorization p)
      ∀ q ∈ m.primeFactors, m.factorization q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨(B + 1) ^ A, fun n hn hk p hp => ?_⟩
  let e := n.factorization p
  let m := ordCompl[2] e
  have he : e ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_of_mem_erase hp)
  have hm : m ≠ 0 := (Nat.ordCompl_pos 2 he).ne'
  have sub : (e.divisors.filter fun t => Odd t) ⊆ m.divisors := by
    intro t ht
    obtain ⟨hd, k, h⟩ := Finset.mem_filter.mp ht
    apply Nat.mem_divisors.mpr
    exact ⟨Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_of_mem_divisors hd) (by omega), hm⟩
  apply (Finset.card_le_card sub).trans
  rw [Nat.card_divisors hm]
  calc
    _ ≤ ∏ q ∈ m.primeFactors, (B + 1) := Finset.prod_le_prod' fun q hq =>
      Nat.add_le_add_right (hB n hn hk p hp q hq) 1
    _ = (B + 1) ^ m.primeFactors.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (hA n hn hk p hp)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1
