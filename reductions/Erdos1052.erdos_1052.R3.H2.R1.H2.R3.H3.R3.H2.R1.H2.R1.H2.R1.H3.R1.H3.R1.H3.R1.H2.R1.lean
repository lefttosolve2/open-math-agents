import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1

/-- Bound the number of distinct orders realized by the selected primes. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors,
      p ∣ q ^ n.factorization q + 1 →
      let S := (q ^ n.factorization q + 1).primeFactors.filter (fun r => p ∣ r - 1)
      (S.image (fun r => orderOf (q : ZMod r))).card ≤ B

/-- Bound the number of selected prime divisors at a single order. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors,
      p ∣ q ^ n.factorization q + 1 →
      let S := (q ^ n.factorization q + 1).primeFactors.filter (fun r => p ∣ r - 1)
      ∀ d : ℕ, (S.filter (fun r => orderOf (q : ZMod r) = d)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  rintro ⟨A, orders⟩ ⟨B, fibers⟩
  refine ⟨A * B, ?_⟩
  intro n hn hk p hp q hq hd
  classical
  let S := (q ^ n.factorization q + 1).primeFactors.filter (fun r => p ∣ r - 1)
  let f := fun r : ℕ => orderOf (q : ZMod r)
  change S.card ≤ A * B
  calc
    S.card = ∑ d ∈ S.image f, (S.filter (fun r => f r = d)).card :=
      by rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem (fun r hr => Finset.mem_image_of_mem f hr)]
    _ ≤ ∑ _d ∈ S.image f, B := Finset.sum_le_sum fun d _ => fibers n hn hk p hp q hq hd d
    _ = (S.image f).card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right B (orders n hn hk p hp q hq hd)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
