import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Each level above the first has a primitive prime divisor witnessing its order.
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → e ≠ 0 →
    ∀ q ∈ (ordCompl[2] e).primeFactors,
      ∀ j : ℕ, 2 ≤ j → j ≤ (ordCompl[2] e).factorization q →
        ∃ r ∈ (p ^ e + 1).primeFactors, (orderOf (p : ZMod r)).factorization q = j

-- Bound the number of different order valuations in a single shifted prime power.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2, ∀ q : ℕ, q.Prime → q ≠ 2 →
      ((p ^ n.factorization p + 1).primeFactors.image
        (fun r => (orderOf (p : ZMod r)).factorization q)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro h ⟨C, hC⟩
  refine ⟨C + 1, fun n hn hk p hp => ?_⟩
  let e := n.factorization p
  let m := ordCompl[2] e
  change ∀ q ∈ m.primeFactors, m.factorization q ≤ C + 1
  intro q hq
  have he : e ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_of_mem_erase hp)
  have pp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have qp := Nat.prime_of_mem_primeFactors hq
  have qne : q ≠ 2 := by
    intro eq
    subst q
    exact Nat.not_dvd_ordCompl Nat.prime_two he (Nat.dvd_of_mem_primeFactors hq)
  have sub : Finset.Icc 2 (m.factorization q) ⊆
      (p ^ e + 1).primeFactors.image (fun r => (orderOf (p : ZMod r)).factorization q) := by
    intro j hj
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hj
    obtain ⟨r, hr, hjr⟩ := h p e pp (Finset.ne_of_mem_erase hp) he q hq j lo hi
    exact Finset.mem_image.mpr ⟨r, hr, hjr⟩
  have bound := (Finset.card_le_card sub).trans (hC n hn hk p hp q qp qne)
  rw [Nat.card_Icc] at bound
  change m.factorization q ≤ C + 1
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
