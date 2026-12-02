import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → e ≠ 0 →
    ∀ q ∈ (ordCompl[2] e).primeFactors, ∃ r ∈ (p ^ e + 1).primeFactors,
      ordCompl[2] (orderOf (p : ZMod r)) = q

def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2,
      let e := n.factorization p
      ((p ^ e + 1).primeFactors.filter fun r =>
        (ordCompl[2] (orderOf (p : ZMod r))).Prime).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  rintro h ⟨C, hC⟩
  refine ⟨C, fun n hn hk p hp => ?_⟩
  let e := n.factorization p
  let S := (p ^ e + 1).primeFactors.filter fun r =>
    (ordCompl[2] (orderOf (p : ZMod r))).Prime
  let f := fun r : ℕ => ordCompl[2] (orderOf (p : ZMod r))
  have hmem := Finset.mem_of_mem_erase hp
  have he : e ≠ 0 := Finsupp.mem_support_iff.mp hmem
  have sub : (ordCompl[2] e).primeFactors ⊆ S.image f := by
    intro q hq
    obtain ⟨r, hr, heq⟩ := h p e (Nat.prime_of_mem_primeFactors hmem)
      (Finset.ne_of_mem_erase hp) he q hq
    exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
      ⟨hr, heq.symm ▸ Nat.prime_of_mem_primeFactors hq⟩, heq⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (hC n hn hk p hp))

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
