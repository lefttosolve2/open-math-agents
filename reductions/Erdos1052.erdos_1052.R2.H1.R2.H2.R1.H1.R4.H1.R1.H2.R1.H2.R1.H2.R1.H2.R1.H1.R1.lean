import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Prime divisors of a unitary perfect number occur in its unitary divisor sum product.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    ∃ r ∈ n.primeFactors, q ∣ r ^ n.factorization r + 1

-- Bound source families distinguished by private divisors from one residue layer.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    ∀ (a : ZMod p) (e : ℕ), orderOf a ∣ e + e → ¬ orderOf a ∣ e →
    ∀ T : Finset ℕ, T ⊆ n.primeFactors →
      (∀ r ∈ T, ∃ q ∈ n.primeFactors,
        q ≠ p ∧ (q : ZMod p) = a ∧ n.factorization q = e ∧
        q ∣ r ^ n.factorization r + 1 ∧
        ∀ s ∈ T, q ∣ s ^ n.factorization s + 1 → s = r) → T.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  rintro supply ⟨B, bound⟩
  refine ⟨B, ?_⟩
  intro n hn hc p hp ho hm he a e hd hnd
  let S := n.primeFactors.filter (fun q => q ≠ p ∧ (q : ZMod p) = a ∧ n.factorization q = e)
  let covers := fun T : Finset ℕ => ∀ q ∈ S, ∃ r ∈ T, q ∣ r ^ n.factorization r + 1
  let C := n.primeFactors.powerset.filter covers
  have full : n.primeFactors ∈ C := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (by rfl), fun q hq => supply n hn q (Finset.mem_filter.mp hq).1⟩
  obtain ⟨T, hT, minimal⟩ := C.exists_min_image Finset.card ⟨_, full⟩
  obtain ⟨hsub, cover⟩ := Finset.mem_filter.mp hT
  have sub := Finset.mem_powerset.mp hsub
  refine ⟨T, sub, bound n hn hc p hp ho hm he a e hd hnd T sub ?_, cover⟩
  intro r hr
  have missing : ¬ covers (T.erase r) := by
    intro smaller
    have mem : T.erase r ∈ C := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset _ _) sub), smaller⟩
    exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem hr)) (minimal _ mem)
  change ¬ (∀ q ∈ S, ∃ s ∈ T.erase r, q ∣ s ^ n.factorization s + 1) at missing
  push_neg at missing
  obtain ⟨q, hq, privateDiv⟩ := missing
  have uniqueSource : ∀ s ∈ T, q ∣ s ^ n.factorization s + 1 → s = r := by
    intro s hs hdiv
    by_contra hne
    exact privateDiv s (Finset.mem_erase.mpr ⟨hne, hs⟩) hdiv
  obtain ⟨s, hs, hdiv⟩ := cover q hq
  obtain ⟨hqN, hqp, hqa, hqe⟩ := Finset.mem_filter.mp hq
  exact ⟨q, hqN, hqp, hqa, hqe, uniqueSource s hs hdiv ▸ hdiv, uniqueSource⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
