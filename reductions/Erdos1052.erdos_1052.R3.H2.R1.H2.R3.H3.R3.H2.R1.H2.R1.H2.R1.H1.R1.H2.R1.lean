import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors.erase 2,
    ∀ q ∈ (p ^ n.factorization p + 1).primeFactors.erase 2,
      let d := orderOf (p : ZMod q)
      d ∣ 2 * n.factorization p ∧ ¬ d ∣ n.factorization p ∧
        q ∈ (n.gcd ((Polynomial.cyclotomic d ℤ).eval (p : ℤ)).natAbs).primeFactors

def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2, ∀ d : ℕ,
      d ∣ 2 * n.factorization p → ¬ d ∣ n.factorization p →
      (n.gcd ((Polynomial.cyclotomic d ℤ).eval (p : ℤ)).natAbs).primeFactors.card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  rintro hloc ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro n hn hk p hp
  dsimp only
  intro d
  let F := ((p ^ n.factorization p + 1).primeFactors.erase 2).filter
    fun q => orderOf (p : ZMod q) = d
  change F.card ≤ C
  have locate (q : ℕ) (hq : q ∈ F) : d ∣ 2 * n.factorization p ∧ ¬ d ∣ n.factorization p ∧
      q ∈ (n.gcd ((Polynomial.cyclotomic d ℤ).eval (p : ℤ)).natAbs).primeFactors := by
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hq
    exact he ▸ hloc n hn p hp q hs
  by_cases h : F.Nonempty
  · obtain ⟨q, hq⟩ := h
    obtain ⟨hd, hnd, _⟩ := locate q hq
    exact (Finset.card_le_card fun r hr => (locate r hr).2.2).trans (hC n hn hk p hp d hd hnd)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
