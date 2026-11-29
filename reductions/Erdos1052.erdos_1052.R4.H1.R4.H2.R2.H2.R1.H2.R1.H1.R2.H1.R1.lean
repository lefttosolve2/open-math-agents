import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H2_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∃ C : ℕ, ∀ m a d : ℕ, ¬ 3 ∣ m → 0 < d →
    2 * m = (3 ^ a + 1) * d →
    (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) = 3 ^ a * d →
    ((d).primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (m.factorization p))).card ≤ C

def H2 : Prop :=
  ∃ C : ℕ, ∀ m a d : ℕ, ¬ 3 ∣ m → 0 < d →
    2 * m = (3 ^ a + 1) * d →
    (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) = 3 ^ a * d →
    ((3 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (m.factorization p))).card ≤ C

def H3 : Prop :=
  ∀ p e : ℕ, 3 ∣ 1 + p ^ e → p % 3 = 2 ∧ Odd e

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H2_R1_H1_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ residue
  refine ⟨A + B, ?_⟩
  intro m a d hm hd he hs
  let F := fun p : ℕ => p % 3 = 2 ∧ Odd (m.factorization p)
  classical
  have sub : m.primeFactors.filter (fun p => 3 ∣ 1 + p ^ m.factorization p) ⊆
      d.primeFactors.filter F ∪ (3 ^ a + 1).primeFactors.filter F := by
    intro p hp
    obtain ⟨hpm, hc⟩ := Finset.mem_filter.mp hp
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hpm
    have divides : p ∣ (3 ^ a + 1) * d := he ▸ (dvd_mul_of_dvd_right dvd 2)
    have hf : F p := residue p _ hc
    rcases prime.dvd_mul.mp divides with h | h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨prime, h, by positivity⟩, hf⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨prime, h, hd.ne'⟩, hf⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hA m a d hm hd he hs) (hB m a d hm hd he hs)))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H2_R1_H1_R2_H1_R1
