import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H2.R1.H1.R2.H2.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H2.R1.H1.R2.H2.R2.H1
-- Credit: @stoyanov-x

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R2_H1_R1

def H1 : Prop :=
  (∃ q : ℕ, q.Prime ∧ q ∣ 257 ^ (524288 : ℕ) + 1 ∧ q % 7 = 3) →
    ∃ q : ℕ,
      q.Prime ∧ q ∣ 257 ^ (524288 : ℕ) + 1 ∧ q % 7 = 3 ∧ ¬ 257 ∣ q + 1

def H2 : Prop :=
  ∀ q : ℕ,
    q.Prime → q ∣ 257 ^ (524288 : ℕ) + 1 → q % 7 = 3 → ¬ 257 ∣ q + 1 →
      ∃ x : ℕ,
        Relation.ReflTransGen (fun (x y : ℕ) => y.Prime ∧ y ≠ 2 ∧ y ≠ 257 ∧ y ∣ x + 1) q x ∧
        ((x < 651 ∧ x ∉ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ)) ∨
          (3 ∣ x + 1 ∧ x ≠ 5) ∨ (5 ∣ x + 1 ∧ x ≠ 19) ∨ (7 ∣ x + 1 ∧ x ≠ 223) ∨
          ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r * r ∣ x + 1)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R2.H1 := by
  rintro h1 h2 hroot
  obtain ⟨q, hq, hqdiv, hq7, hqnot⟩ := h1 hroot
  obtain ⟨x, hx⟩ := h2 q hq hqdiv hq7 hqnot
  exact ⟨q, x, hq, hqdiv, hq7, hx⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R2_H1_R1
