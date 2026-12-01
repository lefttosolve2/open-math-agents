import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
A complementary reduction for H3.  H1 packages the residue-class classification
that remains after the 2^20 sieve.  H2 packages the three independent uniform
bounds needed on the exact 2^20, exact 2^24, and 2^33-divisible branches.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    1048576 ∣ padicValNat 2 n →
    padicValNat 2 n % 2 ^ 21 = 2 ^ 20 ∨
      padicValNat 2 n % 2 ^ 25 = 2 ^ 24 ∨
      2 ^ 33 ∣ padicValNat 2 n

def H2 : Prop :=
  ∃ A20 A24 A33 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    (padicValNat 2 n % 2 ^ 21 = 2 ^ 20 → padicValNat 2 n ≤ A20) ∧
    (padicValNat 2 n % 2 ^ 25 = 2 ^ 24 → padicValNat 2 n ≤ A24) ∧
    (2 ^ 33 ∣ padicValNat 2 n → padicValNat 2 n ≤ A33)

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro hclass hbound
  obtain ⟨A20, A24, A33, hb⟩ := hbound
  refine ⟨max A20 (max A24 A33), ?_⟩
  intro n hn hp h3 hd
  rcases hclass n hn hp h3 hd with h20 | h24 | h33
  · exact (hb n hn hp h3).1 h20 |>.trans (le_max_left _ _)
  · exact (hb n hn hp h3).2.1 h24 |>.trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hb n hn hp h3).2.2 h33 |>.trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3

