import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1
-- Credit: @stoyanov-x

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2

/-- The uniform bound after removing the two primes already separated by the factor-graph
estimates: 61 and 71. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23, 37, 41, 53, 79, 83} : Finset ℕ) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n ≤ A

/-- The `z = 61` branch of the factor-graph reduction is impossible. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → z = 61 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → False

/-- The `z = 71` branch of the factor-graph reduction is impossible. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → z = 71 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → False

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2.H1 := by
  rintro ⟨A, hA⟩ h61 h71
  refine ⟨A, fun n hn z hz hzmem hS he h20 h28 hm4 => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem
  rcases hzmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hA n hn 23 (by norm_num) (by simp) hS he h20 h28 hm4
  · exact hA n hn 37 (by norm_num) (by simp) hS he h20 h28 hm4
  · exact hA n hn 41 (by norm_num) (by simp) hS he h20 h28 hm4
  · exact hA n hn 53 (by norm_num) (by simp) hS he h20 h28 hm4
  · exact False.elim (h61 n hn 61 (by norm_num) rfl hS he h20 h28 hm4)
  · exact False.elim (h71 n hn 71 (by norm_num) rfl hS he h20 h28 hm4)
  · exact hA n hn 79 (by norm_num) (by simp) hS he h20 h28 hm4
  · exact hA n hn 83 (by norm_num) (by simp) hS he h20 h28 hm4

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1
