import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1 (core16 coreDvd)

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1
-- Credit: @jaredwilder
-- H2 := ∃ A : ℕ, ∀ (a t : ℕ) (P : Finset ℕ),     Odd t → 1 < t → ¬ 3 ∣ t → ¬ 11 ∣ t → ¬ 37 ∣ t → ¬ 41 ∣ t →     a % 20 ≠ 10 → a % 28 ≠ 14 → a % 4 = 2 → ¬ 3 ∣ a →     3 ∈ P → 5 ∈ P →     (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 41) →     (∀ p ∈ P, p ≠ 3 → p ≠ 5 → p % 3 = 1 ∧ p % 5 ≠ 4) →     (2 ^ a + 1) * (1 + 41 ^ (2 ^ 16 * t)) * ∏ p ∈ P, (p + 1) =       2 ^ (a + 1) * 41 ^ (2 ^ 16 * t) * ∏ p ∈ P, p →     a ≤ A

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro a t P ht ht1 h3 h11 h37 h41 ha20 ha28 ha4 ha3 h3P h5P hP hres E
  have hc := core16 132287621890049 1 [1] (by decide +kernel) (by decide +kernel)
  have hd : 132287621890049 ∣ 1 + 41 ^ (2 ^ 16 * t) := by
    exact coreDvd (by simpa only [mul_one] using hc) ht
  exact (Erdos1052.Local.composite_mod3_obstruction41
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) E
    (fun p hp hp3 hp5 _ => hres p hp hp3 hp5)
    hd (by decide) (by decide) (by decide) (by decide)).elim
