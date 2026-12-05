import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R1_H1_R1

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R1.H3.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R1.H3.R2.H2.R1.H1.R1
-- Credit: @xiehaifeng717-ui
-- H1 := ∀ V B : Finset ℝ²,     (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →     (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, a ≠ b ∧ c ≠ d ∧       line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →     let S := (B.powersetCard 2).image (fun ab : Finset ℝ² => affineSpan ℝ (ab : Set ℝ²))     ∃ (f : ↥V ↪ ↥S) (σ : Equiv.Perm ↥S),       (∀ p : V, f p ≠ σ (f p) ∧ p.val ∈ (f p).val ∧ p.val ∈ (σ (f p)).val) ∧       let D := univ.map f       let I := D ∩ D.map σ.toEmbedding       4 * V.card + B.card ≤ B.card ^ 2 + 2 * I.card ∧       ∀ L ∈ I, (V.filter (fun p => p ∈ L.val)).card = 2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R1_H1_R1.H1 :=
  OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R1_H1_R1.exists_secant_permutation

