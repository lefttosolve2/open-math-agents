import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R3.H2.R2.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R3.H2.R2.H1.R1.H2.R2
-- Credit: @shenxicao
-- H1 := ∀ (N : ℕ) (P : ℕ → Prop),     (∀ n, P n → n < N) →     (∀ a g : ℕ, 0 < g →       P a → P (a+g) → P (a+2*g) → P (a+3*g) → False) →     ∀ s : ℕ,       ((range N).filter (fun g => 0 < g ∧         ∃ x : ℕ, x+(x+g) = s ∧ P x ∧ P (x+g))).card ≤       ((range (min s (2*(N-1)-s)+1)).filter         (fun g => 0 < g ∧ g%2 = s%2 ∧ g.factorization 3%2 = 0)).card

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1_H2_R2.H1 := by
  exact OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1_H2_R2.exact_sum_gap_capacity
