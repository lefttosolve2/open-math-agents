import OMAReductions.R_Erdos366_erdos_366_R1_H1_R2

-- Step Erdos366.erdos_366.R1.H1.R2.H1: hypothesis H1 of reduction Erdos366.erdos_366.R1.H1.R2
-- Credit: @xiehaifeng717-ui
-- H1 := ∀ a b c d : ℕ, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →     c * d ^ 3 = b ^ 3 * a ^ 2 + 1 →     (b * c * d) ^ 3 = (b ^ 3 * c * a) ^ 2 + b ^ 3 * c ^ 2 ∧     (b * a * d) ^ 6 * (b ^ 3 * c ^ 2) = (b ^ 3 * a ^ 2) ^ 3 * (c * d ^ 3) ^ 2

theorem OMA.solution : OMA.R_Erdos366_erdos_366_R1_H1_R2.H1 :=
  OMA.R_Erdos366_erdos_366_R1_H1_R2.mordell_abc_bridge

