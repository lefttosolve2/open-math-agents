import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2

/-! Elementary ceiling bound: for 2 <= x, (Nat.ceil x + 1 : ℝ) <= 2 * x. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2.H1 := by
  intro x hx
  have hlt : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  push_cast
  linarith
