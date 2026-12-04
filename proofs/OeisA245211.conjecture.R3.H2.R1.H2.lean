import OMAReductions.R_OeisA245211_conjecture_R3_H2_R1

/-! The ancestor reduction R3 proves exactly this inequality as its public
lemma `cut_gcd`, by expanding the fixed-point equation across relatively
prime factors. Reuse that proof to close the descendant hypothesis. -/

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R3_H2_R1.H2 := by
  intro x y hx hy hc hf
  exact OMA.R_OeisA245211_conjecture_R3.cut_gcd hx hy hc hf
