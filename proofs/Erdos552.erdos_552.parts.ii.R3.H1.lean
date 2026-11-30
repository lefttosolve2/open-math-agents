import OMAReductions.R_Erdos552_erdos_552_parts_ii_R3

theorem OMA.solution : OMA.R_Erdos552_erdos_552_parts_ii_R3.H1 := by
  intro h c hc
  apply (h ⌈c⌉₊).mono
  intro n hn
  simp only [Set.mem_setOf_eq] at hn ⊢
  set R := SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
    (completeBipartiteGraph (Fin 1) (Fin n)) with hR
  set d := R + ⌈c⌉₊ - n with hd
  have h1 : ((d : ℝ)) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : |(d : ℝ)| ≤ Real.sqrt n := Real.abs_le_sqrt h1
  have h3 : (d : ℝ) ≤ Real.sqrt n := le_trans (le_abs_self _) h2
  have h4 : R + ⌈c⌉₊ ≤ d + n := by omega
  have h5 : (R : ℝ) + (⌈c⌉₊ : ℝ) ≤ (d : ℝ) + n := by exact_mod_cast h4
  have h6 : c ≤ (⌈c⌉₊ : ℝ) := Nat.le_ceil c
  linarith
