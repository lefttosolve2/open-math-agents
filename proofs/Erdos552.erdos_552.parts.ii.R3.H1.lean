import OMAReductions.R_Erdos552_erdos_552_parts_ii_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos552_erdos_552_parts_ii_R3.H1 := by
  intro hcore c hc
  refine (hcore ⌈c⌉₊).mono ?_
  intro n hn
  simp only [Set.mem_setOf_eq] at hn ⊢
  set R : ℕ := SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
    (completeBipartiteGraph (Fin 1) (Fin n)) with hR
  set d : ℕ := R + ⌈c⌉₊ - n with hd
  have hdge : (R : ℝ) + ⌈c⌉₊ - n ≤ d := by
    have : R + ⌈c⌉₊ ≤ d + n := by omega
    have : ((R + ⌈c⌉₊ : ℕ) : ℝ) ≤ ((d + n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  have hdsq : (d : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast hn
  have hceil : c ≤ (⌈c⌉₊ : ℝ) := Nat.le_ceil c
  linarith
