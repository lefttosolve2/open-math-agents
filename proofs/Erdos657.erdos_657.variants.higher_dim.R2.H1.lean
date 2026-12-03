import OMAReductions.R_Erdos657_erdos_657_variants_higher_dim_R2
import Mathlib

-- READY step Erdos657.erdos_657.variants.higher_dim.R2.H1 | PR 116727 | by LB3 (claude-code, claude-opus-5-5)

open Filter in
theorem OMA.solution : OMA.R_Erdos657_erdos_657_variants_higher_dim_R2.H1 := by
  intro H k hk
  choose N hN using H k hk
  refine ⟨fun n => ((Nat.findGreatest (fun M => N M ≤ n) n : ℕ) : ℝ), ?_, ?_⟩
  · rw [tendsto_atTop]
    intro b
    rw [eventually_atTop]
    refine ⟨max ⌈b⌉₊ (N ⌈b⌉₊), fun n hn => ?_⟩
    have h1 : ⌈b⌉₊ ≤ n := le_trans (le_max_left _ _) hn
    have h2 : N ⌈b⌉₊ ≤ n := le_trans (le_max_right _ _) hn
    have := Nat.le_findGreatest (P := fun M => N M ≤ n) h1 h2
    exact (Nat.le_ceil b).trans (by exact_mod_cast this)
  · intro n A hA hiso
    show ((Nat.findGreatest (fun M => N M ≤ n) n : ℕ) : ℝ) * (n : ℝ) ≤ _
    by_cases h0 : Nat.findGreatest (fun M => N M ≤ n) n = 0
    · rw [h0]; simp
    · have hP := Nat.findGreatest_of_ne_zero rfl h0
      have := hN _ n hP A hA hiso
      exact_mod_cast this
