import OMAReductions.R_Erdos463_erdos_463_R2
import Mathlib

/-!
# Proof of `Erdos463.erdos_463.R2.H1`

Diagonal bridge: with thresholds `N M`, the monotone `U k = max_{i ≤ k} N i + k`, and
`f n` the largest `k ≤ n` with `U k ≤ n`, we get `f → ∞`, and `N (f n) ≤ n` for `n ≥ U 0`,
so the property holds at `M = f n`.
-/

open Filter in
theorem OMA.solution : OMA.R_Erdos463_erdos_463_R2.H1 := by
  intro h
  choose T hT using h
  set U : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup T + k with hU
  have hUt : ∀ k, T k ≤ U k := fun k =>
    (Finset.le_sup (f := T) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (Nat.le_add_right _ _)
  have hUk : ∀ k, k ≤ U k := fun k => Nat.le_add_left _ _
  set f : ℕ → ℕ := fun n => Nat.findGreatest (fun k => U k ≤ n) n with hf
  refine ⟨f, ?_, ?_⟩
  · rw [tendsto_atTop_atTop]
    intro K
    refine ⟨U K, fun n hn => ?_⟩
    exact Nat.le_findGreatest ((hUk K).trans hn) hn
  · filter_upwards [eventually_ge_atTop (U 0)] with n hn
    have hspec : U (f n) ≤ n := Nat.findGreatest_spec (P := fun k => U k ≤ n) (Nat.zero_le _) hn
    exact hT (f n) n ((hUt (f n)).trans hspec)
