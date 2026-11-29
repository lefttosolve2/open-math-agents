import OMAReductions.R_Erdos463_erdos_463_R1

-- Credit: @Oceanswave
/-! Step-function synthesis (`Nat.findGreatest`) and divergence bridge
(`Erdos463.erdos_463.R1.H1`). -/

open Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos463_erdos_463_R1.H1 := by
  intro h2
  let N : ℕ → ℕ := fun K => Classical.choose (h2 K)
  have hN : ∀ K n : ℕ, N K ≤ n → ∃ m : ℕ, m.Composite ∧ n + K < m ∧ m < n + m.minFac :=
    fun K => Classical.choose_spec (h2 K)
  let f : ℕ → ℕ := fun n => Nat.findGreatest (fun K => N K ≤ n) n
  have hf_tend : Tendsto f atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨max B (N B), fun n hn => ?_⟩
    exact Nat.le_findGreatest (le_max_left B (N B) |>.trans hn) ((le_max_right B (N B)).trans hn)
  refine ⟨f, hf_tend, ?_⟩
  filter_upwards [eventually_ge_atTop (N 0)] with n hn0
  have hNf : N (f n) ≤ n :=
    Nat.findGreatest_spec (P := fun K => N K ≤ n) (Nat.zero_le n) hn0
  exact hN (f n) n hNf
