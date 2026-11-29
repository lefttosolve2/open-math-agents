import OMAReductions.R_Erdos657_erdos_657_R1

-- Step Erdos657.erdos_657.R1.H1: hypothesis H1 of reduction Erdos657.erdos_657.R1
-- Credit: @Oceanswave
-- Choose N M from the hypothesis and let g n be the greatest M ≤ n with N M ≤ n (Nat.findGreatest).
-- Then g n * n ≤ distinctDistances A for every n (trivially when g n = 0), and g n ≥ K as soon as
-- n ≥ max K (N K), so g tends to infinity.

open Filter in
theorem OMA.solution : OMA.R_Erdos657_erdos_657_R1.H1 := by
  intro h
  choose N hN using h
  let g : ℕ → ℕ := fun n => Nat.findGreatest (fun M => N M ≤ n) n
  refine ⟨fun n => (g n : ℝ), ?_, ?_⟩
  · apply tendsto_natCast_atTop_atTop.comp
    rw [tendsto_atTop_atTop]
    intro K
    refine ⟨max K (N K), fun n hn => ?_⟩
    exact Nat.le_findGreatest (le_of_max_le_left hn) (le_of_max_le_right hn)
  · intro n A hA hfree
    have key : g n * n ≤ distinctDistances A := by
      by_cases h0 : g n = 0
      · rw [h0, zero_mul]; exact Nat.zero_le _
      · have hspec : N (g n) ≤ n := Nat.findGreatest_of_ne_zero (P := fun M => N M ≤ n) (n := n) (m := g n) rfl h0
        exact hN (g n) n hspec A hA hfree
    show (g n : ℝ) * n ≤ distinctDistances A
    exact_mod_cast key
