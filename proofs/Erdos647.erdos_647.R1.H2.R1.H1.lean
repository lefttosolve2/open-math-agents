import OMAReductions.R_Erdos647_erdos_647_R1_H2_R1
import Mathlib

-- Step Erdos647.erdos_647.R1.H2.R1.H1
-- Credit: @soumynona-dev
--
-- Each n in B is charged to a predecessor m with n lying in the integer
-- interval from max(L, m + T + 1) through min(U, m + σ₀(m) - 3). The
-- cardinality of B is at most the sum of the lengths of those intervals.

open ArithmeticFunction.sigma Finset

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R1_H2_R1.H1 := by
  classical
  intro L U T B hB hcharge
  let witness : ℕ → ℕ := fun n =>
    if h : n ∈ B then Classical.choose (hcharge n h) else 0
  have hspec : ∀ n ∈ B,
      witness n ≤ U ∧ witness n + T < n ∧ n + 2 < witness n + σ 0 (witness n) := by
    intro n hn
    simpa [witness, dif_pos hn] using Classical.choose_spec (hcharge n hn)
  have hmem : ∀ n ∈ B, witness n ∈ range (U + 1) := by
    intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (hspec n hn).1)
  rw [card_eq_sum_card_fiberwise hmem]
  refine sum_le_sum ?_
  intro m _hm
  let lo := max L (m + T + 1)
  let hi := min U (m + σ 0 m - 3)
  have hsub : B.filter (fun n => witness n = m) ⊆ Icc lo hi := by
    intro n hn
    obtain ⟨hnB, hwm⟩ := mem_filter.mp hn
    obtain ⟨_, hlt, hdiv⟩ := hspec n hnB
    rw [hwm] at hlt hdiv
    have hlow : m + T + 1 ≤ n := Nat.succ_le_of_lt hlt
    have hhigh : n + 3 ≤ m + σ 0 m := Nat.succ_le_of_lt hdiv
    have hge : 3 ≤ m + σ 0 m := le_trans (Nat.le_add_left 3 n) hhigh
    have hsub3 : n ≤ m + σ 0 m - 3 := (Nat.le_sub_iff_add_le hge).mpr hhigh
    obtain ⟨hL, hU⟩ := mem_Icc.mp (hB hnB)
    exact mem_Icc.mpr ⟨max_le hL hlow, le_min hU hsub3⟩
  calc (B.filter (fun n => witness n = m)).card
      ≤ (Icc lo hi).card := card_le_card hsub
    _ = hi + 1 - lo := Nat.card_Icc lo hi
