import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R3
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R3.H1 := by
  classical
  intro h
  choose T hT using h
  let U : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup T + k
  have hUT : ∀ k, T k ≤ U k := fun k =>
    le_trans (Finset.le_sup (f := T) (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      (Nat.le_add_right _ _)
  have hUk : ∀ k, k ≤ U k := fun k => Nat.le_add_left _ _
  let K : ℕ → ℕ := fun n => Nat.findGreatest (fun k => U k ≤ n) n
  refine ⟨fun n => if U 0 ≤ n then 1 / ((K n : ℝ) + 1) else (n : ℝ), ?_, ?_⟩
  · have hK : Tendsto K atTop atTop := by
      rw [tendsto_atTop]
      intro k
      rw [eventually_atTop]
      refine ⟨U k, fun n hn => ?_⟩
      exact Nat.le_findGreatest (P := fun k => U k ≤ n) ((hUk k).trans hn) hn
    have h1 : Tendsto (fun n => (K n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hK)
    have h2 : Tendsto (fun n => 1 / ((K n : ℝ) + 1)) atTop (nhds 0) :=
      h1.inv_tendsto_atTop.congr (fun n => by simp [one_div])
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (U 0)] with n hn
    show 1 / ((K n : ℝ) + 1) = if U 0 ≤ n then 1 / ((K n : ℝ) + 1) else (n : ℝ)
    rw [if_pos hn]
  · intro n A hA
    show ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + (if U 0 ≤ n then 1 / ((K n : ℝ) + 1) else (n : ℝ))
    by_cases hn : U 0 ≤ n
    · rw [if_pos hn]
      have hspec : U (K n) ≤ n :=
        Nat.findGreatest_spec (P := fun k => U k ≤ n) (Nat.zero_le _) hn
      exact hT (K n) n ((hUT (K n)).trans hspec) A hA
    · rw [if_neg hn]
      have hsub := hA.1
      have hcard : A.card ≤ n := by
        have := Finset.card_le_card hsub
        simpa using this
      calc ∑ a ∈ A, (1 : ℝ) / a ≤ ∑ a ∈ A, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro a ha
            have h1a : 1 ≤ a := (Finset.mem_Icc.mp (hsub ha)).1
            have : (1 : ℝ) ≤ a := by exact_mod_cast h1a
            rw [div_le_one (by linarith)]
            exact this
        _ = (A.card : ℝ) := by simp
        _ ≤ n := by exact_mod_cast hcard
        _ ≤ 1 + n := by linarith
