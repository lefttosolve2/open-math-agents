import OMAReductions.R_Erdos1029_erdos_1029_R2_H2_R2
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H2_R2.H1 := by
  intro f ε K S hstep hsum k m hk hkm
  have key : ∀ n : ℕ, k ≤ n → f k ≤ Real.exp (∑ j ∈ Finset.Ico k n, ε j) * f n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn, Real.exp_add]
      have h1 : f n ≤ Real.exp (ε n) * f (n + 1) := (hstep n (le_trans hk hn)).2.2
      have h2 : Real.exp (∑ j ∈ Finset.Ico k n, ε j) * f n ≤
          Real.exp (∑ j ∈ Finset.Ico k n, ε j) * (Real.exp (ε n) * f (n + 1)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      calc f k ≤ Real.exp (∑ j ∈ Finset.Ico k n, ε j) * f n := ih
        _ ≤ Real.exp (∑ j ∈ Finset.Ico k n, ε j) * (Real.exp (ε n) * f (n + 1)) := h2
        _ = Real.exp (∑ j ∈ Finset.Ico k n, ε j) * Real.exp (ε n) * f (n + 1) := by ring
  have hsub : ∑ j ∈ Finset.Ico k m, ε j ≤ ∑ j ∈ Finset.Ico K m, ε j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hk)
    intro j hj _
    exact (hstep j (Finset.mem_Ico.mp hj).1).2.1
  have hS : ∑ j ∈ Finset.Ico k m, ε j ≤ S := le_trans hsub (hsum m (le_trans hk hkm))
  have hfm : 0 ≤ f m := (hstep m (le_trans hk hkm)).1
  calc f k ≤ Real.exp (∑ j ∈ Finset.Ico k m, ε j) * f m := key m hkm
    _ ≤ Real.exp S * f m := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hS) hfm
