import OMAReductions.R_Erdos311_erdos_311_R1

-- Step Erdos311.erdos_311.R1.H1
-- Credit: @xor2k

open Finset Filter Topology
open scoped Classical

theorem OMA.solution : OMA.R_Erdos311_erdos_311_R1.H1 := by
  rintro ⟨c, hc, hbounds⟩
  refine ⟨c, hc, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hbounds (ε / 2) (by linarith))
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨hlb, A₀, hA₀_sub, hA₀_ne, hub⟩ := hN₀ N hN0
  set S : Set ℝ := {x : ℝ | x ≠ 0 ∧ ∃ A ⊆ Icc 1 N, x = |1 - ∑ n ∈ A, (1 : ℝ) / n|}
  have hsum_cast : ∀ A : Finset ℕ, ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ) = ∑ n ∈ A, (1 : ℝ) / n := by
    intro A; push_cast; rfl
  have hne_iff : ∀ A : Finset ℕ, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 ↔ |1 - ∑ n ∈ A, (1 : ℝ) / n| ≠ 0 := by
    intro A
    rw [abs_ne_zero, sub_ne_zero, ← hsum_cast A]
    constructor
    · intro h heq
      apply h
      have : ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by simpa using heq.symm
      exact Rat.cast_injective this
    · intro h heq
      apply h
      rw [heq]; norm_num
  have hS_ne : S.Nonempty := by
    refine ⟨|1 - ∑ n ∈ A₀, (1 : ℝ) / n|, (hne_iff A₀).mp hA₀_ne, A₀, hA₀_sub, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact abs_nonneg _⟩
  have hdelta_lb : Real.exp (-(c + ε / 2) * (N : ℝ)) ≤ Erdos311.delta N := by
    refine le_csInf hS_ne ?_
    rintro x ⟨hxne, A, hAsub, rfl⟩
    have hAne : (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 := (hne_iff A).mpr hxne
    rw [← hsum_cast A]
    exact hlb A hAsub hAne
  have hdelta_ub : Erdos311.delta N ≤ Real.exp (-(c - ε / 2) * (N : ℝ)) := by
    have hmem : |1 - ∑ n ∈ A₀, (1 : ℝ) / n| ∈ S := ⟨(hne_iff A₀).mp hA₀_ne, A₀, hA₀_sub, rfl⟩
    have h1 : Erdos311.delta N ≤ |1 - ∑ n ∈ A₀, (1 : ℝ) / n| := csInf_le hS_bdd hmem
    rw [← hsum_cast A₀] at h1
    exact h1.trans hub
  have hdelta_pos : 0 < Erdos311.delta N := lt_of_lt_of_le (Real.exp_pos _) hdelta_lb
  have hlog_lb : -(c + ε / 2) * (N : ℝ) ≤ Real.log (Erdos311.delta N) := by
    have := Real.log_le_log (Real.exp_pos _) hdelta_lb
    rwa [Real.log_exp] at this
  have hlog_ub : Real.log (Erdos311.delta N) ≤ -(c - ε / 2) * (N : ℝ) := by
    have := Real.log_le_log hdelta_pos hdelta_ub
    rwa [Real.log_exp] at this
  have hdiv_lb : c - ε / 2 ≤ -Real.log (Erdos311.delta N) / (N : ℝ) := by
    rw [le_div_iff₀ hN_pos]
    linarith
  have hdiv_ub : -Real.log (Erdos311.delta N) / (N : ℝ) ≤ c + ε / 2 := by
    rw [div_le_iff₀ hN_pos]
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
