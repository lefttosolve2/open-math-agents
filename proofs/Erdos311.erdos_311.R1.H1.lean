import OMAReductions.R_Erdos311_erdos_311_R1

-- Credit: @Oceanswave
/-! Finite-minimum positivity, `sInf`-elimination, and log-limit bridge (`Erdos311.erdos_311.R1.H1`). -/

open Finset Filter Topology
open scoped Classical

private def candSet (N : ℕ) : Set ℝ :=
  {x : ℝ | x ≠ 0 ∧ ∃ A ⊆ Finset.Icc 1 N, x = |1 - ∑ n ∈ A, (1 : ℝ) / n|}

private lemma candSet_nonempty (N : ℕ) : (candSet N).Nonempty :=
  ⟨1, one_ne_zero, ∅, Finset.empty_subset _, by simp⟩

private lemma candSet_finite (N : ℕ) : (candSet N).Finite := by
  have hsub : candSet N ⊆
      (fun A : Finset ℕ => |1 - ∑ n ∈ A, (1 : ℝ) / n|) ''
        (((Finset.Icc 1 N).powerset : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    rintro x ⟨_, A, hA, rfl⟩
    exact ⟨A, Finset.mem_coe.mpr (Finset.mem_powerset.mpr hA), rfl⟩
  exact ((Finset.finite_toSet _).image _).subset hsub

private lemma delta_mem_candSet (N : ℕ) : Erdos311.delta N ∈ candSet N :=
  (candSet_finite N).isClosed.csInf_mem (candSet_nonempty N) (candSet_finite N).bddBelow

private lemma delta_pos (N : ℕ) : 0 < Erdos311.delta N := by
  obtain ⟨hne, A, _, heq⟩ := delta_mem_candSet N
  rw [heq] at hne ⊢
  exact lt_of_le_of_ne (abs_nonneg _) hne.symm

private lemma rat_sum_cast (A : Finset ℕ) :
    ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ) = ∑ n ∈ A, (1 : ℝ) / n := by
  push_cast
  rfl

private lemma rat_sum_ne_one_iff (A : Finset ℕ) :
    (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 ↔ |1 - ∑ n ∈ A, (1 : ℝ) / n| ≠ 0 := by
  rw [abs_ne_zero, sub_ne_zero, ← rat_sum_cast]
  constructor
  · intro h heq
    apply h
    have : (1 : ℝ) = ((1 : ℚ) : ℝ) := by norm_num
    rw [this, Rat.cast_inj] at heq
    exact heq.symm
  · intro h heq
    apply h
    rw [heq]
    norm_num

theorem OMA.solution : OMA.R_Erdos311_erdos_311_R1.H1 := by
  rintro ⟨c, hc, hbounds⟩
  refine ⟨c, hc, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhalf := hbounds (ε / 2) (by positivity)
  rw [Filter.eventually_atTop] at hhalf
  obtain ⟨N0, hN0⟩ := hhalf
  refine ⟨max N0 1, fun N hN => ?_⟩
  have hN_ge0 : N0 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  obtain ⟨hlow, hupp⟩ := hN0 N hN_ge0
  have hd_pos : 0 < Erdos311.delta N := delta_pos N
  have hdelta_ge : Real.exp (-(c + ε / 2) * (N : ℝ)) ≤ Erdos311.delta N := by
    refine le_csInf (candSet_nonempty N) ?_
    rintro x ⟨hxne, A, hA, rfl⟩
    have hqne : (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 := (rat_sum_ne_one_iff A).mpr hxne
    simpa [rat_sum_cast] using hlow A hA hqne
  have hdelta_le : Erdos311.delta N ≤ Real.exp (-(c - ε / 2) * (N : ℝ)) := by
    obtain ⟨A, hA, hqne, hle⟩ := hupp
    have hxmem : |1 - ∑ n ∈ A, (1 : ℝ) / n| ∈ candSet N :=
      ⟨(rat_sum_ne_one_iff A).mp hqne, A, hA, rfl⟩
    have h1 : Erdos311.delta N ≤ |1 - ∑ n ∈ A, (1 : ℝ) / n| :=
      csInf_le (candSet_finite N).bddBelow hxmem
    rw [rat_sum_cast] at hle
    exact h1.trans hle
  have hlog_ge : -(c + ε / 2) * (N : ℝ) ≤ Real.log (Erdos311.delta N) := by
    have := Real.log_le_log (Real.exp_pos _) hdelta_ge
    rwa [Real.log_exp] at this
  have hlog_le : Real.log (Erdos311.delta N) ≤ -(c - ε / 2) * (N : ℝ) := by
    have := Real.log_le_log hd_pos hdelta_le
    rwa [Real.log_exp] at this
  have hupper_q : -Real.log (Erdos311.delta N) / (N : ℝ) ≤ c + ε / 2 := by
    rw [div_le_iff₀ hN_pos]
    linarith
  have hlower_q : c - ε / 2 ≤ -Real.log (Erdos311.delta N) / (N : ℝ) := by
    rw [le_div_iff₀ hN_pos]
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
