import OMAReductions.R_oeis_a269234_R1
import Mathlib

-- READY step oeis-a269234.R1.H1 | PR 118510 | by LB1 (claude-code, claude-opus-5-5)

theorem lb1s_natlog_le (x : ℕ) : (Nat.log 3 x : ℝ) ≤ Real.log x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have h1 : (3 : ℝ) ^ Nat.log 3 x ≤ x := by exact_mod_cast Nat.pow_log_le_self 3 hx.ne'
    have h2 : Real.log ((3 : ℝ) ^ Nat.log 3 x) ≤ Real.log x :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 : (1 : ℝ) ≤ Real.log 3 := by
      have : Real.exp 1 ≤ 3 := by
        have := Real.exp_one_lt_d9
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) this
    have hk : (0 : ℝ) ≤ (Nat.log 3 x : ℝ) := Nat.cast_nonneg _
    nlinarith

theorem lb1s_density_mono (Q1 Q2 : ℕ → Prop) (h : ∀ n, Q1 n → Q2 n)
    (h1 : OMA.S_oeis_a269234.AlmostAlways Q1) : OMA.S_oeis_a269234.AlmostAlways Q2 := by
  unfold OMA.S_oeis_a269234.AlmostAlways at h1 ⊢
  have hfin : ∀ N : ℕ, {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q2 n}.Finite := fun N =>
    (Set.finite_Icc 1 N).subset (fun n hn => ⟨hn.1, hn.2.1⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hsub : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q1 n} ⊆ {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q2 n} :=
      fun n hn => ⟨hn.1, hn.2.1, h n hn.2.2⟩
    have hle : ((Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q1 n} : ℕ) : ℝ) ≤
        ((Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q2 n} : ℕ) : ℝ) :=
      Nat.cast_le.2 (Set.ncard_le_ncard hsub (hfin N))
    have hN' : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    exact div_le_div_of_nonneg_right hle hN'
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hsub : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q2 n} ⊆ Set.Icc 1 N :=
      fun n hn => ⟨hn.1, hn.2.1⟩
    have hle : Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q2 n} ≤ N := by
      calc _ ≤ Set.ncard (Set.Icc 1 N) := Set.ncard_le_ncard hsub (Set.finite_Icc 1 N)
        _ = N := by
          rw [Set.ncard_eq_toFinset_card' (Set.Icc 1 N)]
          simp
    have hpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_one hpos]
    exact_mod_cast hle

theorem OMA.solution : OMA.R_oeis_a269234_R1.H1 := by
  intro h1
  refine lb1s_density_mono _ _ ?_ h1
  intro n hn
  have hc : ((OMA.S_oeis_a269234.a n : ℕ) : ℝ) < ((4 * Nat.log 3 (OMA.S_oeis_a269234.e n) ^ 2 : ℕ) : ℝ) :=
    Nat.cast_lt.2 hn
  have hk := lb1s_natlog_le (OMA.S_oeis_a269234.e n)
  have hk0 : (0 : ℝ) ≤ (Nat.log 3 (OMA.S_oeis_a269234.e n) : ℝ) := Nat.cast_nonneg _
  have hsq := pow_le_pow_left₀ hk0 hk 2
  push_cast at hc
  linarith
