import OMAStatements.S_mo_415025
import Mathlib
theorem hq2aux_415025_dvd (p : ℕ) [hp : Fact p.Prime] (k N : ℕ) (h : p * k ≤ N) :
    p ^ k ∣ N.factorial := by
  have h1 : p ^ k ∣ p ^ padicValNat p (p * k).factorial := by
    apply pow_dvd_pow
    rw [padicValNat_factorial_mul]
    omega
  exact (h1.trans pow_padicValNat_dvd).trans (Nat.factorial_dvd_factorial h)

theorem hq2aux_415025_lim (p : ℕ) [hp : Fact p.Prime] :
    Filter.Tendsto (fun N : ℕ => ((N.factorial : ℕ) : ℚ_[p])) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hlt : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hp1
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hlt
  refine ⟨p * k, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hd : ((p : ℤ) ^ k) ∣ ((N.factorial : ℕ) : ℤ) := by
    exact_mod_cast hq2aux_415025_dvd p k N hN
  have hn := (Padic.norm_int_le_pow_iff_dvd (p := p) ((N.factorial : ℕ) : ℤ) k).2 hd
  have e : (p : ℝ) ^ (-(k : ℤ)) = (1 / (p : ℝ)) ^ k := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [e] at hn
  push_cast at hn
  exact lt_of_le_of_lt hn hk

theorem OMA.solution : type_of% @OMA.S_mo_415025.main := by
  intro p _
  have hL := hq2aux_415025_lim p
  have s1 : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n * n.factorial : ℕ) : ℚ_[p]) =
      ((N.factorial : ℕ) : ℚ_[p]) - 1 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
      push_cast
      ring
  have s2 : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n.factorial * (n ^ 2 + 1) : ℕ) : ℚ_[p]) =
      ((N.factorial : ℕ) : ℚ_[p]) * ((N : ℚ_[p]) - 1) + 1 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
      push_cast
      ring
  constructor
  · simp_rw [s1]
    have := hL.sub_const 1
    rw [zero_sub] at this
    exact this
  · simp_rw [s2]
    have h0 : Filter.Tendsto (fun N : ℕ => ((N.factorial : ℕ) : ℚ_[p]) * ((N : ℚ_[p]) - 1))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero] at hL ⊢
      refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hL
      rw [norm_mul]
      have : ‖((N : ℚ_[p]) - 1)‖ ≤ 1 := by
        have := Padic.norm_int_le_one (p := p) ((N : ℤ) - 1)
        push_cast at this
        exact this
      exact mul_le_of_le_one_right (norm_nonneg _) this
    have := h0.add_const 1
    rw [zero_add] at this
    exact this
