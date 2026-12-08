import OMAStatements.S_oeis_a076635

open OMA.S_oeis_a076635 (b)
open Filter
open scoped Topology

lemma oma_quad_bound (n : ℕ) (hn : 0 < n) (j : ℕ) :
    |b n (j+1)| ≤ 1 ∧ |b n (j+2)| ≤ 1 := by
  induction j with
  | zero =>
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    constructor
    · change |b n 1| ≤ 1
      rw [b, abs_of_nonneg (by positivity)]
      exact (div_le_iff₀ (by positivity)).2 (by simpa using hn')
    · norm_num [b]
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    change |b n (j+3)| ≤ 1
    have hrec : b n (j+3) = |b n (j+2)| - b n (j+1)^2 := by
      rw [b]
      · rw [show j+2-1 = j+1 by omega]
      all_goals omega
    rw [hrec, abs_le]
    have hb := abs_le.mp ih.1
    have hs : b n (j+1)^2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hb.1)]
    constructor
    · linarith [abs_nonneg (b n (j+2))]
    · linarith [sq_nonneg (b n (j+1)), ih.2]

lemma oma_log_ratio : Tendsto (fun k : ℕ => Real.log k / (k : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero
  exact h.comp tendsto_natCast_atTop_atTop

lemma oma_quad_no_limit (n : ℕ) (hn : 0 < n) (L : ℝ) :
    ¬ Tendsto (fun k : ℕ => (b n k - k) / Real.log k) atTop (𝓝 L) := by
  intro h
  have hzero : Tendsto (fun k : ℕ => (b n k - k) / (k : ℝ)) atTop (𝓝 0) := by
    have hm := h.mul oma_log_ratio
    rw [mul_zero] at hm
    apply hm.congr'
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with k hk
    have hl : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
    rw [div_mul_div_comm, mul_comm (Real.log (k : ℝ)), mul_div_mul_right _ _ hl.ne']
  have hle : ∀ᶠ k : ℕ in atTop, (b n k - k) / (k : ℝ) ≤ -(1/2) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hp : (2 : ℝ) ≤ (j+1 : ℕ) := by exact_mod_cast hk
    rw [div_le_iff₀ (by positivity)]
    linarith [le_abs_self (b n (j+1)), (oma_quad_bound n hn j).1]
  have := le_of_tendsto hzero hle
  norm_num at this

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076635.main) := by
  intro h
  obtain ⟨L, hL⟩ := (h 2 (by norm_num)).2
  exact oma_quad_no_limit 2 (by norm_num) L hL