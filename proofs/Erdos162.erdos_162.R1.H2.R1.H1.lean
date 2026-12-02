import OMAReductions.R_Erdos162_erdos_162_R1_H2_R1

open Filter Topology

theorem OMA.solution : OMA.R_Erdos162_erdos_162_R1_H2_R1.H1 := by
  intro a h
  let B := fun n : ℕ => (Nat.log 2 n : ℝ) + 1
  have hB (n : ℕ) : 0 < B n := by dsimp [B]; positivity
  have hC : CauchySeq (fun n => (a n : ℝ) / B n) := by
    refine Metric.cauchySeq_iff.2 (fun ε hε => ?_)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    let j : ℕ := k + 1
    have hj : 1 ≤ j := Nat.succ_pos _
    have hjR : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have hje : 1 / (j : ℝ) < ε := by simpa [j] using hk
    obtain ⟨N, hN⟩ := h j hj
    refine ⟨N, fun n hn m hm => ?_⟩
    have oneSide (u v : ℕ) (hu : N ≤ u) (hv : N ≤ v) :
        (a u : ℝ) / B u - (a v : ℝ) / B v < 1 / (j : ℝ) := by
      have hcast : (j : ℝ) * (a u : ℝ) * B v < (j : ℝ) * (a v : ℝ) * B u + B u * B v := by
        dsimp [B]
        exact_mod_cast hN u v hu hv
      rw [div_sub_div _ _ (hB u).ne' (hB v).ne']
      apply (div_lt_div_iff₀ (mul_pos (hB u) (hB v)) hjR).2
      nlinarith only [hcast]
    rw [Real.dist_eq, abs_lt]
    constructor
    · have hv := (oneSide m n hm hn).trans hje
      linarith
    · exact (oneSide n m hn hm).trans hje
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hC
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hδ : Tendsto (fun n : ℕ => Real.log 2 / Real.log (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hlog.inv_tendsto_atTop.const_mul (Real.log 2)
  have hupper : Tendsto (fun n : ℕ => 1 + Real.log 2 / Real.log (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hδ
  have hr : Tendsto (fun n : ℕ => B n * Real.log 2 / Real.log (n : ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    all_goals filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    · have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hp : Real.log (n : ℝ) ≤ B n * Real.log 2 := by
        have ht : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by
          exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : (1 : ℕ) < 2) n).le
        simpa [Real.log_pow, B] using Real.log_le_log (by positivity : (0 : ℝ) < n) ht
      exact (le_div_iff₀ hl).2 (by simpa using hp)
    · have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hp : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
        rw [← Real.log_pow]
        apply Real.log_le_log (by positivity)
        exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
      rw [← div_self hl.ne', ← add_div]
      apply (div_le_div_iff_of_pos_right hl).2
      dsimp [B]
      linarith only [hp, add_mul (Nat.log 2 n : ℝ) 1 (Real.log 2)]
  have ht := hl.mul hr
  refine ⟨l / Real.log 2, ?_⟩
  have htwo : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have ht' := ht.div_const (Real.log 2)
  rw [mul_one] at ht'
  refine ht'.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  change (a n : ℝ) / B n * (B n * Real.log 2 / Real.log (n : ℝ)) / Real.log 2 =
    (a n : ℝ) / Real.log (n : ℝ)
  field_simp [(hB n).ne', htwo, hln] <;> ring
