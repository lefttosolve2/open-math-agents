import OMAReductions.R_Erdos878_erdos_878_parts_vi_R1

-- Credit: @Oceanswave
/-! Monotonicity and dyadic log-layer bridge (`Erdos878.erdos_878.parts.vi.R1.H1`). -/

open Filter Asymptotics
open scoped Classical

private lemma H_nonneg (x : ℕ) : 0 ≤ Erdos878.H x := by
  unfold Erdos878.H
  exact Finset.sum_nonneg fun n _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma H_mono {x y : ℕ} (hxy : x ≤ y) : Erdos878.H x ≤ Erdos878.H y := by
  unfold Erdos878.H
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hxy)
    fun n _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma log_sq_step {a b : ℝ} (ha : 0 < a) (hb : 2 ≤ b) (hab : a ≤ b ^ 2) :
    Real.log a ≤ (Real.log b) ^ 2 ∨ Real.log a ≤ 2 * Real.log b := by
  right
  have hb_pos : 0 < b := by linarith
  calc Real.log a ≤ Real.log (b ^ 2) := Real.log_le_log ha hab
    _ = 2 * Real.log b := by rw [Real.log_pow]; norm_num

theorem OMA.solution : OMA.R_Erdos878_erdos_878_parts_vi_R1.H1 := by
  rintro ⟨C, hC, hdyadic⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * C, ?_⟩
  let k : ℕ → ℕ := fun x => Nat.log 2 x
  have hk_top : Tendsto k atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨2 ^ M, fun x hx => ?_⟩
    exact Nat.le_log_of_pow_le (by norm_num) hx
  have hk1_top : Tendsto (fun x => k x + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hk_top
  have hL1 : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL2 : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL1
  have hL3 : Tendsto (fun x : ℕ => Real.log (Real.log (Real.log (x : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL2
  have hL4 : Tendsto (fun x : ℕ => Real.log (Real.log (Real.log (Real.log (x : ℝ))))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL3
  have hkL1 : Tendsto (fun x : ℕ => Real.log ((k x + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hk1_top)
  have hkL2 : Tendsto (fun x : ℕ => Real.log (Real.log ((k x + 1 : ℕ) : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hkL1
  filter_upwards
    [eventually_ge_atTop 1,
     hk1_top.eventually hdyadic,
     hk_top.eventually (eventually_ge_atTop 8),
     hL2.eventually (eventually_ge_atTop (2 : ℝ)),
     hL3.eventually (eventually_ge_atTop (2 : ℝ)),
     hL4.eventually (eventually_ge_atTop (0 : ℝ)),
     hkL1.eventually (eventually_gt_atTop (0 : ℝ)),
     hkL2.eventually (eventually_gt_atTop (0 : ℝ))]
    with x hx1 hHk1 hk8 hL2_ge hL3_ge hL4_nn hkL1_pos hkL2_pos
  have h2k_le : 2 ^ k x ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hx_le_2k1 : x ≤ 2 ^ (k x + 1) := (Nat.lt_pow_succ_log_self (by norm_num) x).le
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2k_r : ((2 ^ k x : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h2k_le
  have h2k_pos : (0 : ℝ) < ((2 ^ k x : ℕ) : ℝ) := by positivity
  have hu_ge : (k x : ℝ) / 2 ≤ Real.log (x : ℝ) := by
    calc (k x : ℝ) / 2 = (k x : ℝ) * (1 / 2) := by ring
      _ ≤ (k x : ℝ) * Real.log 2 := by gcongr
      _ = Real.log (((2 : ℝ) ^ k x)) := by rw [Real.log_pow]
      _ = Real.log ((2 ^ k x : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ Real.log (x : ℝ) := Real.log_le_log h2k_pos h2k_r
  have hk8_r : (8 : ℝ) ≤ (k x : ℝ) := by exact_mod_cast hk8
  have hk1_le_u2 : ((k x + 1 : ℕ) : ℝ) ≤ (Real.log (x : ℝ)) ^ 2 := by
    have h1 : ((k x + 1 : ℕ) : ℝ) ≤ ((k x : ℝ) / 2) ^ 2 := by push_cast; nlinarith
    have h2 : ((k x : ℝ) / 2) ^ 2 ≤ (Real.log (x : ℝ)) ^ 2 := by nlinarith
    exact h1.trans h2
  have hk1_pos : (0 : ℝ) < ((k x + 1 : ℕ) : ℝ) := by positivity
  have hstep1 : Real.log ((k x + 1 : ℕ) : ℝ) ≤ (Real.log (Real.log (x : ℝ))) ^ 2 := by
    calc Real.log ((k x + 1 : ℕ) : ℝ)
        ≤ Real.log ((Real.log (x : ℝ)) ^ 2) := Real.log_le_log hk1_pos hk1_le_u2
      _ = 2 * Real.log (Real.log (x : ℝ)) := by rw [Real.log_pow]; norm_num
      _ ≤ (Real.log (Real.log (x : ℝ))) ^ 2 := by nlinarith
  have hstep2 : Real.log (Real.log ((k x + 1 : ℕ) : ℝ)) ≤
      (Real.log (Real.log (Real.log (x : ℝ)))) ^ 2 := by
    calc Real.log (Real.log ((k x + 1 : ℕ) : ℝ))
        ≤ Real.log ((Real.log (Real.log (x : ℝ))) ^ 2) := Real.log_le_log hkL1_pos hstep1
      _ = 2 * Real.log (Real.log (Real.log (x : ℝ))) := by rw [Real.log_pow]; norm_num
      _ ≤ (Real.log (Real.log (Real.log (x : ℝ)))) ^ 2 := by nlinarith
  have hstep3 : Real.log (Real.log (Real.log ((k x + 1 : ℕ) : ℝ))) ≤
      2 * Real.log (Real.log (Real.log (Real.log (x : ℝ)))) := by
    calc Real.log (Real.log (Real.log ((k x + 1 : ℕ) : ℝ)))
        ≤ Real.log ((Real.log (Real.log (Real.log (x : ℝ)))) ^ 2) := Real.log_le_log hkL2_pos hstep2
      _ = 2 * Real.log (Real.log (Real.log (Real.log (x : ℝ)))) := by rw [Real.log_pow]; norm_num
  have h2k1_le_2x : (2 ^ (k x + 1) : ℝ) ≤ 2 * (x : ℝ) := by
    have : (2 ^ (k x + 1) : ℝ) = 2 * ((2 ^ k x : ℕ) : ℝ) := by push_cast; ring
    linarith
  rw [Real.norm_of_nonneg (H_nonneg x),
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg x) hL4_nn)]
  calc Erdos878.H x
      ≤ Erdos878.H (2 ^ (k x + 1)) := H_mono hx_le_2k1
    _ ≤ C * (2 ^ (k x + 1) : ℝ) * Real.log (Real.log (Real.log ((k x + 1 : ℕ) : ℝ))) := hHk1
    _ ≤ C * (2 * (x : ℝ)) * (2 * Real.log (Real.log (Real.log (Real.log (x : ℝ))))) := by
        have h1 : 0 ≤ C * (2 ^ (k x + 1) : ℝ) := by positivity
        have h2 : C * (2 ^ (k x + 1) : ℝ) * Real.log (Real.log (Real.log ((k x + 1 : ℕ) : ℝ))) ≤
            C * (2 ^ (k x + 1) : ℝ) * (2 * Real.log (Real.log (Real.log (Real.log (x : ℝ))))) :=
          mul_le_mul_of_nonneg_left hstep3 h1
        have h3 : C * (2 ^ (k x + 1) : ℝ) * (2 * Real.log (Real.log (Real.log (Real.log (x : ℝ))))) ≤
            C * (2 * (x : ℝ)) * (2 * Real.log (Real.log (Real.log (Real.log (x : ℝ))))) := by
          gcongr
        exact h2.trans h3
    _ = 4 * C * ((x : ℝ) * Real.log (Real.log (Real.log (Real.log (x : ℝ))))) := by ring
