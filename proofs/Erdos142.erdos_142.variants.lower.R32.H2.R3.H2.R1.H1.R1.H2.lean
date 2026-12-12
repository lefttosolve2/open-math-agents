import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R3_H2_R1_H1_R1

-- Credit: @NathanNT
open Filter Real

-- Round (log q)^(1+e) upwards. The two powers of log q that matter
-- have exponents (1+e)*s and 1, so a fixed constant can be absorbed.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R3_H2_R1_H1_R1.H2 := by
  intro s hs hs1
  obtain ⟨e, he, he'⟩ := exists_between (div_pos (sub_pos.mpr hs1) hs)
  have he' := (lt_div_iff₀ hs).mp he'
  have gap : 0 < 1 - (1 + e) * s := by linarith
  refine ⟨e, he, ?_⟩
  intro C hC M
  have ht : Tendsto (fun q : ℕ => log q) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hscale := (tendsto_rpow_atTop (show 0 < 1 + e by positivity)).comp ht
  have hgap := (tendsto_rpow_atTop gap).comp ht
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    hscale.eventually (eventually_ge_atTop (M : ℝ)),
    hscale.eventually (eventually_ge_atTop 1),
    hgap.eventually (eventually_gt_atTop (C * (2 : ℝ) ^ s))] with q hq hM h1 hbig
  let x := log (q : ℝ)
  let m := ⌈x ^ (1 + e)⌉₊
  have hx : 0 < x := hq
  have hceil : x ^ (1 + e) ≤ (m : ℝ) := Nat.le_ceil _
  have hm : (m : ℝ) ≤ 2 * x ^ (1 + e) := by
    have hu : (m : ℝ) < x ^ (1 + e) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hl : 1 ≤ x ^ (1 + e) := h1
    linarith
  refine ⟨m, (Nat.cast_le (α := ℝ)).mp (le_trans hM hceil), ?_, ?_⟩
  · have hh : C * 2 ^ s < x ^ (1 - (1 + e) * s) := hbig
    rw [rpow_sub hx, rpow_one, lt_div_iff₀ (by positivity)] at hh
    calc
      _ ≤ C * (2 * x ^ (1 + e)) ^ s :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hm hs.le) hC.le
      _ < x := by
        rw [mul_rpow (by norm_num) (by positivity), ← rpow_mul hx.le, ← mul_assoc]
        exact hh
  · intro b hb
    have h : (q : ℝ) / x ^ (1 + e) < (b : ℝ) := hb
    have hqb := (div_lt_iff₀ (by positivity : 0 < x ^ (1 + e))).mp h
    have hqm : (q : ℝ) ≤ (m : ℝ) * b := by
      rw [mul_comm]
      exact hqb.le.trans (mul_le_mul_of_nonneg_left hceil (by positivity))
    exact_mod_cast hqm
