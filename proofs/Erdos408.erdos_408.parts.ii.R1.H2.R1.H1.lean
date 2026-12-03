import OMAReductions.R_Erdos408_erdos_408_parts_ii_R1_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos408_erdos_408_parts_ii_R1_H2_R1.H1 := by
  intro F α K hK h
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let C := 64 * K + 2 * α^2
  have hC : 0 ≤ C := by positivity
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (max (N : ℝ) (Real.exp (Real.exp 1) + 1))] with x hx
  let m := ⌊x⌋₊
  have hxN : (N : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hxE : Real.exp (Real.exp 1) + 1 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 ≤ x := (by positivity : 0 ≤ Real.exp (Real.exp 1) + 1).trans hxE
  have hmN : N ≤ m := (Nat.le_floor_iff hx0).2 hxN
  have hmx : (m : ℝ) ≤ x := Nat.floor_le hx0
  have hxm : x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmE : Real.exp (Real.exp 1) ≤ (m : ℝ) := by linarith
  have hE : (1 : ℝ) ≤ Real.exp 1 := by simpa using Real.exp_le_exp.2 (show (0 : ℝ) ≤ 1 by norm_num)
  have hm1 : (1 : ℝ) ≤ m := (show (1 : ℝ) ≤ Real.exp (Real.exp 1) by
    simpa using Real.exp_le_exp.2 ((by norm_num : (0:ℝ) ≤ 1).trans hE)).trans hmE
  have hm0 : (0 : ℝ) < m := by linarith
  have hmh : Real.exp 1 ≤ Real.log (m : ℝ) := (Real.le_log_iff_exp_le hm0).2 hmE
  have hml : 1 ≤ Real.log (m : ℝ) := hE.trans hmh
  have hlx : Real.log (m : ℝ) ≤ Real.log x := Real.log_le_log hm0 hmx
  have hlm : 0 < Real.log (m : ℝ) := by linarith
  have hllm : 1 ≤ Real.log (Real.log (m : ℝ)) := (Real.le_log_iff_exp_le hlm).2 hmh
  have hlm1 : Real.log (2 : ℝ) ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith [ht]
  have hnear : Real.log x ≤ Real.log (m : ℝ) + 1 := by
    have hle : x ≤ 2 * (m : ℝ) := by linarith
    have hlog := Real.log_le_log (hm0.trans_le hmx) hle
    rw [Real.log_mul (by norm_num) hm0.ne'] at hlog
    linarith
  have hllnear : Real.log (Real.log x) ≤ 2 * Real.log (Real.log (m : ℝ)) := by
    have hle : Real.log x ≤ 2 * Real.log (m : ℝ) := by linarith
    have hlog := Real.log_le_log (hlm.trans_le hlx) hle
    rw [Real.log_mul (by norm_num) hlm.ne'] at hlog
    linarith
  have hllx : 0 < Real.log (Real.log x) := by
    have := Real.log_le_log hlm hlx
    linarith
  have hscale : ((m : ℝ) * Real.log m ^ 2) / Real.log (Real.log m)^5 ≤
      32 * (x * Real.log x ^ 2 / Real.log (Real.log x)^5) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have ha : (m : ℝ) * Real.log m ^ 2 ≤ x * Real.log x ^ 2 := by gcongr
    have hb : Real.log (Real.log x)^5 ≤ 32 * Real.log (Real.log m)^5 := by
      calc
        _ ≤ (2 * Real.log (Real.log m))^5 := by gcongr
        _ = _ := by ring
    calc
      _ ≤ (x * Real.log x^2) * (32 * Real.log (Real.log m)^5) := by gcongr
      _ = _ := by ring
  let S := Finset.Icc 1 m
  let e := α * (Real.log (m : ℝ) - Real.log x)
  have hd : (Real.log (m : ℝ) - Real.log x)^2 ≤ 1 := by nlinarith [sq_nonneg (Real.log x - Real.log (m : ℝ) - 1), mul_nonneg (sub_nonneg.2 hlx) (show 0 ≤ 1 - (Real.log x - Real.log (m : ℝ)) by linarith)]
  have he : e^2 ≤ α^2 := by
    dsimp [e]
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg α)]
  have hent : ∑ n ∈ S, (F n - α * Real.log x)^2 ≤
      ∑ n ∈ S, (2 * (F n - α * Real.log m)^2 + 2 * α^2) := by
    refine Finset.sum_le_sum fun n _ => ?_
    have hde : F n - α * Real.log x = (F n - α * Real.log m) + e := by dsimp [e]; ring
    rw [hde]
    nlinarith [sq_nonneg ((F n - α * Real.log m) - e)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hent
  have hsc : S.card = m := by simp [S, Nat.card_Icc]
  simp only [Finset.sum_const, nsmul_eq_mul, hsc] at hent
  have hv := hN m hmN
  change ∑ n ∈ S, (F n - α * Real.log m)^2 ≤ _ at hv
  have hA : 0 ≤ x * Real.log x ^ 2 / Real.log (Real.log x) ^ 5 := by positivity
  have hxl : 1 ≤ Real.log x := hml.trans hlx
  have hB : (m : ℝ) ≤ x * Real.log x := hmx.trans (by nlinarith [mul_nonneg hx0 (sub_nonneg.2 hxl)])
  have hV : ∑ n ∈ S, (F n - α * Real.log m)^2 ≤
      (32*K) * (x * Real.log x ^ 2 / Real.log (Real.log x) ^ 5) := by
    refine hv.trans ?_
    calc
      _ ≤ K * (32 * (x * Real.log x ^ 2 / Real.log (Real.log x) ^ 5)) := mul_le_mul_of_nonneg_left hscale hK
      _ = _ := by ring
  change ∑ n ∈ S, (F n - α * Real.log x)^2 ≤ _
  dsimp [C]
  nlinarith [mul_le_mul_of_nonneg_left hB (show 0 ≤ 2 * α^2 by positivity),
    mul_nonneg (by positivity : 0 ≤ 2 * α^2) hA,
    mul_nonneg (by positivity : 0 ≤ 64 * K) (show 0 ≤ x * Real.log x by positivity)]
