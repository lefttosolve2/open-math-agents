import OMAStatements.S_mo_375002

open OMA.S_mo_375002
open Filter Set
open scoped Topology

namespace OMA.P_mo_375002

lemma seriesSummable (t : ℝ) (ht : 0 ≤ t) :
    Summable (fun k : ℕ => t ^ (k + 1) / ((k + 1 : ℕ) * (k + 1).factorial : ℝ)) := by
  have hs := (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial t)
  apply Summable.of_nonneg_of_le (g := fun k : ℕ => t ^ (k + 1) / ((k + 1 : ℕ) * (k + 1).factorial : ℝ)) _ _ hs
  · intro k
    positivity
  · intro k
    apply div_le_div_of_nonneg_left (pow_nonneg ht _) (by positivity)
    push_cast
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show (0 : ℝ) ≤ ((k + 1).factorial : ℝ) by positivity)]

lemma integral_lt {x y : ℝ} (hx : 1 < x) (hxy : x < y) :
    logIntegral x < logIntegral y := by
  have hp := Real.log_pos hx
  have hq := Real.log_pos (hx.trans hxy)
  have hl := Real.log_lt_log (by linarith : 0 < x) hxy
  have hs := (seriesSummable _ hp.le).tsum_le_tsum
    (fun k => div_le_div_of_nonneg_right (pow_le_pow_left₀ hp.le hl.le _) (by positivity))
    (seriesSummable _ hq.le)
  have hll := Real.log_lt_log hp hl
  unfold logIntegral
  linarith

lemma discrepancy {b : ℝ} (hb : b < Real.exp 1) :
    ∃ x : ℝ, b < x ∧ 1 < x ∧ x < Real.exp 1 ∧
      0 < |(Nat.primeCounting ⌊x⌋₊ : ℝ) - logIntegral x| := by
  obtain ⟨x, hx, hxe⟩ := exists_between (max_lt hb Real.exp_one_gt_two)
  obtain ⟨y, hxy, hye⟩ := exists_between hxe
  have hx2 : 2 ≤ x := (le_max_right b 2).trans hx.le
  have hy2 : 2 ≤ y := hx2.trans hxy.le
  have hfx : ⌊x⌋₊ = 2 := (Nat.floor_eq_iff (by linarith)).2
    (by push_cast; exact ⟨hx2, hxe.trans (by norm_num; exact Real.exp_one_lt_three)⟩)
  have hfy : ⌊y⌋₊ = 2 := (Nat.floor_eq_iff (by linarith)).2
    (by push_cast; exact ⟨hy2, hye.trans (by norm_num; exact Real.exp_one_lt_three)⟩)
  have hlt := integral_lt (by linarith : 1 < x) hxy
  by_cases h : (Nat.primeCounting 2 : ℝ) = logIntegral x
  · refine ⟨y, (lt_of_le_of_lt (le_max_left b 2) hx).trans hxy, by linarith, hye, ?_⟩
    rw [hfy, h]
    exact abs_pos.mpr (sub_ne_zero.mpr hlt.ne)
  · refine ⟨x, lt_of_le_of_lt (le_max_left b 2) hx, by linarith, hxe, ?_⟩
    rw [hfx]
    exact abs_pos.mpr (sub_ne_zero.mpr h)

end OMA.P_mo_375002

open OMA.P_mo_375002

theorem OMA.solution : type_of% @OMA.S_mo_375002.main := by
  intro a ha
  have hB : (cutoffs 1).Nonempty := by
    by_contra hn
    have hl : a 1 + 1 ∈ lowerBounds (cutoffs 1) := by
      intro x hx
      exact (hn ⟨x, hx⟩).elim
    have := (ha 1 (by decide)).2 hl
    linarith
  obtain ⟨B, hB⟩ := hB
  have he : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_two]
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨x, hbx, hx, hxe, hd⟩ := discrepancy hb
    have hlog := Real.log_pos hx
    have hl1 := (Real.log_lt_iff_lt_exp (by linarith : 0 < x)).2 hxe
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hlog.le hl1).const_mul
      (Real.sqrt x / (8 * Real.pi))
    have ht' : Tendsto (fun n : ℕ => Real.sqrt x * Real.log x ^ n / (8 * Real.pi)) atTop (𝓝 0) := by
      simpa [div_mul_eq_mul_div] using ht
    filter_upwards [ht'.eventually_lt_const hd, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hl : x ∈ lowerBounds (cutoffs n) := by
      intro z hz
      by_contra h
      have hp := hz.2 x (le_of_lt (not_le.mp h))
      unfold margin at hp
      linarith
    exact hbx.trans_le ((ha n hn1).2 hl)
  · intro b hb
    obtain ⟨c, hc, hcb⟩ := exists_between hb
    have hc1 : 1 < c := he.trans hc
    have hlc := (Real.lt_log_iff_exp_lt (by linarith : 0 < c)).2 hc
    let D := max B c
    let M := (Nat.primeCounting ⌊D⌋₊ : ℝ) + |logIntegral c| + |logIntegral D|
    have hcD : c ≤ D := le_max_right _ _
    have hcoef : 0 < Real.sqrt c / (8 * Real.pi) := by positivity
    have ht := (tendsto_pow_atTop_atTop_of_one_lt hlc).atTop_mul_const hcoef
    filter_upwards [ht.eventually_gt_atTop M, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hm : c ∈ cutoffs n := by
      refine ⟨hc1, fun x hcx => ?_⟩
      have hx1 := hc1.trans_le hcx
      have hlogx : Real.log c ≤ Real.log x := (Real.log_le_log_iff (by linarith) (by linarith)).2 hcx
      have hlogx1 : 1 ≤ Real.log x := hlc.le.trans hlogx
      unfold margin
      apply sub_pos.mpr
      by_cases hBx : B ≤ x
      · have hp := hB.2 x hBx
        unfold margin at hp
        apply (sub_pos.mp hp).trans_le
        rw [pow_one]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by simpa only [pow_one] using pow_le_pow_right₀ hlogx1 hn1) (Real.sqrt_nonneg _)) (by positivity)
      · have hxD : x ≤ D := (le_of_not_ge hBx).trans (le_max_left _ _)
        have hPc : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Nat.primeCounting ⌊D⌋₊ : ℝ) := by
          exact_mod_cast Nat.monotone_primeCounting (Nat.floor_mono hxD)
        have hI1 : logIntegral c ≤ logIntegral x := by
          rcases hcx.eq_or_lt with rfl | h
          · rfl
          · exact (integral_lt hc1 h).le
        have hI2 : logIntegral x ≤ logIntegral D := by
          rcases hxD.eq_or_lt with h | h
          · rw [h]
          · exact (integral_lt hx1 h).le
        have hbound : |(Nat.primeCounting ⌊x⌋₊ : ℝ) - logIntegral x| ≤ M := by
          dsimp [M]
          apply abs_le.mpr
          constructor <;> linarith [le_abs_self (logIntegral D), neg_abs_le (logIntegral c),
            abs_nonneg (logIntegral D), abs_nonneg (logIntegral c),
            show (0 : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) by positivity]
        apply hbound.trans_lt
        apply hn.trans_le
        rw [mul_comm, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right
          (mul_le_mul (Real.sqrt_le_sqrt hcx) (pow_le_pow_left₀ (Real.log_pos hc1).le hlogx _) (by positivity) (Real.sqrt_nonneg _))
          (by positivity)
    exact ((ha n hn1).1 hm).trans_lt hcb
