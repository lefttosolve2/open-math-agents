import OMAStatements.S_mo_382918

namespace OMA.S_mo_382918_proof

open MeasureTheory Set Metric
open scoped ENNReal NNReal

abbrev U : Set ℂ := Metric.ball (0 : ℂ) 1

noncomputable def phi (d : ℝ) (ζ : ℂ) : ℝ :=
  Real.log (1 + d / ‖ζ‖)

noncomputable def K (z w : ℂ) : ℝ :=
  Real.log (‖z - w‖ / ‖1 - z * starRingEnd ℂ w‖)

def outerAnn (n : ℕ) : Set ℂ :=
  {ζ : ℂ | (2 : ℝ) ^ n ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (n + 1)}

def innerAnn (n : ℕ) : Set ℂ :=
  {ζ : ℂ | (2 : ℝ)⁻¹ ^ (n + 1) < ‖ζ‖ ∧ ‖ζ‖ ≤ (2 : ℝ)⁻¹ ^ n}

noncomputable def C_phi : ℝ≥0∞ :=
  ∫⁻ ζ : ℂ, ENNReal.ofReal ((phi 1 ζ) ^ 3)

lemma coe_nnreal_pi : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
  rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

lemma volume_U : volume U = ENNReal.ofReal Real.pi := by
  rw [U, Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul, coe_nnreal_pi]

lemma ae_ne_volume (z : ℂ) : ∀ᵐ w ∂(volume : Measure ℂ), w ≠ z := by
  rw [ae_iff]
  have hset : {w : ℂ | ¬ w ≠ z} = {z} := by ext w; simp
  rw [hset]
  exact measure_singleton z

lemma phi_nonneg {d : ℝ} (hd : 0 ≤ d) (ζ : ℂ) : 0 ≤ phi d ζ := by
  unfold phi
  apply Real.log_nonneg
  have hdiv : 0 ≤ d / ‖ζ‖ := div_nonneg hd (norm_nonneg ζ)
  linarith

lemma measurable_phi (d : ℝ) : Measurable (phi d) := by
  unfold phi
  exact Real.measurable_log.comp
    ((continuous_norm.measurable.const_div d).const_add 1)

lemma measurable_K (z : ℂ) : Measurable (K z) := by
  unfold K
  have h1 : Measurable (fun w : ℂ => ‖z - w‖) :=
    (continuous_const.sub continuous_id).norm.measurable
  have h2 : Measurable (fun w : ℂ => ‖1 - z * starRingEnd ℂ w‖) :=
    (continuous_const.sub (continuous_const.mul Complex.continuous_conj)).norm.measurable
  exact Real.measurable_log.comp (h1.fun_div h2)

lemma cube_le_cube {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 3 ≤ b ^ 3 := by
  have hb : 0 ≤ b := le_trans ha hab
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have h1 : b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + b * a + a ^ 2) := by ring
  have h2 : 0 ≤ (b - a) * (b ^ 2 + b * a + a ^ 2) := by positivity
  linarith

lemma add_cube_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by
  have h1 : 4 * (x ^ 3 + y ^ 3) - (x + y) ^ 3 = 3 * (x + y) * (x - y) ^ 2 := by ring
  have h2 : 0 ≤ 3 * (x + y) * (x - y) ^ 2 := by positivity
  linarith

lemma add_three_cube_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ 3 ≤ 16 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  have h1 : (a + b + c) ^ 3 ≤ 4 * ((a + b) ^ 3 + c ^ 3) :=
    add_cube_le (add_nonneg ha hb) hc
  have h2 : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := add_cube_le ha hb
  have hc3 : 0 ≤ c ^ 3 := pow_nonneg hc 3
  linarith

lemma add_four_cube_le {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    (a + b + c + e) ^ 3 ≤ 16 * (a ^ 3 + b ^ 3 + c ^ 3 + e ^ 3) := by
  have h0 : a + b + c + e = (a + b) + (c + e) := by ring
  rw [h0]
  have h1 : ((a + b) + (c + e)) ^ 3 ≤ 4 * ((a + b) ^ 3 + (c + e) ^ 3) :=
    add_cube_le (add_nonneg ha hb) (add_nonneg hc he)
  have h2 : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := add_cube_le ha hb
  have h3 : (c + e) ^ 3 ≤ 4 * (c ^ 3 + e ^ 3) := add_cube_le hc he
  linarith

lemma abs_norm_sub_norm_le_norm_sub (a b : ℂ) : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := by
  rw [abs_le]
  have h1 : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
    simpa [sub_add_cancel] using norm_add_le (a - b) b
  have h2 : ‖b‖ ≤ ‖a - b‖ + ‖a‖ := by
    have h2' := norm_add_le (b - a) a
    rw [sub_add_cancel, norm_sub_rev] at h2'
    exact h2'
  constructor <;> linarith

lemma abs_log_div_le {A B d : ℝ} (hA : 0 < A) (hB : 0 < B) (hd : 0 ≤ d) (hAB : |A - B| ≤ d) :
    |Real.log (A / B)| ≤ Real.log (1 + d / A) + Real.log (1 + d / B) := by
  have h1 : 0 ≤ Real.log (1 + d / A) := Real.log_nonneg (by linarith [div_nonneg hd hA.le])
  have h2 : 0 ≤ Real.log (1 + d / B) := Real.log_nonneg (by linarith [div_nonneg hd hB.le])
  have hAB' := abs_le.mp hAB
  have h_ub : Real.log (A / B) ≤ Real.log (1 + d / B) := by
    apply Real.log_le_log (div_pos hA hB)
    have hle : A / B ≤ (B + d) / B := div_le_div_of_nonneg_right (by linarith) hB.le
    rwa [add_div, div_self hB.ne'] at hle
  have h_lb : Real.log (B / A) ≤ Real.log (1 + d / A) := by
    apply Real.log_le_log (div_pos hB hA)
    have hle : B / A ≤ (A + d) / A := div_le_div_of_nonneg_right (by linarith) hA.le
    rwa [add_div, div_self hA.ne'] at hle
  have h_neg : Real.log (A / B) = -Real.log (B / A) := by
    rw [Real.log_div hA.ne' hB.ne', Real.log_div hB.ne' hA.ne']
    ring
  rw [abs_le]
  constructor <;> linarith

lemma abs_log_le_of_le_two {t : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 2) :
    |Real.log t| ≤ Real.log 2 + Real.log (1 + 1 / t) := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog1 : 0 ≤ Real.log (1 + 1 / t) :=
    Real.log_nonneg (by linarith [div_pos zero_lt_one ht0])
  have h_ub : Real.log t ≤ Real.log 2 := Real.log_le_log ht0 ht2
  have h_lb : -Real.log t ≤ Real.log (1 + 1 / t) := by
    rw [← Real.log_inv, ← one_div]
    exact Real.log_le_log (div_pos zero_lt_one ht0) (by linarith)
  rw [abs_le]
  constructor <;> linarith

lemma one_sub_mul_conj_pos {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) :
    0 < ‖1 - z * starRingEnd ℂ w‖ := by
  simp only [U, Metric.mem_ball, dist_zero_right] at hz hw
  have hzw : ‖z * starRingEnd ℂ w‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    calc ‖z‖ * ‖w‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hw.le (norm_nonneg z)
      _ = ‖z‖ := mul_one _
      _ < 1 := hz
  have htri := norm_add_le (1 - z * starRingEnd ℂ w) (z * starRingEnd ℂ w)
  rw [sub_add_cancel, norm_one] at htri
  linarith

lemma abs_K_le {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) (hwz : w ≠ z) :
    |K z w| ≤ 2 * Real.log 2 + phi 1 (z - w) + phi 1 (1 - z * starRingEnd ℂ w) := by
  have hA_pos : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz.symm)
  have hB_pos : 0 < ‖1 - z * starRingEnd ℂ w‖ := one_sub_mul_conj_pos hz hw
  simp only [U, Metric.mem_ball, dist_zero_right] at hz hw
  have hA_le : ‖z - w‖ ≤ 2 := by
    have := norm_sub_le z w
    linarith
  have hB_le : ‖1 - z * starRingEnd ℂ w‖ ≤ 2 := by
    have htri := norm_sub_le (1 : ℂ) (z * starRingEnd ℂ w)
    rw [norm_one, norm_mul, Complex.norm_conj] at htri
    have hzw : ‖z‖ * ‖w‖ ≤ 1 := by
      calc ‖z‖ * ‖w‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hw.le (norm_nonneg z)
        _ = ‖z‖ := mul_one _
        _ ≤ 1 := hz.le
    linarith
  have hK : K z w = Real.log ‖z - w‖ - Real.log ‖1 - z * starRingEnd ℂ w‖ :=
    Real.log_div hA_pos.ne' hB_pos.ne'
  have htri : |K z w| ≤ |Real.log ‖z - w‖| + |Real.log ‖1 - z * starRingEnd ℂ w‖| := by
    rw [hK]
    simpa only [Real.norm_eq_abs] using
      norm_sub_le (Real.log ‖z - w‖) (Real.log ‖1 - z * starRingEnd ℂ w‖)
  have h1 := abs_log_le_of_le_two hA_pos hA_le
  have h2 := abs_log_le_of_le_two hB_pos hB_le
  unfold phi
  linarith

lemma abs_K_sub_K_le {z₁ z₂ w : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) (hw : w ∈ U)
    (hw₁ : w ≠ z₁) (hw₂ : w ≠ z₂) :
    |K z₁ w - K z₂ w| ≤
      phi ‖z₁ - z₂‖ (z₁ - w) + phi ‖z₁ - z₂‖ (z₂ - w) +
      phi ‖z₁ - z₂‖ (1 - z₁ * starRingEnd ℂ w) + phi ‖z₁ - z₂‖ (1 - z₂ * starRingEnd ℂ w) := by
  have hA₁ : 0 < ‖z₁ - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₁.symm)
  have hA₂ : 0 < ‖z₂ - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₂.symm)
  have hB₁ : 0 < ‖1 - z₁ * starRingEnd ℂ w‖ := one_sub_mul_conj_pos hz₁ hw
  have hB₂ : 0 < ‖1 - z₂ * starRingEnd ℂ w‖ := one_sub_mul_conj_pos hz₂ hw
  have hdiff : K z₁ w - K z₂ w =
      Real.log (‖z₁ - w‖ / ‖z₂ - w‖) -
        Real.log (‖1 - z₁ * starRingEnd ℂ w‖ / ‖1 - z₂ * starRingEnd ℂ w‖) := by
    unfold K
    rw [Real.log_div hA₁.ne' hB₁.ne', Real.log_div hA₂.ne' hB₂.ne',
      Real.log_div hA₁.ne' hA₂.ne', Real.log_div hB₁.ne' hB₂.ne']
    ring
  have htri : |K z₁ w - K z₂ w| ≤
      |Real.log (‖z₁ - w‖ / ‖z₂ - w‖)| +
        |Real.log (‖1 - z₁ * starRingEnd ℂ w‖ / ‖1 - z₂ * starRingEnd ℂ w‖)| := by
    rw [hdiff]
    simpa only [Real.norm_eq_abs] using norm_sub_le
      (Real.log (‖z₁ - w‖ / ‖z₂ - w‖))
      (Real.log (‖1 - z₁ * starRingEnd ℂ w‖ / ‖1 - z₂ * starRingEnd ℂ w‖))
  have hA_diff : |‖z₁ - w‖ - ‖z₂ - w‖| ≤ ‖z₁ - z₂‖ := by
    calc |‖z₁ - w‖ - ‖z₂ - w‖| ≤ ‖(z₁ - w) - (z₂ - w)‖ := abs_norm_sub_norm_le_norm_sub _ _
      _ = ‖z₁ - z₂‖ := by congr 1; ring
  have hB_diff : |‖1 - z₁ * starRingEnd ℂ w‖ - ‖1 - z₂ * starRingEnd ℂ w‖| ≤ ‖z₁ - z₂‖ := by
    simp only [U, Metric.mem_ball, dist_zero_right] at hw
    calc |‖1 - z₁ * starRingEnd ℂ w‖ - ‖1 - z₂ * starRingEnd ℂ w‖|
        ≤ ‖(1 - z₁ * starRingEnd ℂ w) - (1 - z₂ * starRingEnd ℂ w)‖ :=
          abs_norm_sub_norm_le_norm_sub _ _
      _ = ‖-(z₁ - z₂) * starRingEnd ℂ w‖ := by congr 1; ring
      _ = ‖z₁ - z₂‖ * ‖w‖ := by rw [norm_mul, norm_neg, Complex.norm_conj]
      _ ≤ ‖z₁ - z₂‖ * 1 := mul_le_mul_of_nonneg_left hw.le (norm_nonneg _)
      _ = ‖z₁ - z₂‖ := mul_one _
  have hlogA := abs_log_div_le hA₁ hA₂ (norm_nonneg (z₁ - z₂)) hA_diff
  have hlogB := abs_log_div_le hB₁ hB₂ (norm_nonneg (z₁ - z₂)) hB_diff
  unfold phi
  linarith

lemma add_two_cube_le (n : ℕ) : (n + 2) ^ 3 ≤ 64 * 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases n with _ | _ | k
    · norm_num
    · norm_num
    · have hstep : (k + 2 + 1 + 2) ^ 3 ≤ 2 * (k + 2 + 2) ^ 3 := by
        have hEq : 2 * (k + 2 + 2) ^ 3 =
            (k + 2 + 1 + 2) ^ 3 + (k ^ 3 + 9 * k ^ 2 + 21 * k + 3) := by ring
        rw [hEq]
        exact Nat.le_add_right _ _
      calc (k + 2 + 1 + 2) ^ 3
          ≤ 2 * (k + 2 + 2) ^ 3 := hstep
        _ ≤ 2 * (64 * 2 ^ (k + 2)) := Nat.mul_le_mul_left 2 ih
        _ = 64 * 2 ^ (k + 2 + 1) := by ring

lemma exists_pow_two_le_lt {r : ℝ} (hr : 1 ≤ r) :
    ∃ n : ℕ, (2 : ℝ) ^ n ≤ r ∧ r < (2 : ℝ) ^ (n + 1) := by
  have hm_pos : 0 < ⌊r⌋₊ := Nat.floor_pos.mpr hr
  have hm_ne : ⌊r⌋₊ ≠ 0 := Nat.ne_of_gt hm_pos
  refine ⟨Nat.log 2 ⌊r⌋₊, ?_, ?_⟩
  · have h1 : 2 ^ Nat.log 2 ⌊r⌋₊ ≤ ⌊r⌋₊ :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) hm_ne).mp le_rfl
    have h1r : (2 : ℝ) ^ Nat.log 2 ⌊r⌋₊ ≤ (⌊r⌋₊ : ℝ) := by exact_mod_cast h1
    exact h1r.trans (Nat.floor_le (by linarith))
  · have h2 : ⌊r⌋₊ < 2 ^ (Nat.log 2 ⌊r⌋₊ + 1) :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hm_ne).mp (Nat.lt_succ_self _)
    have h2' : ⌊r⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊r⌋₊ + 1) := h2
    have h2r : (⌊r⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.log 2 ⌊r⌋₊ + 1) := by exact_mod_cast h2'
    exact (Nat.lt_floor_add_one r).trans_le h2r

lemma univ_subset_annuli :
    (univ : Set ℂ) ⊆ ({0} : Set ℂ) ∪ (⋃ n : ℕ, outerAnn n) ∪ (⋃ n : ℕ, innerAnn n) := by
  intro ζ _
  by_cases h0 : ζ = 0
  · left; left; exact mem_singleton_iff.mpr h0
  · have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr h0
    by_cases h1 : 1 ≤ ‖ζ‖
    · left; right
      obtain ⟨n, hn1, hn2⟩ := exists_pow_two_le_lt h1
      exact mem_iUnion.mpr ⟨n, hn1, hn2⟩
    · right
      push_neg at h1
      have hinv : 1 ≤ ‖ζ‖⁻¹ := by
        have := mul_le_mul_of_nonneg_right h1.le (inv_nonneg.mpr hpos.le)
        rwa [mul_inv_cancel₀ hpos.ne', one_mul] at this
      obtain ⟨n, hn1, hn2⟩ := exists_pow_two_le_lt hinv
      refine mem_iUnion.mpr ⟨n, ?_, ?_⟩
      · have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
        have h1' : 1 < (2 : ℝ) ^ (n + 1) * ‖ζ‖ := by
          have := mul_lt_mul_of_pos_right hn2 hpos
          rwa [inv_mul_cancel₀ hpos.ne'] at this
        have h2' := mul_lt_mul_of_pos_left h1' (inv_pos.mpr hpow_pos)
        rw [mul_one, ← mul_assoc, inv_mul_cancel₀ hpow_pos.ne', one_mul, ← inv_pow] at h2'
        exact h2'
      · have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have h1' : (2 : ℝ) ^ n * ‖ζ‖ ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hn1 hpos.le
          rwa [inv_mul_cancel₀ hpos.ne'] at this
        have h2' := mul_le_mul_of_nonneg_left h1' (inv_nonneg.mpr hpow_pos.le)
        rw [mul_one, ← mul_assoc, inv_mul_cancel₀ hpow_pos.ne', one_mul, ← inv_pow] at h2'
        exact h2'

lemma lintegral_outerAnn_le (n : ℕ) :
    ∫⁻ ζ in outerAnn n, ENNReal.ofReal ((phi 1 ζ) ^ 3) ≤
      ENNReal.ofReal (4 * Real.pi) * (2⁻¹ : ℝ≥0∞) ^ n := by
  have hpt : ∀ ζ ∈ outerAnn n,
      ENNReal.ofReal ((phi 1 ζ) ^ 3) ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ 3) := by
    intro ζ hζ
    apply ENNReal.ofReal_le_ofReal
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hζ_pos : 0 < ‖ζ‖ := lt_of_lt_of_le h2n_pos hζ.1
    have hphi_le : phi 1 ζ ≤ (2 : ℝ)⁻¹ ^ n := by
      unfold phi
      have hlog := Real.log_le_sub_one_of_pos
        (by linarith [div_pos zero_lt_one hζ_pos] : 0 < 1 + 1 / ‖ζ‖)
      have hdiv : 1 / ‖ζ‖ ≤ (2 : ℝ)⁻¹ ^ n := by
        rw [one_div, inv_pow]
        have h1' : (2 : ℝ) ^ n * ‖ζ‖⁻¹ ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hζ.1 (inv_nonneg.mpr hζ_pos.le)
          rwa [mul_inv_cancel₀ hζ_pos.ne'] at this
        have h2' := mul_le_mul_of_nonneg_left h1' (inv_nonneg.mpr h2n_pos.le)
        rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ h2n_pos.ne', one_mul] at h2'
      linarith
    exact cube_le_cube (phi_nonneg zero_le_one ζ) hphi_le
  have hsub : outerAnn n ⊆ Metric.ball (0 : ℂ) ((2 : ℝ) ^ (n + 1)) := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right]
    exact hζ.2
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hmul : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
  have hreal :
      (((2 : ℝ)⁻¹ ^ n) ^ 3) * ((((2 : ℝ) ^ (n + 1)) ^ 2) * Real.pi) =
        (4 * Real.pi) * (2 : ℝ)⁻¹ ^ n := by
    rw [pow_succ]
    calc (((2 : ℝ)⁻¹ ^ n) ^ 3) * ((((2 : ℝ) ^ n * 2) ^ 2) * Real.pi)
        = (4 * Real.pi) * ((2 : ℝ)⁻¹ ^ n * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n) ^ 2) := by ring
      _ = (4 * Real.pi) * (2 : ℝ)⁻¹ ^ n := by rw [hmul]; ring
  have hhalf : ENNReal.ofReal ((2 : ℝ)⁻¹) = (2⁻¹ : ℝ≥0∞) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat 2]
  calc ∫⁻ ζ in outerAnn n, ENNReal.ofReal ((phi 1 ζ) ^ 3)
      ≤ ∫⁻ _ in outerAnn n, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ 3) :=
        setLIntegral_mono measurable_const hpt
    _ = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ 3) * volume (outerAnn n) :=
        setLIntegral_const (outerAnn n) _
    _ ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ 3) *
          volume (Metric.ball (0 : ℂ) ((2 : ℝ) ^ (n + 1))) :=
        mul_le_mul' le_rfl (measure_mono hsub)
    _ = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ 3) *
          (ENNReal.ofReal (((2 : ℝ) ^ (n + 1)) ^ 2) * ENNReal.ofReal Real.pi) := by
        rw [Complex.volume_ball,
          ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1)) 2,
          coe_nnreal_pi]
    _ = ENNReal.ofReal ((((2 : ℝ)⁻¹ ^ n) ^ 3) * ((((2 : ℝ) ^ (n + 1)) ^ 2) * Real.pi)) := by
        rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (n + 1)) ^ 2),
          ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((2 : ℝ)⁻¹ ^ n) ^ 3)]
    _ = ENNReal.ofReal ((4 * Real.pi) * (2 : ℝ)⁻¹ ^ n) := by rw [hreal]
    _ = ENNReal.ofReal (4 * Real.pi) * (2⁻¹ : ℝ≥0∞) ^ n := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹) n, hhalf]

lemma lintegral_innerAnn_le (n : ℕ) :
    ∫⁻ ζ in innerAnn n, ENNReal.ofReal ((phi 1 ζ) ^ 3) ≤
      ENNReal.ofReal (64 * (Real.log 2) ^ 3 * Real.pi) * (2⁻¹ : ℝ≥0∞) ^ n := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hpt : ∀ ζ ∈ innerAnn n,
      ENNReal.ofReal ((phi 1 ζ) ^ 3) ≤
        ENNReal.ofReal (64 * (2 : ℝ) ^ n * (Real.log 2) ^ 3) := by
    intro ζ hζ
    apply ENNReal.ofReal_le_ofReal
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
    have hζ_pos : 0 < ‖ζ‖ := lt_trans hinv_pos hζ.1
    have hdiv_le : 1 / ‖ζ‖ ≤ (2 : ℝ) ^ (n + 1) := by
      have h1' : 1 < (2 : ℝ) ^ (n + 1) * ‖ζ‖ := by
        have := mul_lt_mul_of_pos_left hζ.1 hpow_pos
        rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow] at this
        exact this
      have h2' := mul_le_mul_of_nonneg_right h1'.le (inv_nonneg.mpr hζ_pos.le)
      rw [one_mul, mul_assoc, mul_inv_cancel₀ hζ_pos.ne', mul_one] at h2'
      rwa [one_div]
    have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      have : (1 : ℕ) ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by decide)
      exact_mod_cast this
    have hphi_le : phi 1 ζ ≤ ((n + 2 : ℕ) : ℝ) * Real.log 2 := by
      unfold phi
      have harg : 1 + 1 / ‖ζ‖ ≤ (2 : ℝ) ^ (n + 2) := by
        have : (2 : ℝ) ^ (n + 2) = (2 : ℝ) ^ (n + 1) + (2 : ℝ) ^ (n + 1) := by
          rw [pow_succ]; ring
        linarith
      calc Real.log (1 + 1 / ‖ζ‖)
          ≤ Real.log ((2 : ℝ) ^ (n + 2)) :=
            Real.log_le_log (by linarith [div_pos zero_lt_one hζ_pos]) harg
        _ = ((n + 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (n + 2)
    have hcube_nat : (((n + 2 : ℕ) : ℝ)) ^ 3 ≤ 64 * (2 : ℝ) ^ n := by
      exact_mod_cast add_two_cube_le n
    calc (phi 1 ζ) ^ 3
        ≤ (((n + 2 : ℕ) : ℝ) * Real.log 2) ^ 3 :=
          cube_le_cube (phi_nonneg zero_le_one ζ) hphi_le
      _ = (((n + 2 : ℕ) : ℝ)) ^ 3 * (Real.log 2) ^ 3 := by ring
      _ ≤ (64 * (2 : ℝ) ^ n) * (Real.log 2) ^ 3 :=
          mul_le_mul_of_nonneg_right hcube_nat (by positivity)
  have hsub : innerAnn n ⊆ Metric.closedBall (0 : ℂ) ((2 : ℝ)⁻¹ ^ n) := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hζ.2
  have hmul : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
  have hreal :
      (64 * (2 : ℝ) ^ n * (Real.log 2) ^ 3) * ((((2 : ℝ)⁻¹ ^ n) ^ 2) * Real.pi) =
        (64 * (Real.log 2) ^ 3 * Real.pi) * (2 : ℝ)⁻¹ ^ n := by
    calc (64 * (2 : ℝ) ^ n * (Real.log 2) ^ 3) * ((((2 : ℝ)⁻¹ ^ n) ^ 2) * Real.pi)
        = (64 * (Real.log 2) ^ 3 * Real.pi) *
            (((2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n) * (2 : ℝ)⁻¹ ^ n) := by ring
      _ = (64 * (Real.log 2) ^ 3 * Real.pi) * (2 : ℝ)⁻¹ ^ n := by rw [hmul]; ring
  have hhalf : ENNReal.ofReal ((2 : ℝ)⁻¹) = (2⁻¹ : ℝ≥0∞) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat 2]
  calc ∫⁻ ζ in innerAnn n, ENNReal.ofReal ((phi 1 ζ) ^ 3)
      ≤ ∫⁻ _ in innerAnn n, ENNReal.ofReal (64 * (2 : ℝ) ^ n * (Real.log 2) ^ 3) :=
        setLIntegral_mono measurable_const hpt
    _ = ENNReal.ofReal (64 * (2 : ℝ) ^ n * (Real.log 2) ^ 3) * volume (innerAnn n) :=
        setLIntegral_const (innerAnn n) _
    _ ≤ ENNReal.ofReal (64 * (2 : ℝ) ^ n * (Real.log 2) ^ 3) *
          volume (Metric.closedBall (0 : ℂ) ((2 : ℝ)⁻¹ ^ n)) :=
        mul_le_mul' le_rfl (measure_mono hsub)
    _ = ENNReal.ofReal (64 * (2 : ℝ) ^ n * (Real.log 2) ^ 3) *
          (ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ 2) * ENNReal.ofReal Real.pi) := by
        rw [Complex.volume_closedBall,
          ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n) 2, coe_nnreal_pi]
    _ = ENNReal.ofReal ((64 * (2 : ℝ) ^ n * (Real.log 2) ^ 3) *
          ((((2 : ℝ)⁻¹ ^ n) ^ 2) * Real.pi)) := by
        rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((2 : ℝ)⁻¹ ^ n) ^ 2),
          ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 64 * (2 : ℝ) ^ n * (Real.log 2) ^ 3)]
    _ = ENNReal.ofReal ((64 * (Real.log 2) ^ 3 * Real.pi) * (2 : ℝ)⁻¹ ^ n) := by rw [hreal]
    _ = ENNReal.ofReal (64 * (Real.log 2) ^ 3 * Real.pi) * (2⁻¹ : ℝ≥0∞) ^ n := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹) n, hhalf]

lemma C_phi_lt_top : C_phi < ⊤ := by
  have houter : (∑' n : ℕ, ∫⁻ ζ in outerAnn n, ENNReal.ofReal ((phi 1 ζ) ^ 3)) < ⊤ := by
    calc (∑' n : ℕ, ∫⁻ ζ in outerAnn n, ENNReal.ofReal ((phi 1 ζ) ^ 3))
        ≤ ∑' n : ℕ, ENNReal.ofReal (4 * Real.pi) * (2⁻¹ : ℝ≥0∞) ^ n :=
          ENNReal.tsum_le_tsum lintegral_outerAnn_le
      _ = ENNReal.ofReal (4 * Real.pi) * ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (4 * Real.pi) * 2 := by rw [ENNReal.tsum_geometric_two]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofNat_lt_top
  have hinner : (∑' n : ℕ, ∫⁻ ζ in innerAnn n, ENNReal.ofReal ((phi 1 ζ) ^ 3)) < ⊤ := by
    calc (∑' n : ℕ, ∫⁻ ζ in innerAnn n, ENNReal.ofReal ((phi 1 ζ) ^ 3))
        ≤ ∑' n : ℕ, ENNReal.ofReal (64 * (Real.log 2) ^ 3 * Real.pi) * (2⁻¹ : ℝ≥0∞) ^ n :=
          ENNReal.tsum_le_tsum lintegral_innerAnn_le
      _ = ENNReal.ofReal (64 * (Real.log 2) ^ 3 * Real.pi) * ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (64 * (Real.log 2) ^ 3 * Real.pi) * 2 := by
          rw [ENNReal.tsum_geometric_two]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofNat_lt_top
  have hzero : ∫⁻ ζ in ({0} : Set ℂ), ENNReal.ofReal ((phi 1 ζ) ^ 3) = 0 :=
    setLIntegral_measure_zero ({0} : Set ℂ) _ (measure_singleton (0 : ℂ))
  have hle : C_phi ≤
      (∫⁻ ζ in ({0} : Set ℂ), ENNReal.ofReal ((phi 1 ζ) ^ 3)) +
        (∑' n : ℕ, ∫⁻ ζ in outerAnn n, ENNReal.ofReal ((phi 1 ζ) ^ 3)) +
        (∑' n : ℕ, ∫⁻ ζ in innerAnn n, ENNReal.ofReal ((phi 1 ζ) ^ 3)) := by
    calc C_phi
        = ∫⁻ ζ in (univ : Set ℂ), ENNReal.ofReal ((phi 1 ζ) ^ 3) := (setLIntegral_univ _).symm
      _ ≤ ∫⁻ ζ in ({0} : Set ℂ) ∪ (⋃ n : ℕ, outerAnn n) ∪ (⋃ n : ℕ, innerAnn n),
            ENNReal.ofReal ((phi 1 ζ) ^ 3) := lintegral_mono_set univ_subset_annuli
      _ ≤ (∫⁻ ζ in ({0} : Set ℂ) ∪ (⋃ n : ℕ, outerAnn n), ENNReal.ofReal ((phi 1 ζ) ^ 3)) +
            ∫⁻ ζ in (⋃ n : ℕ, innerAnn n), ENNReal.ofReal ((phi 1 ζ) ^ 3) :=
          lintegral_union_le _ _ _
      _ ≤ ((∫⁻ ζ in ({0} : Set ℂ), ENNReal.ofReal ((phi 1 ζ) ^ 3)) +
            ∫⁻ ζ in (⋃ n : ℕ, outerAnn n), ENNReal.ofReal ((phi 1 ζ) ^ 3)) +
            ∫⁻ ζ in (⋃ n : ℕ, innerAnn n), ENNReal.ofReal ((phi 1 ζ) ^ 3) :=
          add_le_add (lintegral_union_le _ _ _) le_rfl
      _ ≤ (∫⁻ ζ in ({0} : Set ℂ), ENNReal.ofReal ((phi 1 ζ) ^ 3)) +
            (∑' n : ℕ, ∫⁻ ζ in outerAnn n, ENNReal.ofReal ((phi 1 ζ) ^ 3)) +
            (∑' n : ℕ, ∫⁻ ζ in innerAnn n, ENNReal.ofReal ((phi 1 ζ) ^ 3)) :=
          add_le_add (add_le_add le_rfl (lintegral_iUnion_le _ _)) (lintegral_iUnion_le _ _)
  refine lt_of_le_of_lt hle ?_
  rw [hzero, zero_add]
  exact ENNReal.add_lt_top.mpr ⟨houter, hinner⟩

lemma lintegral_phi_pow_three {d : ℝ} (hd : 0 < d) :
    ∫⁻ ζ : ℂ, ENNReal.ofReal ((phi d ζ) ^ 3) = ENNReal.ofReal (d ^ 2) * C_phi := by
  have hphi_scale : ∀ ζ : ℂ, phi d ζ = phi 1 (d⁻¹ • ζ) := by
    intro ζ
    unfold phi
    congr 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hd.le),
      div_mul_eq_div_div, one_div (d⁻¹), inv_inv]
  have hmeas : Measurable (fun ζ : ℂ => ENNReal.ofReal ((phi 1 ζ) ^ 3)) :=
    ((measurable_phi 1).pow_const 3).ennreal_ofReal
  calc ∫⁻ ζ : ℂ, ENNReal.ofReal ((phi d ζ) ^ 3)
      = ∫⁻ ζ : ℂ, ENNReal.ofReal ((phi 1 (d⁻¹ • ζ)) ^ 3) := by
        simp_rw [hphi_scale]
    _ = ∫⁻ ζ : ℂ, ENNReal.ofReal ((phi 1 ζ) ^ 3) ∂(Measure.map (d⁻¹ • ·) (volume : Measure ℂ)) :=
        (lintegral_map hmeas (measurable_const_smul d⁻¹)).symm
    _ = ∫⁻ ζ : ℂ, ENNReal.ofReal ((phi 1 ζ) ^ 3) ∂
          (ENNReal.ofReal |((d⁻¹) ^ Module.finrank ℝ ℂ)⁻¹| • (volume : Measure ℂ)) := by
        rw [Measure.map_addHaar_smul (volume : Measure ℂ) (inv_ne_zero hd.ne')]
    _ = ENNReal.ofReal |((d⁻¹) ^ Module.finrank ℝ ℂ)⁻¹| * C_phi := by
        rw [lintegral_smul_measure, smul_eq_mul, C_phi]
    _ = ENNReal.ofReal (d ^ 2) * C_phi := by
        rw [Complex.finrank_real_complex, inv_pow, inv_inv, abs_of_nonneg (sq_nonneg d)]

lemma lintegral_phi_sub_le (z : ℂ) {d : ℝ} (hd : 0 < d) :
    ∫⁻ w in U, ENNReal.ofReal ((phi d (z - w)) ^ 3) ≤ ENNReal.ofReal (d ^ 2) * C_phi := by
  calc ∫⁻ w in U, ENNReal.ofReal ((phi d (z - w)) ^ 3)
      ≤ ∫⁻ w : ℂ, ENNReal.ofReal ((phi d (z - w)) ^ 3) :=
        setLIntegral_le_lintegral U _
    _ = ∫⁻ w : ℂ, ENNReal.ofReal ((phi d w) ^ 3) :=
        lintegral_sub_left_eq_self (fun w : ℂ => ENNReal.ofReal ((phi d w) ^ 3)) z
    _ = ENNReal.ofReal (d ^ 2) * C_phi := lintegral_phi_pow_three hd

lemma lintegral_phi_one_sub_mul_conj_le (z : ℂ) {d : ℝ} (hd0 : 0 < d) (hd2 : d ≤ 2) :
    ∫⁻ w in U, ENNReal.ofReal ((phi d (1 - z * starRingEnd ℂ w)) ^ 3) ≤
      ENNReal.ofReal (d ^ 2) * (4 * C_phi + ENNReal.ofReal (16 * Real.pi)) := by
  by_cases hz_half : ‖z‖ ≤ 1 / 2
  · have hpt : ∀ w ∈ U,
        ENNReal.ofReal ((phi d (1 - z * starRingEnd ℂ w)) ^ 3) ≤
          ENNReal.ofReal (16 * d ^ 2) := by
      intro w hw
      apply ENNReal.ofReal_le_ofReal
      simp only [U, Metric.mem_ball, dist_zero_right] at hw
      have hzw_le : ‖z * starRingEnd ℂ w‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_conj]
        calc ‖z‖ * ‖w‖ ≤ (1 / 2) * 1 :=
              mul_le_mul hz_half hw.le (norm_nonneg w) (by norm_num)
          _ = 1 / 2 := mul_one _
      have hden_ge : (1 : ℝ) / 2 ≤ ‖1 - z * starRingEnd ℂ w‖ := by
        have htri := norm_add_le (1 - z * starRingEnd ℂ w) (z * starRingEnd ℂ w)
        rw [sub_add_cancel, norm_one] at htri
        linarith
      have hden_pos : 0 < ‖1 - z * starRingEnd ℂ w‖ := by linarith
      have hdiv_le : d / ‖1 - z * starRingEnd ℂ w‖ ≤ 2 * d := by
        rw [div_le_iff₀ hden_pos]
        have := mul_le_mul_of_nonneg_left hden_ge (by linarith : (0 : ℝ) ≤ 2 * d)
        linarith
      have hphi_le : phi d (1 - z * starRingEnd ℂ w) ≤ 2 * d := by
        unfold phi
        have hlog := Real.log_le_sub_one_of_pos
          (by linarith [div_nonneg hd0.le hden_pos.le] : 0 < 1 + d / ‖1 - z * starRingEnd ℂ w‖)
        linarith
      have h2d : 0 ≤ 2 - d := sub_nonneg.mpr hd2
      have hcube_le : (2 * d) ^ 3 ≤ 16 * d ^ 2 := by
        have h1 : 16 * d ^ 2 - (2 * d) ^ 3 = 8 * d ^ 2 * (2 - d) := by ring
        have h2 : 0 ≤ 8 * d ^ 2 * (2 - d) := by positivity
        linarith
      exact (cube_le_cube (phi_nonneg hd0.le _) hphi_le).trans hcube_le
    calc ∫⁻ w in U, ENNReal.ofReal ((phi d (1 - z * starRingEnd ℂ w)) ^ 3)
        ≤ ∫⁻ _ in U, ENNReal.ofReal (16 * d ^ 2) := setLIntegral_mono measurable_const hpt
      _ = ENNReal.ofReal (16 * d ^ 2) * volume U := setLIntegral_const U _
      _ = ENNReal.ofReal (16 * d ^ 2) * ENNReal.ofReal Real.pi := by rw [volume_U]
      _ = ENNReal.ofReal (d ^ 2 * (16 * Real.pi)) := by
          rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 16 * d ^ 2)]
          congr 1; ring
      _ = ENNReal.ofReal (d ^ 2) * ENNReal.ofReal (16 * Real.pi) :=
          ENNReal.ofReal_mul (sq_nonneg d)
      _ ≤ ENNReal.ofReal (d ^ 2) * (4 * C_phi + ENNReal.ofReal (16 * Real.pi)) :=
          mul_le_mul' le_rfl le_add_self
  · push_neg at hz_half
    have hznorm_pos : 0 < ‖z‖ := by linarith
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hznorm_pos
    have hphi_eq : ∀ w : ℂ,
        phi d (1 - z * starRingEnd ℂ w) = phi (d / ‖z‖) (z⁻¹ - starRingEnd ℂ w) := by
      intro w
      unfold phi
      have hfac : 1 - z * starRingEnd ℂ w = z * (z⁻¹ - starRingEnd ℂ w) := by
        rw [mul_sub, mul_inv_cancel₀ hz_ne]
      rw [hfac, norm_mul, div_mul_eq_div_div]
    have hmeas : Measurable (fun w : ℂ => ENNReal.ofReal ((phi (d / ‖z‖) (z⁻¹ - w)) ^ 3)) :=
      (((measurable_phi (d / ‖z‖)).comp
        (continuous_const.sub continuous_id).measurable).pow_const 3).ennreal_ofReal
    have hsq_le : (d / ‖z‖) ^ 2 ≤ 4 * d ^ 2 := by
      rw [div_pow, div_le_iff₀ (pow_pos hznorm_pos 2)]
      have hzsub : 0 ≤ ‖z‖ - 1 / 2 := by linarith
      have hzadd : 0 ≤ ‖z‖ + 1 / 2 := by linarith
      have hq : (1 : ℝ) / 4 ≤ ‖z‖ ^ 2 := by
        have h1 : ‖z‖ ^ 2 - 1 / 4 = (‖z‖ - 1 / 2) * (‖z‖ + 1 / 2) := by ring
        have h2 : 0 ≤ (‖z‖ - 1 / 2) * (‖z‖ + 1 / 2) := mul_nonneg hzsub hzadd
        linarith
      have h3 := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 4 * d ^ 2)
      linarith
    have hfour : ENNReal.ofReal (4 : ℝ) = (4 : ℝ≥0∞) := ENNReal.ofReal_ofNat 4
    calc ∫⁻ w in U, ENNReal.ofReal ((phi d (1 - z * starRingEnd ℂ w)) ^ 3)
        ≤ ∫⁻ w : ℂ, ENNReal.ofReal ((phi d (1 - z * starRingEnd ℂ w)) ^ 3) :=
          setLIntegral_le_lintegral U _
      _ = ∫⁻ w : ℂ, ENNReal.ofReal ((phi (d / ‖z‖) (z⁻¹ - Complex.conjLIE w)) ^ 3) := by
          simp_rw [Complex.conjLIE_apply, hphi_eq]
      _ = ∫⁻ w : ℂ, ENNReal.ofReal ((phi (d / ‖z‖) (z⁻¹ - w)) ^ 3) :=
          Complex.conjLIE.measurePreserving.lintegral_comp hmeas
      _ = ∫⁻ w : ℂ, ENNReal.ofReal ((phi (d / ‖z‖) w) ^ 3) :=
          lintegral_sub_left_eq_self (fun w : ℂ => ENNReal.ofReal ((phi (d / ‖z‖) w) ^ 3)) z⁻¹
      _ = ENNReal.ofReal ((d / ‖z‖) ^ 2) * C_phi :=
          lintegral_phi_pow_three (div_pos hd0 hznorm_pos)
      _ ≤ ENNReal.ofReal (4 * d ^ 2) * C_phi :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hsq_le) le_rfl
      _ = ENNReal.ofReal (d ^ 2) * (4 * C_phi) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), hfour]
          ring
      _ ≤ ENNReal.ofReal (d ^ 2) * (4 * C_phi + ENNReal.ofReal (16 * Real.pi)) :=
          mul_le_mul' le_rfl le_self_add

lemma holder_3_2_3 : Real.HolderConjugate ((3 : ℝ) / 2) 3 := by
  rw [Real.holderConjugate_iff]
  constructor <;> norm_num

lemma three_div_two_ennreal_ne_zero : (3 / 2 : ℝ≥0∞) ≠ 0 :=
  ENNReal.div_ne_zero.mpr ⟨by simp, ENNReal.ofNat_ne_top⟩

lemma three_div_two_ennreal_ne_top : (3 / 2 : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.div_ne_top ENNReal.ofNat_ne_top (by simp)

lemma three_div_two_ennreal_toReal : ((3 / 2 : ℝ≥0∞)).toReal = (3 : ℝ) / 2 := by
  simp

lemma lintegral_enorm_mul_le {g h : ℂ → ℝ}
    (hg : MemLp g (3 / 2 : ℝ≥0∞) (volume.restrict U)) (hh : Measurable h) :
    ∫⁻ w in U, ‖h w * g w‖ₑ ≤
      eLpNorm g (3 / 2 : ℝ≥0∞) (volume.restrict U) *
        (∫⁻ w in U, ‖h w‖ₑ ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) := by
  have hmul_eq : ∀ w : ℂ, ‖h w * g w‖ₑ = ((fun w => ‖g w‖ₑ) * (fun w => ‖h w‖ₑ)) w := by
    intro w
    simp only [Pi.mul_apply, Real.enorm_eq_ofReal_abs, abs_mul]
    rw [ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
  have heLp : eLpNorm g (3 / 2 : ℝ≥0∞) (volume.restrict U) =
      (∫⁻ w in U, ‖g w‖ₑ ^ ((3 : ℝ) / 2)) ^ (1 / ((3 : ℝ) / 2)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal three_div_two_ennreal_ne_zero
      three_div_two_ennreal_ne_top, three_div_two_ennreal_toReal]
  rw [heLp]
  simp_rw [hmul_eq]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict U) holder_3_2_3
    hg.1.enorm hh.aestronglyMeasurable.enorm

lemma lintegral_K_pow_three_lt_top {z : ℂ} (hz : z ∈ U) :
    ∫⁻ w in U, ‖K z w‖ₑ ^ (3 : ℝ) < ⊤ := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmeas1 : Measurable (fun _ : ℂ => ENNReal.ofReal ((2 * Real.log 2) ^ 3)) := measurable_const
  have hmeas2 : Measurable (fun w : ℂ => ENNReal.ofReal ((phi 1 (z - w)) ^ 3)) :=
    (((measurable_phi 1).comp
      (continuous_const.sub continuous_id).measurable).pow_const 3).ennreal_ofReal
  have hmeas3 : Measurable (fun w : ℂ => ENNReal.ofReal ((phi 1 (1 - z * starRingEnd ℂ w)) ^ 3)) :=
    (((measurable_phi 1).comp
      (continuous_const.sub (continuous_const.mul Complex.continuous_conj)).measurable).pow_const
      3).ennreal_ofReal
  have hle : ∫⁻ w in U, ‖K z w‖ₑ ^ (3 : ℝ) ≤
      16 * ((∫⁻ _ in U, ENNReal.ofReal ((2 * Real.log 2) ^ 3)) +
        (∫⁻ w in U, ENNReal.ofReal ((phi 1 (z - w)) ^ 3)) +
        ∫⁻ w in U, ENNReal.ofReal ((phi 1 (1 - z * starRingEnd ℂ w)) ^ 3)) := by
    have h16 : (16 : ℝ≥0∞) = ENNReal.ofReal 16 := (ENNReal.ofReal_ofNat 16).symm
    calc ∫⁻ w in U, ‖K z w‖ₑ ^ (3 : ℝ)
        ≤ ∫⁻ w in U, (16 : ℝ≥0∞) *
            (ENNReal.ofReal ((2 * Real.log 2) ^ 3) +
              ENNReal.ofReal ((phi 1 (z - w)) ^ 3) +
              ENNReal.ofReal ((phi 1 (1 - z * starRingEnd ℂ w)) ^ 3)) := by
          refine setLIntegral_mono_ae' measurableSet_ball ?_
          filter_upwards [ae_ne_volume z] with w hwz hwU
          have hp1 : 0 ≤ (2 * Real.log 2) ^ 3 := by positivity
          have hp2 : 0 ≤ (phi 1 (z - w)) ^ 3 := pow_nonneg (phi_nonneg zero_le_one _) 3
          have hp3 : 0 ≤ (phi 1 (1 - z * starRingEnd ℂ w)) ^ 3 :=
            pow_nonneg (phi_nonneg zero_le_one _) 3
          rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (abs_nonneg _),
            h16, ← ENNReal.ofReal_add hp1 hp2, ← ENNReal.ofReal_add (add_nonneg hp1 hp2) hp3,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
          apply ENNReal.ofReal_le_ofReal
          calc |K z w| ^ 3
              ≤ (2 * Real.log 2 + phi 1 (z - w) + phi 1 (1 - z * starRingEnd ℂ w)) ^ 3 :=
                cube_le_cube (abs_nonneg _) (abs_K_le hz hwU hwz)
            _ ≤ 16 * ((2 * Real.log 2) ^ 3 + (phi 1 (z - w)) ^ 3 +
                  (phi 1 (1 - z * starRingEnd ℂ w)) ^ 3) :=
                add_three_cube_le (by positivity) (phi_nonneg zero_le_one _)
                  (phi_nonneg zero_le_one _)
      _ = 16 * ∫⁻ w in U, (ENNReal.ofReal ((2 * Real.log 2) ^ 3) +
            ENNReal.ofReal ((phi 1 (z - w)) ^ 3) +
            ENNReal.ofReal ((phi 1 (1 - z * starRingEnd ℂ w)) ^ 3)) :=
          lintegral_const_mul 16 ((hmeas1.fun_add hmeas2).fun_add hmeas3)
      _ = 16 * ((∫⁻ _ in U, ENNReal.ofReal ((2 * Real.log 2) ^ 3)) +
            (∫⁻ w in U, ENNReal.ofReal ((phi 1 (z - w)) ^ 3)) +
            ∫⁻ w in U, ENNReal.ofReal ((phi 1 (1 - z * starRingEnd ℂ w)) ^ 3)) := by
          rw [lintegral_add_left (hmeas1.fun_add hmeas2), lintegral_add_left hmeas1]
  refine lt_of_le_of_lt hle ?_
  have ht1 : ∫⁻ _ in U, ENNReal.ofReal ((2 * Real.log 2) ^ 3) < ⊤ := by
    rw [setLIntegral_const, volume_U]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have ht2 : ∫⁻ w in U, ENNReal.ofReal ((phi 1 (z - w)) ^ 3) < ⊤ :=
    lt_of_le_of_lt (lintegral_phi_sub_le z zero_lt_one)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top C_phi_lt_top)
  have ht3 : ∫⁻ w in U, ENNReal.ofReal ((phi 1 (1 - z * starRingEnd ℂ w)) ^ 3) < ⊤ :=
    lt_of_le_of_lt (lintegral_phi_one_sub_mul_conj_le z zero_lt_one (by norm_num))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top C_phi_lt_top,
          ENNReal.ofReal_lt_top⟩))
  exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ht1, ht2⟩, ht3⟩)

lemma integrable_K_mul {g : ℂ → ℝ} (hg : MemLp g (3 / 2 : ℝ≥0∞) (volume.restrict U))
    {z : ℂ} (hz : z ∈ U) :
    Integrable (fun w : ℂ => K z w * g w) (volume.restrict U) := by
  refine ⟨(measurable_K z).aestronglyMeasurable.fun_mul hg.1, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt (lintegral_enorm_mul_le hg (measurable_K z)) ?_
  exact ENNReal.mul_lt_top hg.2
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lintegral_K_pow_three_lt_top hz).ne)

noncomputable def M_const : ℝ≥0∞ :=
  16 * (C_phi + C_phi + (4 * C_phi + ENNReal.ofReal (16 * Real.pi)) +
    (4 * C_phi + ENNReal.ofReal (16 * Real.pi)))

lemma M_const_lt_top : M_const < ⊤ := by
  have hterm : 4 * C_phi + ENNReal.ofReal (16 * Real.pi) < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top C_phi_lt_top,
      ENNReal.ofReal_lt_top⟩
  refine ENNReal.mul_lt_top ENNReal.ofNat_lt_top ?_
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨C_phi_lt_top, C_phi_lt_top⟩, hterm⟩, hterm⟩

lemma lintegral_K_sub_K_pow_three_le {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) (hne : z₁ ≠ z₂) :
    ∫⁻ w in U, ‖K z₁ w - K z₂ w‖ₑ ^ (3 : ℝ) ≤ ENNReal.ofReal (‖z₁ - z₂‖ ^ 2) * M_const := by
  set d : ℝ := ‖z₁ - z₂‖
  have hd0 : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hd2 : d ≤ 2 := by
    have hz₁' : ‖z₁‖ < 1 := by simpa [U, Metric.mem_ball, dist_zero_right] using hz₁
    have hz₂' : ‖z₂‖ < 1 := by simpa [U, Metric.mem_ball, dist_zero_right] using hz₂
    have := norm_sub_le z₁ z₂
    linarith
  let f₁ : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal ((phi d (z₁ - w)) ^ 3)
  let f₂ : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal ((phi d (z₂ - w)) ^ 3)
  let f₃ : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal ((phi d (1 - z₁ * starRingEnd ℂ w)) ^ 3)
  let f₄ : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal ((phi d (1 - z₂ * starRingEnd ℂ w)) ^ 3)
  have hm₁ : Measurable f₁ :=
    (((measurable_phi d).comp
      (continuous_const.sub continuous_id).measurable).pow_const 3).ennreal_ofReal
  have hm₂ : Measurable f₂ :=
    (((measurable_phi d).comp
      (continuous_const.sub continuous_id).measurable).pow_const 3).ennreal_ofReal
  have hm₃ : Measurable f₃ :=
    (((measurable_phi d).comp
      (continuous_const.sub (continuous_const.mul Complex.continuous_conj)).measurable).pow_const
      3).ennreal_ofReal
  have hm₄ : Measurable f₄ :=
    (((measurable_phi d).comp
      (continuous_const.sub (continuous_const.mul Complex.continuous_conj)).measurable).pow_const
      3).ennreal_ofReal
  calc ∫⁻ w in U, ‖K z₁ w - K z₂ w‖ₑ ^ (3 : ℝ)
      ≤ ∫⁻ w in U, (16 : ℝ≥0∞) * (f₁ w + f₂ w + f₃ w + f₄ w) := by
        refine setLIntegral_mono_ae' measurableSet_ball ?_
        filter_upwards [ae_ne_volume z₁, ae_ne_volume z₂] with w hw₁ hw₂ hwU
        have hp₁ : 0 ≤ (phi d (z₁ - w)) ^ 3 := pow_nonneg (phi_nonneg hd0.le _) 3
        have hp₂ : 0 ≤ (phi d (z₂ - w)) ^ 3 := pow_nonneg (phi_nonneg hd0.le _) 3
        have hp₃ : 0 ≤ (phi d (1 - z₁ * starRingEnd ℂ w)) ^ 3 := pow_nonneg (phi_nonneg hd0.le _) 3
        have hp₄ : 0 ≤ (phi d (1 - z₂ * starRingEnd ℂ w)) ^ 3 := pow_nonneg (phi_nonneg hd0.le _) 3
        have h16 : (16 : ℝ≥0∞) = ENNReal.ofReal 16 := (ENNReal.ofReal_ofNat 16).symm
        dsimp only [f₁, f₂, f₃, f₄]
        rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (abs_nonneg _),
          h16, ← ENNReal.ofReal_add hp₁ hp₂, ← ENNReal.ofReal_add (add_nonneg hp₁ hp₂) hp₃,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg hp₁ hp₂) hp₃) hp₄,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
        apply ENNReal.ofReal_le_ofReal
        calc |K z₁ w - K z₂ w| ^ 3
            ≤ (phi d (z₁ - w) + phi d (z₂ - w) +
                phi d (1 - z₁ * starRingEnd ℂ w) + phi d (1 - z₂ * starRingEnd ℂ w)) ^ 3 :=
              cube_le_cube (abs_nonneg _) (abs_K_sub_K_le hz₁ hz₂ hwU hw₁ hw₂)
          _ ≤ 16 * ((phi d (z₁ - w)) ^ 3 + (phi d (z₂ - w)) ^ 3 +
                (phi d (1 - z₁ * starRingEnd ℂ w)) ^ 3 +
                (phi d (1 - z₂ * starRingEnd ℂ w)) ^ 3) :=
              add_four_cube_le (phi_nonneg hd0.le _) (phi_nonneg hd0.le _)
                (phi_nonneg hd0.le _) (phi_nonneg hd0.le _)
    _ = 16 * ∫⁻ w in U, (f₁ w + f₂ w + f₃ w + f₄ w) :=
        lintegral_const_mul 16 (((hm₁.fun_add hm₂).fun_add hm₃).fun_add hm₄)
    _ = 16 * ((∫⁻ w in U, f₁ w) + (∫⁻ w in U, f₂ w) + (∫⁻ w in U, f₃ w) + (∫⁻ w in U, f₄ w)) := by
        rw [lintegral_add_left ((hm₁.fun_add hm₂).fun_add hm₃),
          lintegral_add_left (hm₁.fun_add hm₂), lintegral_add_left hm₁]
    _ ≤ 16 * (ENNReal.ofReal (d ^ 2) * C_phi + ENNReal.ofReal (d ^ 2) * C_phi +
          ENNReal.ofReal (d ^ 2) * (4 * C_phi + ENNReal.ofReal (16 * Real.pi)) +
          ENNReal.ofReal (d ^ 2) * (4 * C_phi + ENNReal.ofReal (16 * Real.pi))) := by
        refine mul_le_mul' le_rfl (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_)
        · exact lintegral_phi_sub_le z₁ hd0
        · exact lintegral_phi_sub_le z₂ hd0
        · exact lintegral_phi_one_sub_mul_conj_le z₁ hd0 hd2
        · exact lintegral_phi_one_sub_mul_conj_le z₂ hd0 hd2
    _ = ENNReal.ofReal (d ^ 2) * M_const := by
        unfold M_const
        ring

lemma main_proof :
    ∀ (g : ℂ → ℝ),
      MemLp g (3 / 2 : ℝ≥0∞) (volume.restrict U) →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ z₁ ∈ U, ∀ z₂ ∈ U,
          |OMA.S_mo_382918.greenPotential g z₁ - OMA.S_mo_382918.greenPotential g z₂| ≤
            C * ‖z₁ - z₂‖ ^ ((2 : ℝ) / 3) := by
  intro g hg
  let B : ℝ≥0∞ := eLpNorm g (3 / 2 : ℝ≥0∞) (volume.restrict U) * M_const ^ (1 / (3 : ℝ))
  have hB_ne_top : B ≠ ⊤ :=
    ENNReal.mul_ne_top hg.2.ne
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) M_const_lt_top.ne)
  refine ⟨(1 / Real.pi) * B.toReal,
    mul_nonneg (div_nonneg zero_le_one Real.pi_pos.le) ENNReal.toReal_nonneg, ?_⟩
  intro z₁ hz₁ z₂ hz₂
  by_cases hEq : z₁ = z₂
  · subst hEq
    simp only [sub_self, abs_zero, norm_zero]
    exact mul_nonneg
      (mul_nonneg (div_nonneg zero_le_one Real.pi_pos.le) ENNReal.toReal_nonneg)
      (Real.rpow_nonneg le_rfl _)
  · have hd0 : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
    have hint₁ : Integrable (fun w : ℂ => K z₁ w * g w) (volume.restrict U) :=
      integrable_K_mul hg hz₁
    have hint₂ : Integrable (fun w : ℂ => K z₂ w * g w) (volume.restrict U) :=
      integrable_K_mul hg hz₂
    have hdiff_eq :
        OMA.S_mo_382918.greenPotential g z₁ - OMA.S_mo_382918.greenPotential g z₂ =
          (1 / Real.pi) * ∫ w in U, (K z₁ w - K z₂ w) * g w := by
      unfold OMA.S_mo_382918.greenPotential OMA.S_mo_382918.unitDisk
      rw [← one_div]
      change (1 / Real.pi) * (∫ w in U, K z₁ w * g w) -
          (1 / Real.pi) * (∫ w in U, K z₂ w * g w) = _
      rw [← mul_sub, ← integral_sub hint₁ hint₂]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      ring
    have hK_rpow :
        (∫⁻ w in U, ‖K z₁ w - K z₂ w‖ₑ ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) ≤
          M_const ^ (1 / (3 : ℝ)) * ENNReal.ofReal (‖z₁ - z₂‖ ^ ((2 : ℝ) / 3)) := by
      have hpow_eq : (‖z₁ - z₂‖ ^ (2 : ℕ)) ^ (1 / (3 : ℝ)) = ‖z₁ - z₂‖ ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast ‖z₁ - z₂‖ 2, ← Real.rpow_mul hd0.le]
        congr 1
        norm_num
      calc (∫⁻ w in U, ‖K z₁ w - K z₂ w‖ₑ ^ (3 : ℝ)) ^ (1 / (3 : ℝ))
          ≤ (ENNReal.ofReal (‖z₁ - z₂‖ ^ 2) * M_const) ^ (1 / (3 : ℝ)) :=
            ENNReal.rpow_le_rpow (lintegral_K_sub_K_pow_three_le hz₁ hz₂ hEq) (by norm_num)
        _ = ENNReal.ofReal (‖z₁ - z₂‖ ^ 2) ^ (1 / (3 : ℝ)) * M_const ^ (1 / (3 : ℝ)) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        _ = M_const ^ (1 / (3 : ℝ)) * ENNReal.ofReal (‖z₁ - z₂‖ ^ ((2 : ℝ) / 3)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), hpow_eq, mul_comm]
    have hlint :
        ∫⁻ w in U, ‖(K z₁ w - K z₂ w) * g w‖ₑ ≤
          B * ENNReal.ofReal (‖z₁ - z₂‖ ^ ((2 : ℝ) / 3)) := by
      have hmeas_diff : Measurable (fun w : ℂ => K z₁ w - K z₂ w) :=
        (measurable_K z₁).fun_sub (measurable_K z₂)
      calc ∫⁻ w in U, ‖(K z₁ w - K z₂ w) * g w‖ₑ
          ≤ eLpNorm g (3 / 2 : ℝ≥0∞) (volume.restrict U) *
              (∫⁻ w in U, ‖K z₁ w - K z₂ w‖ₑ ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) :=
            lintegral_enorm_mul_le hg hmeas_diff
        _ ≤ eLpNorm g (3 / 2 : ℝ≥0∞) (volume.restrict U) *
              (M_const ^ (1 / (3 : ℝ)) * ENNReal.ofReal (‖z₁ - z₂‖ ^ ((2 : ℝ) / 3))) :=
            mul_le_mul' le_rfl hK_rpow
        _ = B * ENNReal.ofReal (‖z₁ - z₂‖ ^ ((2 : ℝ) / 3)) := by
            dsimp only [B]
            rw [mul_assoc]
    have hint_bound :
        |∫ w in U, (K z₁ w - K z₂ w) * g w| ≤ B.toReal * ‖z₁ - z₂‖ ^ ((2 : ℝ) / 3) := by
      have hnorm : |∫ w in U, (K z₁ w - K z₂ w) * g w| ≤
          (∫⁻ w in U, ‖(K z₁ w - K z₂ w) * g w‖ₑ).toReal := by
        simpa only [Real.norm_eq_abs, Real.enorm_eq_ofReal_abs] using
          norm_integral_le_lintegral_norm (μ := volume.restrict U)
            (fun w : ℂ => (K z₁ w - K z₂ w) * g w)
      calc |∫ w in U, (K z₁ w - K z₂ w) * g w|
          ≤ (∫⁻ w in U, ‖(K z₁ w - K z₂ w) * g w‖ₑ).toReal := hnorm
        _ ≤ (B * ENNReal.ofReal (‖z₁ - z₂‖ ^ ((2 : ℝ) / 3))).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top hB_ne_top ENNReal.ofReal_ne_top) hlint
        _ = B.toReal * (ENNReal.ofReal (‖z₁ - z₂‖ ^ ((2 : ℝ) / 3))).toReal :=
            ENNReal.toReal_mul
        _ = B.toReal * ‖z₁ - z₂‖ ^ ((2 : ℝ) / 3) := by
            rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hd0.le _)]
    rw [hdiff_eq, abs_mul, abs_of_nonneg (div_nonneg zero_le_one Real.pi_pos.le), mul_assoc]
    exact mul_le_mul_of_nonneg_left hint_bound (div_nonneg zero_le_one Real.pi_pos.le)

lemma main_holder :
    ∀ (g : ℂ → ℝ),
      MemLp g ((3 : ℝ≥0∞) / 2) (volume.restrict OMA.S_mo_382918.unitDisk) →
        ∃ C : ℝ≥0, HolderOnWith C ((2 : ℝ≥0) / 3)
          (OMA.S_mo_382918.greenPotential g) OMA.S_mo_382918.unitDisk := by
  intro g hg
  obtain ⟨C, hC0, hC⟩ := main_proof g hg
  let Cnn : ℝ≥0 := ⟨C, hC0⟩
  refine ⟨Cnn, fun z₁ hz₁ z₂ hz₂ => ?_⟩
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm]
  have h1 := hC z₁ hz₁ z₂ hz₂
  have hpow : (((2 : ℝ≥0) / 3 : ℝ≥0) : ℝ) = (2 : ℝ) / 3 := by push_cast; rfl
  rw [hpow, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Cnn.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal h1

end OMA.S_mo_382918_proof

theorem OMA.solution : type_of% @OMA.S_mo_382918.main :=
  OMA.S_mo_382918_proof.main_holder
