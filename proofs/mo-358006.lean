import OMAStatements.S_mo_358006

namespace MO358006

open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt

/-! ## Part 1: Threshold function `a k n` for `x + x ^ k = n` -/

noncomputable def gFun (k x : ℝ) : ℝ := x + x ^ k

lemma continuousOn_gFun (k : ℝ) : ContinuousOn (gFun k) (Ioi 0) :=
  continuousOn_id.add (ContinuousOn.rpow_const continuousOn_id (fun _ hx => Or.inl (ne_of_gt hx)))

lemma hasDerivAt_gFun (k : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (gFun k) (1 + k * x ^ (k - 1)) x := by
  have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ => t ^ k) (k * x ^ (k - 1)) x := by
    simpa [mul_one] using Real.hasDerivAt_rpow_const (p := k) (Or.inl (ne_of_gt hx))
  exact h1.add h2

lemma strictMonoOn_gFun_ge_neg_one {k : ℝ} (hk : -1 ≤ k) :
    StrictMonoOn (gFun k) (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    ((continuousOn_gFun k).mono (fun x hx => lt_of_lt_of_le zero_lt_one (mem_Ici.mp hx))) ?_
  intro x hx
  rw [interior_Ici] at hx
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  rw [(hasDerivAt_gFun k hx0).deriv]
  by_cases hk0 : 0 ≤ k
  · have : 0 ≤ k * x ^ (k - 1) := mul_nonneg hk0 (Real.rpow_nonneg (le_of_lt hx0) _)
    linarith
  · push Not at hk0
    have hpow : x ^ (k - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hx (by linarith)
    have hmul : k * 1 < k * x ^ (k - 1) := mul_lt_mul_of_neg_left hpow hk0
    linarith

lemma strictAntiOn_gFun_lt_neg_one {k : ℝ} (hk : k < -1) :
    StrictAntiOn (gFun k) (Icc 1 ((-k) ^ ((1 - k)⁻¹ : ℝ))) := by
  set x₀ : ℝ := (-k) ^ ((1 - k)⁻¹ : ℝ)
  have hnegk : 1 < -k := by linarith
  have h1k : 0 < 1 - k := by linarith
  have hx₀_gt1 : 1 < x₀ := Real.one_lt_rpow hnegk (inv_pos.mpr h1k)
  have hx₀_pow : x₀ ^ (k - 1) = (-k)⁻¹ := by
    dsimp only [x₀]
    rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ -k)]
    have hexp : (1 - k)⁻¹ * (k - 1) = -1 := by
      have hne : 1 - k ≠ 0 := ne_of_gt h1k
      have : k - 1 = -(1 - k) := by ring
      rw [this, mul_neg, inv_mul_cancel₀ hne]
    rw [hexp, Real.rpow_neg_one]
  refine strictAntiOn_of_deriv_neg (convex_Icc 1 x₀)
    ((continuousOn_gFun k).mono (fun x hx => lt_of_lt_of_le zero_lt_one hx.1)) ?_
  intro x hx
  rw [interior_Icc] at hx
  have hx0 : 0 < x := lt_trans zero_lt_one hx.1
  rw [(hasDerivAt_gFun k hx0).deriv]
  have hpow : x₀ ^ (k - 1) < x ^ (k - 1) :=
    Real.rpow_lt_rpow_of_neg hx0 hx.2 (by linarith)
  rw [hx₀_pow] at hpow
  have hmul : k * x ^ (k - 1) < k * (-k)⁻¹ := mul_lt_mul_of_neg_left hpow (by linarith)
  have hcalc : k * (-k)⁻¹ = -1 := by
    have hne : k ≠ 0 := by linarith
    field_simp
  linarith

lemma strictMonoOn_gFun_lt_neg_one {k : ℝ} (hk : k < -1) :
    StrictMonoOn (gFun k) (Ici ((-k) ^ ((1 - k)⁻¹ : ℝ))) := by
  set x₀ : ℝ := (-k) ^ ((1 - k)⁻¹ : ℝ)
  have hnegk : 1 < -k := by linarith
  have h1k : 0 < 1 - k := by linarith
  have hx₀_gt1 : 1 < x₀ := Real.one_lt_rpow hnegk (inv_pos.mpr h1k)
  have hx₀_pow : x₀ ^ (k - 1) = (-k)⁻¹ := by
    dsimp only [x₀]
    rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ -k)]
    have hexp : (1 - k)⁻¹ * (k - 1) = -1 := by
      have hne : 1 - k ≠ 0 := ne_of_gt h1k
      have : k - 1 = -(1 - k) := by ring
      rw [this, mul_neg, inv_mul_cancel₀ hne]
    rw [hexp, Real.rpow_neg_one]
  refine strictMonoOn_of_deriv_pos (convex_Ici x₀)
    ((continuousOn_gFun k).mono (fun x hx => lt_trans zero_lt_one (lt_of_lt_of_le hx₀_gt1 hx))) ?_
  intro x hx
  rw [interior_Ici] at hx
  have hx0 : 0 < x := lt_trans zero_lt_one (lt_trans hx₀_gt1 hx)
  rw [(hasDerivAt_gFun k hx0).deriv]
  have hpow : x ^ (k - 1) < x₀ ^ (k - 1) :=
    Real.rpow_lt_rpow_of_neg (lt_trans zero_lt_one hx₀_gt1) hx (by linarith)
  rw [hx₀_pow] at hpow
  have hmul : k * (-k)⁻¹ < k * x ^ (k - 1) := mul_lt_mul_of_neg_left hpow (by linarith)
  have hcalc : k * (-k)⁻¹ = -1 := by
    have hne : k ≠ 0 := by linarith
    field_simp
  linarith

lemma exists_threshold (k : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    ∃ r : ℝ, 1 ≤ r ∧ r + r ^ k = n ∧ ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x ^ k ↔ r ≤ x) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hk : -1 ≤ k
  · have hmono := strictMonoOn_gFun_ge_neg_one hk
    have h1 : gFun k 1 = 2 := by simp [gFun]; norm_num
    have hM : (n : ℝ) ≤ gFun k (n : ℝ) := by
      dsimp only [gFun]
      have : 0 ≤ (n : ℝ) ^ k := Real.rpow_nonneg (by positivity) k
      linarith
    have hle : (1 : ℝ) ≤ (n : ℝ) := by linarith
    have hcont : ContinuousOn (gFun k) (Icc 1 (n : ℝ)) :=
      (continuousOn_gFun k).mono (fun x hx => lt_of_lt_of_le zero_lt_one hx.1)
    have hmem : (n : ℝ) ∈ Icc (gFun k 1) (gFun k (n : ℝ)) := ⟨by linarith, hM⟩
    obtain ⟨r, hrIcc, hreq⟩ := intermediate_value_Icc hle hcont hmem
    refine ⟨r, hrIcc.1, hreq, fun x hx => ?_⟩
    have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
    rw [← hreq]
    exact hmono.le_iff_le hrIcc.1 hx1
  · push Not at hk
    set x₀ : ℝ := (-k) ^ ((1 - k)⁻¹ : ℝ)
    have hx₀_gt1 : 1 < x₀ := Real.one_lt_rpow (by linarith) (inv_pos.mpr (by linarith))
    have hanti := strictAntiOn_gFun_lt_neg_one hk
    have hmono := strictMonoOn_gFun_lt_neg_one hk
    have hg1 : gFun k 1 = 2 := by simp [gFun]; norm_num
    have hgx₀_lt : gFun k x₀ < 2 := by
      rw [← hg1]
      exact hanti ⟨le_rfl, le_of_lt hx₀_gt1⟩ ⟨le_of_lt hx₀_gt1, le_rfl⟩ hx₀_gt1
    set M : ℝ := max x₀ (n : ℝ)
    have hle : x₀ ≤ M := le_max_left _ _
    have hM : (n : ℝ) ≤ gFun k M := by
      dsimp only [gFun]
      have hM0 : 0 ≤ M := le_trans (le_of_lt (lt_trans zero_lt_one hx₀_gt1)) hle
      have : 0 ≤ M ^ k := Real.rpow_nonneg hM0 k
      linarith [le_max_right x₀ (n : ℝ)]
    have hcont : ContinuousOn (gFun k) (Icc x₀ M) :=
      (continuousOn_gFun k).mono (fun x hx => lt_trans zero_lt_one (lt_of_lt_of_le hx₀_gt1 hx.1))
    have hmem : (n : ℝ) ∈ Icc (gFun k x₀) (gFun k M) := ⟨by linarith, hM⟩
    obtain ⟨r, hrIcc, hreq⟩ := intermediate_value_Icc hle hcont hmem
    have hr_gt_x₀ : x₀ < r := by
      by_contra hle'
      push Not at hle'
      have hrx₀ : r = x₀ := le_antisymm hle' hrIcc.1
      rw [hrx₀] at hreq
      linarith
    refine ⟨r, le_of_lt (lt_trans hx₀_gt1 hr_gt_x₀), hreq, fun x hx => ?_⟩
    by_cases hx_le : x ≤ x₀
    · have hlt_r : x < r := lt_of_le_of_lt hx_le hr_gt_x₀
      have hgx_lt : gFun k x < 2 := by
        rw [← hg1]
        exact hanti ⟨le_rfl, le_of_lt hx₀_gt1⟩ ⟨le_of_lt hx, hx_le⟩ hx
      constructor
      · intro hge; exfalso; dsimp only [gFun] at hgx_lt; linarith
      · intro hge; exfalso; linarith
    · push Not at hx_le
      rw [← hreq]
      exact hmono.le_iff_le hrIcc.1 (le_of_lt hx_le)

noncomputable def thresh (k : ℝ) (n : ℕ) : ℝ :=
  if hn : 2 ≤ n then (exists_threshold k n hn).choose else 1

lemma one_le_thresh (k : ℝ) (n : ℕ) : 1 ≤ thresh k n := by
  unfold thresh
  split_ifs with hn
  · exact (exists_threshold k n hn).choose_spec.1
  · exact le_rfl

lemma thresh_pos (k : ℝ) (n : ℕ) : 0 < thresh k n :=
  lt_of_lt_of_le zero_lt_one (one_le_thresh k n)

lemma thresh_eq (k : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    thresh k n + (thresh k n) ^ k = n := by
  unfold thresh
  rw [dif_pos hn]
  exact (exists_threshold k n hn).choose_spec.2.1

lemma thresh_le_iff (k : ℝ) {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 1 < x) :
    (n : ℝ) ≤ x + x ^ k ↔ thresh k n ≤ x := by
  unfold thresh
  rw [dif_pos hn]
  exact (exists_threshold k n hn).choose_spec.2.2 x hx

lemma thresh_rpow_lower (k : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) / 2) ^ ((max 1 k)⁻¹ : ℝ) ≤ thresh k n := by
  set M : ℝ := max 1 k
  have hM1 : 1 ≤ M := le_max_left 1 k
  have hMk : k ≤ M := le_max_right 1 k
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have ha1 : 1 ≤ thresh k n := one_le_thresh k n
  have ha_le1 : thresh k n ≤ (thresh k n) ^ M := by
    calc thresh k n = (thresh k n) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (thresh k n) ^ M := Real.rpow_le_rpow_of_exponent_le ha1 hM1
  have ha_lek : (thresh k n) ^ k ≤ (thresh k n) ^ M :=
    Real.rpow_le_rpow_of_exponent_le ha1 hMk
  have hsum : (n : ℝ) ≤ 2 * (thresh k n) ^ M := by
    have := thresh_eq k hn; linarith
  have hdiv : (n : ℝ) / 2 ≤ (thresh k n) ^ M := by linarith
  calc ((n : ℝ) / 2) ^ M⁻¹
      ≤ ((thresh k n) ^ M) ^ M⁻¹ := Real.rpow_le_rpow (by positivity) hdiv (by positivity)
    _ = thresh k n := by
        rw [← Real.rpow_mul (le_of_lt (thresh_pos k n)), mul_inv_cancel₀ (ne_of_gt hMpos),
            Real.rpow_one]

/-! ## Part 2: Summability and Dirichlet Series Representation for `F s k` -/

lemma summable_vonMangoldt_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-σ)) := by
  have hL := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)
  have hnorm : Summable (fun n : ℕ => ‖LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ) n‖) :=
    hL.norm
  refine hnorm.congr (fun n => ?_)
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re,
        Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

lemma summable_vonMangoldt_thresh_real {k σ : ℝ} (hσ : max 1 k < σ) :
    Summable (fun n : ℕ => Λ n * (thresh k n) ^ (-σ)) := by
  set M : ℝ := max 1 k
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 k)
  have hσM : 1 < σ / M := (one_lt_div hMpos).mpr hσ
  have hσpos : 0 < σ := lt_trans hMpos hσ
  have hbase := (summable_vonMangoldt_rpow_neg hσM).mul_left (2 ^ (σ / M))
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (le_of_lt (thresh_pos k n)) _)) ?_ hbase
  intro n
  by_cases hn : 2 ≤ n
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlow := thresh_rpow_lower k hn
    have hpow : (thresh k n) ^ (-σ) ≤ (((n : ℝ) / 2) ^ M⁻¹) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
    have hsimp : (((n : ℝ) / 2) ^ M⁻¹) ^ (-σ) = 2 ^ (σ / M) * (n : ℝ) ^ (-(σ / M)) := by
      rw [← Real.rpow_mul (by positivity),
          show M⁻¹ * -σ = -(σ / M) by ring,
          Real.div_rpow (le_of_lt hn_pos) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    rw [hsimp] at hpow
    calc Λ n * (thresh k n) ^ (-σ)
        ≤ Λ n * (2 ^ (σ / M) * (n : ℝ) ^ (-(σ / M))) :=
          mul_le_mul_of_nonneg_left hpow ArithmeticFunction.vonMangoldt_nonneg
      _ = 2 ^ (σ / M) * (Λ n * (n : ℝ) ^ (-(σ / M))) := by ring
  · have hΛ0 : Λ n = 0 := by
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp
    simp [hΛ0]

lemma summable_vonMangoldt_thresh {k : ℝ} {s : ℂ} (hs : max 1 k < s.re) :
    Summable (fun n : ℕ => (Λ n : ℂ) * (thresh k n : ℂ) ^ (-s)) := by
  refine Summable.of_norm ?_
  refine (summable_vonMangoldt_thresh_real hs).congr (fun n => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_cpow_eq_rpow_re_of_pos (thresh_pos k n), Complex.neg_re]

lemma psi_eq_tsum_indicator (k : ℝ) (s : ℂ) {x : ℝ} (hx : 1 < x) :
    (OMA.S_mo_358006.psi (x + x ^ k) : ℂ) * (x : ℂ) ^ (-s - 1) =
      ∑' n : ℕ, (Ici (thresh k n)).indicator
        (fun y : ℝ => (Λ n : ℂ) * (y : ℂ) ^ (-s - 1)) x := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hgx0 : 0 ≤ x + x ^ k := by positivity
  set N := Nat.floor (x + x ^ k) + 1
  have hzero : ∀ n : ℕ, n ∉ Finset.range N →
      (Ici (thresh k n)).indicator (fun y : ℝ => (Λ n : ℂ) * (y : ℂ) ^ (-s - 1)) x = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hgt : x + x ^ k < (n : ℝ) := by
      have := Nat.lt_floor_add_one (x + x ^ k)
      have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [N] at hNle; push_cast at hNle; linarith
    by_cases hn2 : 2 ≤ n
    · have hnot : ¬ thresh k n ≤ x := by
        rw [← thresh_le_iff k hn2 hx]; linarith
      simp [Set.indicator_of_notMem, hnot]
    · have hΛ0 : Λ n = 0 := by
        have : n = 0 ∨ n = 1 := by omega
        rcases this with rfl | rfl <;> simp
      simp [hΛ0]
  rw [tsum_eq_sum hzero]
  unfold OMA.S_mo_358006.psi
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [Finset.mem_range] at hn
  by_cases hn2 : 2 ≤ n
  · have hle : (n : ℝ) ≤ x + x ^ k := by
      have : n ≤ Nat.floor (x + x ^ k) := by omega
      exact (Nat.le_floor_iff hgx0).mp this
    have hmem : x ∈ Ici (thresh k n) := (thresh_le_iff k hn2 hx).mp hle
    simp [Set.indicator_of_mem hmem]
  · have hΛ0 : Λ n = 0 := by
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp
    simp [hΛ0]

lemma Ioi_one_inter_Ici_ae_eq_Ioi {c : ℝ} (hc : 1 ≤ c) :
    (Ioi (1 : ℝ) ∩ Ici c : Set ℝ) =ᵐ[volume] Ioi c := by
  rw [MeasureTheory.ae_eq_set]
  constructor
  · refine measure_mono_null (fun x hx => ?_) (measure_singleton c)
    simp only [Set.mem_sdiff, mem_inter_iff, mem_Ioi, mem_Ici, not_lt, mem_singleton_iff] at hx ⊢
    linarith
  · refine measure_mono_null (fun x hx => ?_) (measure_empty (μ := volume))
    simp only [Set.mem_sdiff, mem_Ioi, mem_inter_iff, mem_Ici, not_and] at hx
    exact False.elim (hx.2 (lt_of_le_of_lt hc hx.1) (le_of_lt hx.1))

lemma integral_Ioi_one_indicator_cpow {c : ℝ} (hc : 1 ≤ c) {s : ℂ} (hs : 0 < s.re) :
    ∫ x in Ioi (1 : ℝ), (Ici c).indicator (fun y : ℝ => (y : ℂ) ^ (-s - 1)) x =
      (c : ℂ) ^ (-s) / s := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  rw [setIntegral_indicator measurableSet_Ici, setIntegral_congr_set (Ioi_one_inter_Ici_ae_eq_Ioi hc)]
  have ha_lt : (-s - 1 : ℂ).re < -1 := by simp; linarith
  rw [integral_Ioi_cpow_of_lt ha_lt hc0]
  have hadd : -s - 1 + 1 = -s := by ring
  rw [hadd]
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs
  field_simp

lemma lintegral_Ioi_one_indicator_enorm {c : ℝ} (hc : 1 ≤ c) {s : ℂ} (hs : 0 < s.re) (w : ℝ)
    (hw : 0 ≤ w) :
    ∫⁻ x in Ioi (1 : ℝ),
      ‖(Ici c).indicator (fun y : ℝ => (w : ℂ) * (y : ℂ) ^ (-s - 1)) x‖ₑ =
      ENNReal.ofReal (w * c ^ (-s.re) / s.re) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hnorm_eq : ∀ x ∈ Ioi (1 : ℝ),
      ‖(Ici c).indicator (fun y : ℝ => (w : ℂ) * (y : ℂ) ^ (-s - 1)) x‖ₑ =
      ENNReal.ofReal ((Ici c).indicator (fun y : ℝ => w * y ^ (-s.re - 1)) x) := by
    intro x hx
    by_cases hxc : c ≤ x
    · have hx0 : 0 < x := lt_trans zero_lt_one hx
      simp only [Set.indicator_of_mem (show x ∈ Ici c from hxc)]
      rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hw, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    · simp [Set.indicator_of_notMem (show x ∉ Ici c from hxc)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hnorm_eq]
  have hae := Ioi_one_inter_Ici_ae_eq_Ioi hc
  have hint_rpow : IntegrableOn (fun y : ℝ => w * y ^ (-s.re - 1)) (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hc0).const_mul w
  have hint_ind : IntegrableOn
      ((Ici c).indicator (fun y : ℝ => w * y ^ (-s.re - 1))) (Ioi (1 : ℝ)) := by
    rw [integrableOn_indicator_iff measurableSet_Ici]
    exact hint_rpow.congr_set_ae (by rwa [inter_comm])
  rw [← ofReal_integral_eq_lintegral_ofReal hint_ind]
  · congr 1
    rw [setIntegral_indicator measurableSet_Ici, setIntegral_congr_set hae,
        integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hc0]
    have hadd : -s.re - 1 + 1 = -s.re := by ring
    rw [hadd]
    have hs0 : s.re ≠ 0 := ne_of_gt hs
    field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    by_cases hxc : c ≤ x
    · simp only [Set.indicator_of_mem (show x ∈ Ici c from hxc)]
      exact mul_nonneg hw (Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one hx)) _)
    · simp [Set.indicator_of_notMem (show x ∉ Ici c from hxc)]

lemma F_eq_tsum_thresh {k : ℝ} {s : ℂ} (hs : max 1 k < s.re) :
    OMA.S_mo_358006.F s k = ∑' n : ℕ, (Λ n : ℂ) * (thresh k n : ℂ) ^ (-s) := by
  have hs_pos : 0 < s.re := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 k) (le_of_lt hs))
  have hs_ne : s ≠ 0 := by intro h0; rw [h0] at hs_pos; simp at hs_pos
  unfold OMA.S_mo_358006.F
  have hcongr : ∫ x in Ioi (1 : ℝ), (OMA.S_mo_358006.psi (x + x ^ k) : ℂ) * (x : ℂ) ^ (-s - 1) =
      ∫ x in Ioi (1 : ℝ), ∑' n : ℕ, (Ici (thresh k n)).indicator
        (fun y : ℝ => (Λ n : ℂ) * (y : ℂ) ^ (-s - 1)) x :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => psi_eq_tsum_indicator k s hx)
  rw [hcongr]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      ((Ici (thresh k n)).indicator (fun y : ℝ => (Λ n : ℂ) * (y : ℂ) ^ (-s - 1)))
      (volume.restrict (Ioi (1 : ℝ))) := by
    intro n
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ici
    have hcont : ContinuousOn (fun y : ℝ => (Λ n : ℂ) * (y : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
      refine continuousOn_const.mul ?_
      refine ContinuousOn.cpow_const (Complex.continuous_ofReal.continuousOn) (fun y hy => ?_)
      exact Or.inl (by simp; exact lt_trans zero_lt_one hy)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hsum_lint : ∑' n : ℕ, ∫⁻ x in Ioi (1 : ℝ),
      ‖(Ici (thresh k n)).indicator (fun y : ℝ => (Λ n : ℂ) * (y : ℂ) ^ (-s - 1)) x‖ₑ ≠ ⊤ := by
    simp_rw [lintegral_Ioi_one_indicator_enorm (one_le_thresh k _) hs_pos _
      ArithmeticFunction.vonMangoldt_nonneg]
    have hsum_r : Summable (fun n : ℕ => Λ n * (thresh k n) ^ (-s.re) / s.re) :=
      (summable_vonMangoldt_thresh_real hs).div_const s.re
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by
      exact div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.rpow_nonneg (le_of_lt (thresh_pos k n)) _)) (le_of_lt hs_pos)) hsum_r]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum hmeas hsum_lint, ← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  have hind : (Ici (thresh k n)).indicator (fun y : ℝ => (Λ n : ℂ) * (y : ℂ) ^ (-s - 1)) =
      fun x => (Λ n : ℂ) * (Ici (thresh k n)).indicator (fun y : ℝ => (y : ℂ) ^ (-s - 1)) x := by
    ext x; by_cases h : x ∈ Ici (thresh k n) <;> simp [h]
  rw [hind, integral_const_mul, integral_Ioi_one_indicator_cpow (one_le_thresh k n) hs_pos]
  field_simp

/-! ## Part 3: Functional Symmetry `F s k = F (s / k) k⁻¹` for `k > 0` -/

lemma F_symm {k : ℝ} {s : ℂ} (hk : 0 < k) (hs : max 1 k < s.re) :
    OMA.S_mo_358006.F s k = OMA.S_mo_358006.F (s / k) k⁻¹ := by
  have hs1 : 1 < s.re := lt_of_le_of_lt (le_max_left 1 k) hs
  have hsk : k < s.re := lt_of_le_of_lt (le_max_right 1 k) hs
  have hs_div : max 1 k⁻¹ < (s / (k : ℂ)).re := by
    have hre : (s / (k : ℂ)).re = s.re / k := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
    rw [hre, max_lt_iff]
    exact ⟨(one_lt_div hk).mpr hsk, by rw [div_eq_mul_inv]; exact (lt_mul_iff_one_lt_left (inv_pos.mpr hk)).mpr hs1⟩
  rw [F_eq_tsum_thresh hs, F_eq_tsum_thresh hs_div]
  refine tsum_congr (fun n => ?_)
  by_cases hn : 2 ≤ n
  · have ha1 : 1 ≤ thresh k n := one_le_thresh k n
    have ha0 : 0 < thresh k n := thresh_pos k n
    have hpow_ge1 : 1 ≤ (thresh k n) ^ k := Real.one_le_rpow ha1 (le_of_lt hk)
    have hroot : (thresh k n) ^ k + ((thresh k n) ^ k) ^ k⁻¹ = n := by
      rw [← Real.rpow_mul (le_of_lt ha0), mul_inv_cancel₀ (ne_of_gt hk), Real.rpow_one, add_comm]
      exact thresh_eq k hn
    have hmono := strictMonoOn_gFun_ge_neg_one (k := k⁻¹) (by linarith [inv_pos.mpr hk])
    have heq : thresh k⁻¹ n = (thresh k n) ^ k := by
      apply hmono.injOn (one_le_thresh k⁻¹ n) hpow_ge1
      dsimp only [gFun]
      rw [thresh_eq k⁻¹ hn, hroot]
    rw [heq]
    congr 1
    have ha0_c : (thresh k n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha0)
    have hpow0 : 0 < (thresh k n) ^ k := Real.rpow_pos_of_pos ha0 k
    have hpow0_c : (((thresh k n) ^ k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpow0)
    rw [Complex.cpow_def_of_ne_zero ha0_c, Complex.cpow_def_of_ne_zero hpow0_c,
        ← Complex.ofReal_log (le_of_lt ha0), ← Complex.ofReal_log (le_of_lt hpow0),
        Real.log_rpow ha0, Complex.ofReal_mul]
    congr 1
    have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hk)
    field_simp
  · have hΛ0 : Λ n = 0 := by
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp
    simp [hΛ0]

/-! ## Part 4: Special Values `k = 1` and `k = 0` -/

lemma LSeries_vonMangoldt_tsum {s : ℂ} (hs : 1 < s.re) :
    ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-s) = -OMA.S_mo_358006.zetaLogDeriv s := by
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  unfold OMA.S_mo_358006.zetaLogDeriv
  rw [← neg_div, ← hL]
  unfold LSeries
  refine tsum_congr (fun n => ?_)
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp [LSeries.term, hn, Complex.cpow_neg, div_eq_mul_inv]

lemma F_one_eq {s : ℂ} (hs : 1 < s.re) :
    OMA.S_mo_358006.F s 1 = -(2 : ℂ) ^ s * OMA.S_mo_358006.zetaLogDeriv s := by
  have hs' : max 1 (1 : ℝ) < s.re := by simpa using hs
  rw [F_eq_tsum_thresh hs']
  have hterm : ∀ n : ℕ, (Λ n : ℂ) * (thresh 1 n : ℂ) ^ (-s) =
      (2 : ℂ) ^ s * ((Λ n : ℂ) * (n : ℂ) ^ (-s)) := by
    intro n
    by_cases hn : 2 ≤ n
    · have htr : thresh 1 n = (n : ℝ) / 2 := by
        have h := thresh_eq 1 hn
        rw [Real.rpow_one] at h; linarith
      rw [htr]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hcpow : (((n : ℝ) / 2 : ℝ) : ℂ) ^ (-s) = (2 : ℂ) ^ s * (n : ℂ) ^ (-s) := by
        have h2ne : (2 : ℂ) ≠ 0 := by norm_num
        have hmul : (2 : ℂ) ^ (-s) * (((n : ℝ) / 2 : ℝ) : ℂ) ^ (-s) = (n : ℂ) ^ (-s) := by
          rw [← Complex.ofReal_ofNat,
              ← Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
          congr 1; push_cast; ring
        calc (((n : ℝ) / 2 : ℝ) : ℂ) ^ (-s)
            = (2 : ℂ) ^ s * ((2 : ℂ) ^ (-s) * (((n : ℝ) / 2 : ℝ) : ℂ) ^ (-s)) := by
              rw [← mul_assoc, ← Complex.cpow_add _ _ h2ne, add_neg_cancel, Complex.cpow_zero, one_mul]
          _ = (2 : ℂ) ^ s * (n : ℂ) ^ (-s) := by rw [hmul]
      rw [hcpow]; ring
    · have hΛ0 : Λ n = 0 := by
        have : n = 0 ∨ n = 1 := by omega
        rcases this with rfl | rfl <;> simp
      simp [hΛ0]
  simp_rw [hterm]
  rw [tsum_mul_left, LSeries_vonMangoldt_tsum hs]
  ring

lemma binomialWeight_eq_ringChoose (s : ℂ) (m : ℕ) :
    OMA.S_mo_358006.binomialWeight s m = Ring.choose (s + m - 1) m := by
  unfold OMA.S_mo_358006.binomialWeight
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [div_eq_iff hfac, ← nsmul_eq_mul', ← Ring.descPochhammer_eq_factorial_smul_choose]
  have hprod : ∀ m : ℕ, (descPochhammer ℤ m).smeval (s + m - 1) =
      ∏ j ∈ Finset.range m, (s + (j : ℂ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_left, Polynomial.smeval_mul, Polynomial.smeval_X,
          Polynomial.smeval_comp, Polynomial.smeval_sub, Polynomial.smeval_X,
          Polynomial.smeval_one]
      simp only [pow_one, pow_zero, one_smul]
      rw [show s + ((m + 1 : ℕ) : ℂ) - 1 - 1 = s + (m : ℂ) - 1 by push_cast; ring,
          ih, Finset.prod_range_succ, mul_comm]
      congr 1; push_cast; ring
  rw [hprod m]

lemma norm_binomialWeight_le (s : ℂ) (m : ℕ) :
    ‖OMA.S_mo_358006.binomialWeight s m‖ ≤ (OMA.S_mo_358006.binomialWeight (‖s‖ : ℂ) m).re := by
  unfold OMA.S_mo_358006.binomialWeight
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hre : ((∏ j ∈ Finset.range m, ((‖s‖ : ℂ) + (j : ℂ))) / (m.factorial : ℂ)).re =
      (∏ j ∈ Finset.range m, (‖s‖ + (j : ℝ))) / (m.factorial : ℝ) := by
    have hcast : (∏ j ∈ Finset.range m, ((‖s‖ : ℂ) + (j : ℂ))) =
        ((∏ j ∈ Finset.range m, (‖s‖ + (j : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hre, norm_div, Complex.norm_natCast, norm_prod]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hfac_pos)
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => ?_)
  calc ‖s + (j : ℂ)‖ ≤ ‖s‖ + ‖(j : ℂ)‖ := norm_add_le s (j : ℂ)
    _ = ‖s‖ + (j : ℝ) := by rw [Complex.norm_natCast]

lemma hasSum_binomialWeight_cpow (s : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    HasSum (fun m : ℕ => OMA.S_mo_358006.binomialWeight s m * (n : ℂ) ^ (-(s + m)))
      (((n - 1 : ℝ) : ℂ) ^ (-s)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hz_lt : ‖((n : ℂ)⁻¹)‖ < 1 := by
    rw [norm_inv, Complex.norm_natCast]
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    exact inv_lt_one_of_one_lt₀ this
  have hfps := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero s
  have hmem : ((n : ℂ)⁻¹) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ENNReal.ofReal_one, ← ofReal_norm]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hz_lt
  have hsum := hfps.hasSum hmem
  have hterm : ∀ m : ℕ,
      (FormalMultilinearSeries.ofScalars ℂ (fun m => Ring.choose (s + m - 1) m)) m
        (fun _ => (n : ℂ)⁻¹) =
      OMA.S_mo_358006.binomialWeight s m * ((n : ℂ)⁻¹) ^ m := by
    intro m
    simp [FormalMultilinearSeries.ofScalars, binomialWeight_eq_ringChoose]
  simp_rw [hterm, zero_add] at hsum
  have hmul := hsum.mul_left ((n : ℂ) ^ (-s))
  have hval : (n : ℂ) ^ (-s) * (1 / (1 - (n : ℂ)⁻¹) ^ s) = (((n : ℝ) - 1 : ℝ) : ℂ) ^ (-s) := by
    have h1sub : (1 - (n : ℂ)⁻¹) = (((1 - (n : ℝ)⁻¹ : ℝ) : ℂ)) := by push_cast; rfl
    have h1sub_pos : (0 : ℝ) < 1 - (n : ℝ)⁻¹ := by
      have : (n : ℝ)⁻¹ < 1 := by
        have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
        exact inv_lt_one_of_one_lt₀ this
      linarith
    rw [one_div, ← Complex.cpow_neg, h1sub, ← Complex.ofReal_natCast,
        ← Complex.mul_cpow_ofReal_nonneg (le_of_lt hn_pos) (le_of_lt h1sub_pos)]
    congr 1
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hprod : (n : ℝ) * (1 - (n : ℝ)⁻¹) = (n : ℝ) - 1 := by field_simp
    rw [← Complex.ofReal_mul, hprod]
  rw [hval] at hmul
  refine hmul.congr_fun (fun m => ?_)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (n : ℂ) ^ (-s) * ((n : ℂ)⁻¹) ^ m = (n : ℂ) ^ (-(s + (m : ℂ))) := by
    rw [inv_pow, ← Complex.cpow_natCast, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hn_ne]
    congr 1; ring
  calc OMA.S_mo_358006.binomialWeight s m * (n : ℂ) ^ (-(s + (m : ℂ)))
      = OMA.S_mo_358006.binomialWeight s m * ((n : ℂ) ^ (-s) * ((n : ℂ)⁻¹) ^ m) := by rw [← hpow]
    _ = (n : ℂ) ^ (-s) * (OMA.S_mo_358006.binomialWeight s m * ((n : ℂ)⁻¹) ^ m) := by ring

lemma hasSum_binomialWeight_real_norm (s : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    HasSum (fun m : ℕ => (OMA.S_mo_358006.binomialWeight (‖s‖ : ℂ) m).re * ((n : ℝ)⁻¹) ^ m)
      ((1 - (n : ℝ)⁻¹) ^ (-‖s‖)) := by
  have hz_lt : ‖((n : ℂ)⁻¹)‖ < 1 := by
    rw [norm_inv, Complex.norm_natCast]
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    exact inv_lt_one_of_one_lt₀ this
  have hfps := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (‖s‖ : ℂ)
  have hmem : ((n : ℂ)⁻¹) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ENNReal.ofReal_one, ← ofReal_norm]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hz_lt
  have hsum := Complex.reCLM.hasSum (hfps.hasSum hmem)
  have h1sub_pos : (0 : ℝ) < 1 - (n : ℝ)⁻¹ := by
    have : (n : ℝ)⁻¹ < 1 := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      exact inv_lt_one_of_one_lt₀ this
    linarith
  have hrhs : Complex.reCLM (1 / (1 - (0 + (n : ℂ)⁻¹)) ^ (‖s‖ : ℂ)) =
      (1 - (n : ℝ)⁻¹) ^ (-‖s‖) := by
    simp only [zero_add, one_div, ← Complex.cpow_neg, Complex.reCLM_apply]
    have h1sub : (1 - (n : ℂ)⁻¹) = (((1 - (n : ℝ)⁻¹ : ℝ) : ℂ)) := by push_cast; rfl
    rw [h1sub, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (le_of_lt h1sub_pos), Complex.ofReal_re]
  rw [hrhs] at hsum
  refine hsum.congr_fun (fun m => ?_)
  simp only [Complex.reCLM_apply, FormalMultilinearSeries.ofScalars,
    binomialWeight_eq_ringChoose, smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul]
  have hpow_real : ((n : ℂ)⁻¹) ^ m = ((((n : ℝ)⁻¹) ^ m : ℝ) : ℂ) := by push_cast; rfl
  rw [hpow_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

lemma norm_term_binomial_le (s : ℂ) {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    ‖(Λ n : ℂ) * (OMA.S_mo_358006.binomialWeight s m * (n : ℂ) ^ (-(s + m)))‖ ≤
      Λ n * (n : ℝ) ^ (-s.re) *
        ((OMA.S_mo_358006.binomialWeight (‖s‖ : ℂ) m).re * ((n : ℝ)⁻¹) ^ m) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (by omega : 0 < n), Complex.neg_re, Complex.add_re,
      Complex.natCast_re, neg_add, Real.rpow_add hn_pos,
      Real.rpow_neg (le_of_lt hn_pos) (m : ℝ), Real.rpow_natCast, ← inv_pow]
  have hbw := norm_binomialWeight_le s m
  have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  have hfac : 0 ≤ (n : ℝ) ^ (-s.re) * ((n : ℝ)⁻¹) ^ m := by positivity
  have h1 : ‖OMA.S_mo_358006.binomialWeight s m‖ * ((n : ℝ) ^ (-s.re) * ((n : ℝ)⁻¹) ^ m) ≤
      (OMA.S_mo_358006.binomialWeight (‖s‖ : ℂ) m).re * ((n : ℝ) ^ (-s.re) * ((n : ℝ)⁻¹) ^ m) :=
    mul_le_mul_of_nonneg_right hbw hfac
  calc Λ n * (‖OMA.S_mo_358006.binomialWeight s m‖ * ((n : ℝ) ^ (-s.re) * ((n : ℝ)⁻¹) ^ m))
      ≤ Λ n * ((OMA.S_mo_358006.binomialWeight (‖s‖ : ℂ) m).re *
          ((n : ℝ) ^ (-s.re) * ((n : ℝ)⁻¹) ^ m)) := mul_le_mul_of_nonneg_left h1 hΛ
    _ = Λ n * (n : ℝ) ^ (-s.re) *
          ((OMA.S_mo_358006.binomialWeight (‖s‖ : ℂ) m).re * ((n : ℝ)⁻¹) ^ m) := by ring

lemma F_zero_eq_and_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (fun m : ℕ => OMA.S_mo_358006.binomialWeight s m * OMA.S_mo_358006.zetaLogDeriv (s + m)) ∧
    OMA.S_mo_358006.F s 0 =
      -(∑' m : ℕ, OMA.S_mo_358006.binomialWeight s m * OMA.S_mo_358006.zetaLogDeriv (s + m)) := by
  let term : ℕ × ℕ → ℂ := fun p =>
    (Λ p.1 : ℂ) * (OMA.S_mo_358006.binomialWeight s p.2 * (p.1 : ℂ) ^ (-(s + p.2)))
  have hterm_norm_sum : ∀ n : ℕ, Summable (fun m : ℕ => ‖term (n, m)‖) := by
    intro n
    by_cases hn : 2 ≤ n
    · have hdom := (hasSum_binomialWeight_real_norm s hn).summable.mul_left (Λ n * (n : ℝ) ^ (-s.re))
      exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_binomial_le s hn) hdom
    · have hΛ0 : Λ n = 0 := by
        have : n = 0 ∨ n = 1 := by omega
        rcases this with rfl | rfl <;> simp
      simp [term, hΛ0]
  have houter_sum : Summable (fun n : ℕ => ∑' m : ℕ, ‖term (n, m)‖) := by
    have hdom := (summable_vonMangoldt_rpow_neg hs).mul_left (2 ^ ‖s‖)
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _)) (fun n => ?_) hdom
    by_cases hn : 2 ≤ n
    · have hsum_dom := (hasSum_binomialWeight_real_norm s hn).mul_left (Λ n * (n : ℝ) ^ (-s.re))
      have hle1 : ∑' m : ℕ, ‖term (n, m)‖ ≤
          Λ n * (n : ℝ) ^ (-s.re) * (1 - (n : ℝ)⁻¹) ^ (-‖s‖) := by
        rw [← hsum_dom.tsum_eq]
        exact Summable.tsum_le_tsum (norm_term_binomial_le s hn) (hterm_norm_sum n) hsum_dom.summable
      have hhalf : (1 / 2 : ℝ) ≤ 1 - (n : ℝ)⁻¹ := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
        linarith
      have h2s : (1 - (n : ℝ)⁻¹) ^ (-‖s‖) ≤ 2 ^ ‖s‖ := by
        calc (1 - (n : ℝ)⁻¹) ^ (-‖s‖)
            ≤ (1 / 2 : ℝ) ^ (-‖s‖) := Real.rpow_le_rpow_of_nonpos (by norm_num) hhalf (by linarith [norm_nonneg s])
          _ = 2 ^ ‖s‖ := by rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      calc ∑' m : ℕ, ‖term (n, m)‖
          ≤ Λ n * (n : ℝ) ^ (-s.re) * (1 - (n : ℝ)⁻¹) ^ (-‖s‖) := hle1
        _ ≤ Λ n * (n : ℝ) ^ (-s.re) * 2 ^ ‖s‖ :=
            mul_le_mul_of_nonneg_left h2s (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
        _ = 2 ^ ‖s‖ * (Λ n * (n : ℝ) ^ (-s.re)) := by ring
    · have hΛ0 : Λ n = 0 := by
        have : n = 0 ∨ n = 1 := by omega
        rcases this with rfl | rfl <;> simp
      simp [term, hΛ0]
  have hprod_norm : Summable (fun p : ℕ × ℕ => ‖term p‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hterm_norm_sum, houter_sum⟩
  have hprod : Summable term := Summable.of_norm hprod_norm
  have hcol_norm_split := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hprod_norm.prod_symm
  have hcol_sum : ∀ m : ℕ, ∑' n : ℕ, term (n, m) =
      -(OMA.S_mo_358006.binomialWeight s m * OMA.S_mo_358006.zetaLogDeriv (s + m)) := by
    intro m
    have hsm : 1 < (s + (m : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hre : (fun n : ℕ => term (n, m)) =
        fun n : ℕ => OMA.S_mo_358006.binomialWeight s m * ((Λ n : ℂ) * (n : ℂ) ^ (-(s + m))) := by
      ext n; dsimp only [term]; ring
    rw [hre, tsum_mul_left, LSeries_vonMangoldt_tsum hsm]
    ring
  have houter_m : Summable (fun m : ℕ => ∑' n : ℕ, term (n, m)) := by
    refine Summable.of_norm_bounded (g := fun m : ℕ => ∑' n : ℕ, ‖term (n, m)‖) hcol_norm_split.2 ?_
    intro m
    exact norm_tsum_le_tsum_norm (hcol_norm_split.1 m)
  have hsumm_out : Summable (fun m : ℕ =>
      OMA.S_mo_358006.binomialWeight s m * OMA.S_mo_358006.zetaLogDeriv (s + m)) := by
    have hneg := houter_m.neg
    refine hneg.congr (fun m => ?_)
    rw [hcol_sum m, neg_neg]
  refine ⟨hsumm_out, ?_⟩
  have hs0' : max 1 (0 : ℝ) < s.re := by
    have : max (1 : ℝ) 0 = 1 := max_eq_left (by norm_num)
    rw [this]; exact hs
  rw [F_eq_tsum_thresh hs0']
  have hrow_sum : ∀ n : ℕ, (Λ n : ℂ) * (thresh 0 n : ℂ) ^ (-s) = ∑' m : ℕ, term (n, m) := by
    intro n
    by_cases hn : 2 ≤ n
    · have htr : thresh 0 n = (n : ℝ) - 1 := by
        have h := thresh_eq 0 hn
        rw [Real.rpow_zero] at h; linarith
      rw [htr]
      exact ((hasSum_binomialWeight_cpow s hn).mul_left (Λ n : ℂ)).tsum_eq.symm
    · have hΛ0 : Λ n = 0 := by
        have : n = 0 ∨ n = 1 := by omega
        rcases this with rfl | rfl <;> simp
      simp [term, hΛ0]
  simp_rw [hrow_sum]
  have hcomm : ∑' n : ℕ, ∑' m : ℕ, term (n, m) = ∑' m : ℕ, ∑' n : ℕ, term (n, m) :=
    (Summable.tsum_comm' (f := fun n m => term (n, m)) hprod
      (fun n => Summable.of_norm (hterm_norm_sum n))
      (fun m => Summable.of_norm (hcol_norm_split.1 m))).symm
  rw [hcomm]
  simp_rw [hcol_sum]
  rw [tsum_neg]

lemma main_proof :
    (∀ (k : ℝ) (s : ℂ), max 1 k < s.re →
      ∃ a : ℕ → ℝ,
        (∀ n, 1 ≤ a n) ∧
        (∀ n : ℕ, 2 ≤ n → a n + (a n)^k = n ∧
          ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x^k ↔ a n ≤ x)) ∧
        Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ)^(-s)) ∧
        OMA.S_mo_358006.F s k = ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ)^(-s)) ∧
    (∀ (k : ℝ) (s : ℂ), 0 < k → max 1 k < s.re →
      OMA.S_mo_358006.F s k = OMA.S_mo_358006.F (s / k) k⁻¹) ∧
    (∀ s : ℂ, 1 < s.re →
      OMA.S_mo_358006.F s 1 = -(2 : ℂ)^s * OMA.S_mo_358006.zetaLogDeriv s ∧
      Summable (fun m : ℕ => OMA.S_mo_358006.binomialWeight s m * OMA.S_mo_358006.zetaLogDeriv (s + m)) ∧
      OMA.S_mo_358006.F s 0 = -(∑' m : ℕ, OMA.S_mo_358006.binomialWeight s m * OMA.S_mo_358006.zetaLogDeriv (s + m))) := by
  refine ⟨fun k s hs => ?_, fun k s hk hs => F_symm hk hs, fun s hs => ?_⟩
  · exact ⟨thresh k, one_le_thresh k, fun n hn => ⟨thresh_eq k hn, fun x hx => thresh_le_iff k hn hx⟩,
      summable_vonMangoldt_thresh hs, F_eq_tsum_thresh hs⟩
  · obtain ⟨hsumm, hF0⟩ := F_zero_eq_and_summable hs
    exact ⟨F_one_eq hs, hsumm, hF0⟩

end MO358006

theorem OMA.solution : type_of% @OMA.S_mo_358006.main :=
  MO358006.main_proof
