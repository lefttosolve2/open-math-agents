import OMAStatements.S_mo_467688
import Mathlib

/-!
# Maximizing the power-ratio objective

Proves `OMA.S_mo_467688.main`:
1. Handles `c = 0` explicitly (`gain = 0`, `score = -x` decreases strictly, `residual = d^2 > 0`).
2. For `c > 0`, establishes positivity of `1 + c * x` and `d + g * gain c k x` on `[0, ∞)`,
   differentiates `score` to get `-residual / (d + g * gain)^2`, and shows `residual` is
   strictly increasing and continuous on `[0, ∞)`.
3. Proves global optimality on `(0, ∞)` ↔ `residual = 0` via `IsLocalMax.hasDerivAt_eq_zero`
   and the Mean Value Theorem, and unique positive root ↔ `d < a * c * k` via IVT with an
   explicit upper barrier `M` where `residual > 0`.
4. Establishes the `t = (1 + c * x)^(-1/4)` substitutions for `k = 1/4` and `k = 4` by `rpow`
   exponent arithmetic.
-/

open OMA.S_mo_467688

namespace OMA.P_mo_467688

open Set

private lemma gain_zero_c (k x : ℝ) : gain 0 k x = 0 := by
  simp [gain]

private lemma gain_zero_x (c k : ℝ) : gain c k 0 = 0 := by
  simp [gain]

private lemma gain_nonneg {c k x : ℝ} (hc : 0 ≤ c) (hk : 0 < k) (hx : 0 ≤ x) :
    0 ≤ gain c k x := by
  unfold gain
  have h1 : 1 ≤ 1 + c * x := by nlinarith
  have hk_le : (1 + c * x) ^ (-k) ≤ 1 := by
    rw [Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1 hk.le)
  linarith

private lemma gain_lt_one {c k x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    gain c k x < 1 := by
  unfold gain
  have h1 : 0 < 1 + c * x := by nlinarith
  have hpos : 0 < (1 + c * x) ^ (-k) := Real.rpow_pos_of_pos h1 (-k)
  linarith

private lemma denom_pos {d g c k x : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 ≤ c)
    (hk : 0 < k) (hx : 0 ≤ x) : 0 < d + g * gain c k x := by
  have hgain := gain_nonneg hc hk hx
  nlinarith

private lemma hasDerivAt_gain {c k x : ℝ} (hx1 : 0 < 1 + c * x) :
    HasDerivAt (fun y => gain c k y) (c * k * (1 + c * x) ^ (-k - 1)) x := by
  have h1 : HasDerivAt (fun y => 1 + c * y) c x :=
    ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul c)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y => (1 + c * y) ^ (-k))
      (c * (-k) * (1 + c * x) ^ (-k - 1)) x :=
    h1.rpow_const (Or.inl hx1.ne')
  have h3 := (hasDerivAt_const x (1 : ℝ)).sub h2
  exact h3.congr_deriv (by ring)

private lemma hasDerivAt_score {a d g c k x : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 ≤ c)
    (hk : 0 < k) (hx : 0 ≤ x) :
    HasDerivAt (score a d g c k)
      (-S_mo_467688.residual a d g c k x / (d + g * gain c k x) ^ 2) x := by
  have hx1 : 0 < 1 + c * x := by nlinarith
  have hg_d := hasDerivAt_gain (c := c) (k := k) hx1
  have hu : HasDerivAt (fun y => a * gain c k y)
      (a * (c * k * (1 + c * x) ^ (-k - 1))) x :=
    hg_d.const_mul a
  have hv : HasDerivAt (fun y => d + g * gain c k y)
      (g * (c * k * (1 + c * x) ^ (-k - 1))) x :=
    ((hasDerivAt_const x d).add (hg_d.const_mul g)).congr_deriv (zero_add _)
  have hv0 : d + g * gain c k x ≠ 0 := (denom_pos hd hg hc hk hx).ne'
  have hq : HasDerivAt (fun y => a * gain c k y / (d + g * gain c k y))
      ((a * (c * k * (1 + c * x) ^ (-k - 1)) * (d + g * gain c k x) -
        a * gain c k x * (g * (c * k * (1 + c * x) ^ (-k - 1)))) /
        (d + g * gain c k x) ^ 2) x :=
    hu.div hv hv0
  have hs := hq.sub (hasDerivAt_id x)
  have hs_fun : ((fun y => a * gain c k y / (d + g * gain c k y)) - id) = score a d g c k := rfl
  rw [hs_fun] at hs
  refine hs.congr_deriv ?_
  unfold S_mo_467688.residual
  field_simp [hv0]
  ring

private lemma strictMonoOn_residual {a d g c k : ℝ} (ha : 0 < a) (hd : 0 < d) (hg : 0 ≤ g)
    (hc : 0 < c) (hk : 0 < k) :
    StrictMonoOn (S_mo_467688.residual a d g c k) (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  rw [mem_Ici] at hx hy
  have h1x : 0 < 1 + c * x := by nlinarith
  have h1y : 0 < 1 + c * y := by nlinarith
  have hxy_lin : 1 + c * x < 1 + c * y := by nlinarith
  have hk_lt : (1 + c * y) ^ (-k) < (1 + c * x) ^ (-k) := by
    rw [Real.rpow_neg h1x.le, Real.rpow_neg h1y.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos h1x k) (Real.rpow_lt_rpow h1x.le hxy_lin hk)
  have hgain_lt : gain c k x < gain c k y := by
    unfold gain
    linarith
  have hdx : 0 < d + g * gain c k x := denom_pos hd hg hc.le hk hx
  have hdy : d + g * gain c k x ≤ d + g * gain c k y := by nlinarith
  have hsq : (d + g * gain c k x) ^ 2 ≤ (d + g * gain c k y) ^ 2 := by nlinarith
  have hk1_lt : (1 + c * y) ^ (-k - 1) < (1 + c * x) ^ (-k - 1) := by
    have hk1_eq : -k - 1 = -(k + 1) := by ring
    rw [hk1_eq, Real.rpow_neg h1x.le, Real.rpow_neg h1y.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos h1x (k + 1))
      (Real.rpow_lt_rpow h1x.le hxy_lin (by linarith))
  have hadck : 0 < a * d * c * k := by positivity
  unfold S_mo_467688.residual
  nlinarith

private lemma continuousOn_residual (a d g c k : ℝ) (hc : 0 ≤ c) :
    ContinuousOn (S_mo_467688.residual a d g c k) (Ici (0 : ℝ)) := by
  have hbase : ContinuousOn (fun x : ℝ => 1 + c * x) (Ici (0 : ℝ)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hnz : ∀ x ∈ Ici (0 : ℝ), 1 + c * x ≠ 0 := by
    intro x hx
    rw [mem_Ici] at hx
    nlinarith
  have hr1 : ContinuousOn (fun x : ℝ => (1 + c * x) ^ (-k)) (Ici (0 : ℝ)) :=
    hbase.rpow_const (fun x hx => Or.inl (hnz x hx))
  have hr2 : ContinuousOn (fun x : ℝ => (1 + c * x) ^ (-k - 1)) (Ici (0 : ℝ)) :=
    hbase.rpow_const (fun x hx => Or.inl (hnz x hx))
  have hgain : ContinuousOn (gain c k) (Ici (0 : ℝ)) := by
    unfold gain
    exact continuousOn_const.sub hr1
  unfold S_mo_467688.residual
  exact ((continuousOn_const.add (continuousOn_const.mul hgain)).pow 2).sub
    (continuousOn_const.mul hr2)

private lemma residual_zero {a d g c k : ℝ} :
    S_mo_467688.residual a d g c k 0 = d * (d - a * c * k) := by
  simp [S_mo_467688.residual, gain_zero_x]
  ring

private lemma exists_pos_residual {a d g c k : ℝ} (ha : 0 < a) (hd : 0 < d) (hg : 0 ≤ g)
    (hc : 0 < c) (hk : 0 < k) :
    ∃ M > 0, 0 < S_mo_467688.residual a d g c k M := by
  let M : ℝ := 2 * a * k / d
  have hM : 0 < M := by positivity
  refine ⟨M, hM, ?_⟩
  have h1M : 1 ≤ 1 + c * M := by nlinarith
  have h2M : 2 * a * c * k / d < 1 + c * M := by
    have hcM : c * M = 2 * a * c * k / d := by
      dsimp [M]
      field_simp [hd.ne']
    linarith
  have hpow_le : (1 + c * M) ^ (-k - 1) ≤ (1 + c * M)⁻¹ := by
    have heq : -k - 1 = -(k + 1) := by ring
    rw [heq, Real.rpow_neg (by linarith)]
    have hle1 : 1 + c * M ≤ (1 + c * M) ^ (k + 1) := by
      conv_lhs => rw [← Real.rpow_one (1 + c * M)]
      exact Real.rpow_le_rpow_of_exponent_le h1M (by linarith)
    exact inv_anti₀ (by linarith) hle1
  have hadck : 0 < a * d * c * k := by positivity
  have hterm : a * d * c * k * (1 + c * M) ^ (-k - 1) ≤ d ^ 2 / 2 := by
    have h1 : a * d * c * k * (1 + c * M) ^ (-k - 1) ≤ a * d * c * k * (1 + c * M)⁻¹ :=
      mul_le_mul_of_nonneg_left hpow_le hadck.le
    have h2 : a * d * c * k * (1 + c * M)⁻¹ ≤ a * d * c * k * (2 * a * c * k / d)⁻¹ := by
      refine mul_le_mul_of_nonneg_left ?_ hadck.le
      exact inv_anti₀ (by positivity) h2M.le
    have h3 : a * d * c * k * (2 * a * c * k / d)⁻¹ = d ^ 2 / 2 := by
      field_simp [ha.ne', hc.ne', hk.ne', hd.ne']
    linarith
  have hgainM : 0 ≤ gain c k M := gain_nonneg hc.le hk hM.le
  have hden : d ^ 2 ≤ (d + g * gain c k M) ^ 2 := by nlinarith [mul_nonneg hg hgainM]
  unfold S_mo_467688.residual
  nlinarith

private lemma max_iff_residual_eq_zero {a d g c k : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hg : 0 ≤ g) (hc : 0 ≤ c) (hk : 0 < k) :
    ∀ x > 0, (∀ y > 0, score a d g c k y ≤ score a d g c k x) ↔
      S_mo_467688.residual a d g c k x = 0 := by
  intro x hx
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · constructor
    · intro hmax
      have hxy := hmax (x / 2) (by linarith)
      simp only [score, gain_zero_c, mul_zero, add_zero, zero_div, zero_sub] at hxy
      linarith
    · intro hres
      exfalso
      simp only [S_mo_467688.residual, gain_zero_c, mul_zero, add_zero, zero_mul, sub_zero] at hres
      nlinarith
  · constructor
    · intro hmax
      have hmax_on : IsMaxOn (score a d g c k) (Ioi 0) x := fun y hy => hmax y hy
      have hlocal : IsLocalMax (score a d g c k) x :=
        hmax_on.isLocalMax (isOpen_Ioi.mem_nhds hx)
      have hderiv := hlocal.hasDerivAt_eq_zero (hasDerivAt_score hd hg hc hk hx.le)
      have hden0 : d + g * gain c k x ≠ 0 := (denom_pos hd hg hc hk hx.le).ne'
      rw [neg_div, neg_eq_zero] at hderiv
      exact (div_eq_zero_iff.mp hderiv).resolve_right (pow_ne_zero 2 hden0)
    · intro hres y hy
      rcases lt_trichotomy y x with hyx | rfl | hxy
      · have hcont : ContinuousOn (score a d g c k) (Icc y x) := fun z hz =>
          (hasDerivAt_score hd hg hc hk (by linarith [hy, hz.1])).continuousAt.continuousWithinAt
        have hdiff : ∀ z ∈ Ioo y x, HasDerivAt (score a d g c k)
            (-S_mo_467688.residual a d g c k z / (d + g * gain c k z) ^ 2) z :=
          fun z hz => hasDerivAt_score hd hg hc hk (by linarith [hy, hz.1])
        obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope (score a d g c k) _ hyx hcont hdiff
        have hres_z : S_mo_467688.residual a d g c k z < S_mo_467688.residual a d g c k x :=
          strictMonoOn_residual ha hd hg hc_pos hk
            (mem_Ici.mpr (by linarith [hy, hz.1])) (mem_Ici.mpr hx.le) hz.2
        rw [hres] at hres_z
        have hden_pos : 0 < (d + g * gain c k z) ^ 2 :=
          pow_pos (denom_pos hd hg hc hk (by linarith [hy, hz.1])) 2
        have hpos_slope : 0 < (score a d g c k x - score a d g c k y) / (x - y) := by
          rw [← hslope]
          exact div_pos (neg_pos.mpr hres_z) hden_pos
        have hsub : 0 < score a d g c k x - score a d g c k y :=
          (div_pos_iff_of_pos_right (by linarith : 0 < x - y)).mp hpos_slope
        linarith
      · exact le_rfl
      · have hcont : ContinuousOn (score a d g c k) (Icc x y) := fun z hz =>
          (hasDerivAt_score hd hg hc hk (by linarith [hx, hz.1])).continuousAt.continuousWithinAt
        have hdiff : ∀ z ∈ Ioo x y, HasDerivAt (score a d g c k)
            (-S_mo_467688.residual a d g c k z / (d + g * gain c k z) ^ 2) z :=
          fun z hz => hasDerivAt_score hd hg hc hk (by linarith [hx, hz.1])
        obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope (score a d g c k) _ hxy hcont hdiff
        have hres_z : S_mo_467688.residual a d g c k x < S_mo_467688.residual a d g c k z :=
          strictMonoOn_residual ha hd hg hc_pos hk
            (mem_Ici.mpr hx.le) (mem_Ici.mpr (by linarith [hx, hz.1])) hz.1
        rw [hres] at hres_z
        have hden_pos : 0 < (d + g * gain c k z) ^ 2 :=
          pow_pos (denom_pos hd hg hc hk (by linarith [hx, hz.1])) 2
        have hneg_slope : (score a d g c k y - score a d g c k x) / (y - x) < 0 := by
          rw [← hslope]
          exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hres_z) hden_pos
        have hsub : score a d g c k y - score a d g c k x < 0 :=
          (div_neg_iff.mp hneg_slope).elim (fun h => by linarith [h.2]) (fun h => h.1)
        linarith

private lemma existsUnique_residual_iff {a d g c k : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hg : 0 ≤ g) (hc : 0 ≤ c) (hk : 0 < k) :
    (∃! x : ℝ, 0 < x ∧ S_mo_467688.residual a d g c k x = 0) ↔ d < a * c * k := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · constructor
    · rintro ⟨x, ⟨_, hres⟩, _⟩
      simp only [S_mo_467688.residual, gain_zero_c, mul_zero, add_zero, zero_mul, sub_zero] at hres
      nlinarith
    · intro hlt
      exfalso
      linarith
  · have hmono := strictMonoOn_residual ha hd hg hc_pos hk
    constructor
    · rintro ⟨x, ⟨hx, hres⟩, _⟩
      have h0 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx
      rw [hres, residual_zero] at h0
      nlinarith
    · intro hlt
      obtain ⟨M, hM_pos, hres_M⟩ := exists_pos_residual ha hd hg hc_pos hk
      have hres_0 : S_mo_467688.residual a d g c k 0 < 0 := by
        rw [residual_zero]
        nlinarith
      have hcont : ContinuousOn (S_mo_467688.residual a d g c k) (Icc 0 M) :=
        (continuousOn_residual a d g c k hc).mono Icc_subset_Ici_self
      have hmem : (0 : ℝ) ∈ Icc (S_mo_467688.residual a d g c k 0) (S_mo_467688.residual a d g c k M) :=
        ⟨hres_0.le, hres_M.le⟩
      obtain ⟨x, hx_mem, hres_x⟩ := intermediate_value_Icc hM_pos.le hcont hmem
      have hx_pos : 0 < x := by
        rcases eq_or_lt_of_le hx_mem.1 with rfl | hpos
        · exfalso
          linarith
        · exact hpos
      refine ⟨x, ⟨hx_pos, hres_x⟩, ?_⟩
      rintro y ⟨hy_pos, hres_y⟩
      rcases lt_trichotomy y x with hyx | rfl | hxy
      · have hlt_res := hmono (mem_Ici.mpr hy_pos.le) (mem_Ici.mpr hx_pos.le) hyx
        linarith
      · rfl
      · have hlt_res := hmono (mem_Ici.mpr hx_pos.le) (mem_Ici.mpr hy_pos.le) hxy
        linarith

private lemma quarter_and_four_subst {a d g c : ℝ} (hc : 0 < c) :
    ∀ x > 0, ∃ t ∈ Ioo (0 : ℝ) 1, t ^ 4 * (1 + c * x) = 1 ∧
      S_mo_467688.residual a d g c (1 / 4) x = (d + g * (1 - t)) ^ 2 - a * d * c / 4 * t ^ 5 ∧
      S_mo_467688.residual a d g c 4 x = (d + g * (1 - t ^ 16)) ^ 2 - a * d * c * 4 * t ^ 20 := by
  intro x hx
  have h1cx : 1 < 1 + c * x := by nlinarith
  have h0cx : 0 < 1 + c * x := by linarith
  let t : ℝ := (1 + c * x) ^ (-(1 / 4 : ℝ))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos h0cx _
  have ht_lt : t < 1 := by
    rw [show t = ((1 + c * x) ^ (1 / 4 : ℝ))⁻¹ from Real.rpow_neg h0cx.le (1 / 4)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow h1cx (by norm_num))
  have ht_pow : ∀ n : ℕ, t ^ n = (1 + c * x) ^ ((-(1 / 4 : ℝ)) * (n : ℝ)) := by
    intro n
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0cx.le]
  refine ⟨t, ⟨ht_pos, ht_lt⟩, ?_, ?_, ?_⟩
  · rw [ht_pow 4]
    norm_num
    rw [Real.rpow_neg_one]
    exact inv_mul_cancel₀ h0cx.ne'
  · have ht1 : t = (1 + c * x) ^ (-(1 / 4 : ℝ)) := rfl
    have ht5 : t ^ 5 = (1 + c * x) ^ (-(1 / 4 : ℝ) - 1) := by
      rw [ht_pow 5]
      congr 1
      norm_num
    unfold S_mo_467688.residual gain
    rw [← ht1, ht5]
    ring
  · have ht16 : t ^ 16 = (1 + c * x) ^ (-4 : ℝ) := by
      rw [ht_pow 16]
      congr 1
      norm_num
    have ht20 : t ^ 20 = (1 + c * x) ^ (-4 - 1 : ℝ) := by
      rw [ht_pow 20]
      congr 1
      norm_num
    unfold S_mo_467688.residual gain
    rw [← ht16, ht20]

end OMA.P_mo_467688

open OMA.S_mo_467688 OMA.P_mo_467688 Set

theorem OMA.solution : type_of% @OMA.S_mo_467688.main := by
  intro a d g c k ha hd hg hc hk
  exact ⟨max_iff_residual_eq_zero ha hd hg hc hk,
    existsUnique_residual_iff ha hd hg hc hk,
    fun hc_pos => quarter_and_four_subst hc_pos⟩
