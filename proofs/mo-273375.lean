import OMAStatements.S_mo_273375

open MeasureTheory Set Filter Finset OMA.S_mo_273375
open scoped Topology

private noncomputable def g (x : ℝ) : ℝ :=
  (Real.pi * x / 2) / Real.sin (Real.pi * x / 2)

private lemma g_mem_Icc {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    1 ≤ g x ∧ g x ≤ Real.pi / 2 := by
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have harg_pos : 0 < Real.pi * x / 2 := by positivity
  have harg_le : Real.pi * x / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi * x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos (by linarith [Real.pi_pos])
  have hsin_le : Real.sin (Real.pi * x / 2) ≤ Real.pi * x / 2 :=
    Real.sin_le harg_pos.le
  have hsin_ge : x ≤ Real.sin (Real.pi * x / 2) := by
    have hmul := Real.mul_le_sin harg_pos.le harg_le
    have hsimp : 2 / Real.pi * (Real.pi * x / 2) = x := by
      field_simp [Real.pi_pos.ne']
    linarith
  unfold g
  constructor
  · exact (one_le_div hsin_pos).mpr hsin_le
  · rw [div_le_iff₀ hsin_pos]
    nlinarith [Real.pi_pos]

private lemma integrableOn_g_zpow (m : ℤ) :
    IntegrableOn (fun x : ℝ => (g x) ^ m) (Ioc 0 1) volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (g x) ^ m) (volume.restrict (Ioc 0 1)) := by
    unfold g
    refine Measurable.aestronglyMeasurable ?_
    fun_prop
  set M : ℝ := max 1 ((Real.pi / 2) ^ m)
  have hconst : IntegrableOn (fun _ : ℝ => M) (Ioc 0 1) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hg := g_mem_Icc hx
  have hg_pos : 0 < g x := by linarith [hg.1]
  rw [Real.norm_of_nonneg (zpow_nonneg hg_pos.le m)]
  cases m with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact le_trans (pow_le_pow_left₀ hg_pos.le hg.2 k) (le_max_right _ _)
  | negSucc k =>
    simp only [zpow_negSucc]
    have h1 : (1 : ℝ) ≤ (g x) ^ (k + 1) := one_le_pow₀ hg.1
    exact le_trans (inv_le_one_of_one_le₀ h1) (le_max_left _ _)

private lemma f_eq_Ioc (m : ℤ) :
    f m = ∫ x in Ioc (0 : ℝ) 1, (g x) ^ (2 * m) := by
  unfold f g
  exact intervalIntegral.integral_of_le (by norm_num)

private lemma binom_one_sub (a : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * a ^ j) = (1 - a) ^ k := by
  rw [sub_eq_add_neg, add_comm (1 : ℝ), add_pow]
  apply Finset.sum_congr rfl
  intro j _
  have hp : (-a) ^ j = (-1 : ℝ) ^ j * a ^ j := by rw [neg_eq_neg_one_mul, mul_pow]
  rw [one_pow, mul_one, hp]; ring

theorem OMA.solution : type_of% @OMA.S_mo_273375.main := by
  intro n
  set w : ℝ := (2 / Real.pi) ^ (2 * n)
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hw_le_one : w ≤ 1 := by
    dsimp [w]
    have h2pi : 2 / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    exact pow_le_one₀ (by positivity) h2pi
  have h1mw_nn : 0 ≤ 1 - w := by linarith
  have h1mw_lt : 1 - w < 1 := by linarith
  let u : ℝ → ℝ := fun x => (g x) ^ (2 * n)
  have hu_bounds : ∀ x ∈ Ioc (0 : ℝ) 1, 1 ≤ u x ∧ u x ≤ w⁻¹ := by
    intro x hx
    have hg := g_mem_Icc hx
    dsimp [u, w]
    constructor
    · exact one_le_pow₀ hg.1
    · rw [← inv_pow, inv_div]
      exact pow_le_pow_left₀ (by linarith) hg.2 _
  have hint_one_sub_inv : ∀ k : ℕ, IntegrableOn (fun x => (1 - (u x)⁻¹) ^ k) (Ioc 0 1) volume := by
    intro k
    have h1 : IntegrableOn (fun x => ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (k.choose j : ℝ) * (g x) ^ (2 * (-(n : ℤ) * j))) (Ioc 0 1) volume :=
      integrable_finsetSum _ fun j _ => (integrableOn_g_zpow _).const_mul _
    refine h1.congr_fun (fun x _ => ?_) measurableSet_Ioc
    dsimp only
    have hpow : ∀ j : ℕ, (g x) ^ (2 * (-(n : ℤ) * (j : ℤ))) = ((u x)⁻¹) ^ j := by
      intro j; dsimp [u]
      have hexp : (2 : ℤ) * (-(n : ℤ) * (j : ℤ)) = -(((2 * n) * j : ℕ) : ℤ) := by
        push_cast; ring
      rw [hexp, zpow_neg, zpow_natCast, pow_mul, inv_pow]
    simp_rw [hpow]
    exact binom_one_sub (u x)⁻¹ k
  have hint_one_sub_wu : ∀ k : ℕ, IntegrableOn (fun x => w * (1 - w * u x) ^ k) (Ioc 0 1) volume := by
    intro k
    have h1 : IntegrableOn (fun x => w * ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (k.choose j : ℝ) * w ^ j * (g x) ^ (2 * ((n : ℤ) * j))) (Ioc 0 1) volume :=
      (integrable_finsetSum _ fun j _ => (integrableOn_g_zpow _).const_mul _).const_mul w
    refine h1.congr_fun (fun x _ => ?_) measurableSet_Ioc
    dsimp only
    congr 1
    have hpow : ∀ j : ℕ, (g x) ^ (2 * ((n : ℤ) * (j : ℤ))) = (u x) ^ j := by
      intro j; dsimp [u]
      have hexp : (2 : ℤ) * ((n : ℤ) * (j : ℤ)) = (((2 * n) * j : ℕ) : ℤ) := by
        push_cast; ring
      rw [hexp, zpow_natCast, pow_mul]
    simp_rw [hpow]
    have hrew : (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * w ^ j * u x ^ j) =
        ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * (w * u x) ^ j := by
      apply Finset.sum_congr rfl; intro j _; rw [mul_pow]; ring
    rw [hrew, binom_one_sub]
  constructor
  · have hterm : ∀ k : ℕ,
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * f (-(n : ℤ) * j)) =
        ∫ x in Ioc (0 : ℝ) 1, (1 - (u x)⁻¹) ^ k := by
      intro k
      have hint : ∀ j ∈ Finset.range (k + 1),
          IntegrableOn (fun x => (-1 : ℝ) ^ j * (k.choose j : ℝ) * (g x) ^ (2 * (-(n : ℤ) * j)))
            (Ioc 0 1) volume := fun j _ => (integrableOn_g_zpow _).const_mul _
      have h1 : (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * f (-(n : ℤ) * j)) =
          ∫ x in Ioc (0 : ℝ) 1,
            ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * (g x) ^ (2 * (-(n : ℤ) * j)) := by
        rw [integral_finsetSum _ hint]
        apply Finset.sum_congr rfl; intro j _
        rw [f_eq_Ioc, integral_const_mul]
      rw [h1]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      have hpow : ∀ j : ℕ, (g x) ^ (2 * (-(n : ℤ) * (j : ℤ))) = ((u x)⁻¹) ^ j := by
        intro j; dsimp [u]
        have hexp : (2 : ℤ) * (-(n : ℤ) * (j : ℤ)) = -(((2 * n) * j : ℕ) : ℤ) := by
          push_cast; ring
        rw [hexp, zpow_neg, zpow_natCast, pow_mul, inv_pow]
      simp_rw [hpow]
      exact binom_one_sub (u x)⁻¹ k
    have hnn : ∀ k : ℕ, 0 ≤ ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (k.choose j : ℝ) * f (-(n : ℤ) * j) := by
      intro k; rw [hterm k]
      refine setIntegral_nonneg measurableSet_Ioc fun x hx => ?_
      have hle : (u x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hu_bounds x hx).1
      exact pow_nonneg (by linarith) k
    rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
    have hpt : ∀ (N : ℕ) (x : ℝ), x ∈ Ioc (0 : ℝ) 1 →
        (g x) ^ (2 * (n : ℤ)) - ∑ k ∈ Finset.range N, (1 - (u x)⁻¹) ^ k =
        u x * (1 - (u x)⁻¹) ^ N := by
      intro N x hx
      have hu_pos : 0 < u x := by linarith [(hu_bounds x hx).1]
      have hgn : (g x) ^ (2 * (n : ℤ)) = u x := by
        dsimp [u]; exact_mod_cast zpow_natCast (g x) (2 * n)
      rw [hgn]
      have hgeom := geom_sum_mul (1 - (u x)⁻¹) N
      have hmul : (∑ k ∈ Finset.range N, (1 - (u x)⁻¹) ^ k) =
          u x * (1 - (1 - (u x)⁻¹) ^ N) := by
        have hsub : (1 - (u x)⁻¹) - 1 = -(u x)⁻¹ := by ring
        rw [hsub] at hgeom
        apply mul_right_cancel₀ (neg_ne_zero.mpr (inv_ne_zero hu_pos.ne'))
        calc (∑ k ∈ Finset.range N, (1 - (u x)⁻¹) ^ k) * -(u x)⁻¹
            = (1 - (u x)⁻¹) ^ N - 1 := hgeom
          _ = u x * (1 - (1 - (u x)⁻¹) ^ N) * -(u x)⁻¹ := by
              field_simp [hu_pos.ne']; ring
      rw [hmul]; ring
    have hdiff : ∀ N : ℕ,
        f n - ∑ k ∈ Finset.range N,
          (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * f (-(n : ℤ) * j)) =
        ∫ x in Ioc (0 : ℝ) 1, u x * (1 - (u x)⁻¹) ^ N := by
      intro N
      simp_rw [hterm]
      rw [← integral_finsetSum _ (fun k _ => hint_one_sub_inv k), f_eq_Ioc,
        ← integral_sub (integrableOn_g_zpow _) (integrable_finsetSum _ (fun k _ => hint_one_sub_inv k))]
      exact setIntegral_congr_fun measurableSet_Ioc (hpt N)
    have hlim : Tendsto (fun N : ℕ => f n - ∑ k ∈ Finset.range N,
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * f (-(n : ℤ) * j)))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun N => ?_) (fun N => ?_)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1mw_nn h1mw_lt).const_mul w⁻¹)
      · rw [hdiff N]
        refine setIntegral_nonneg measurableSet_Ioc fun x hx => ?_
        have hu := hu_bounds x hx
        have hle : (u x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu.1
        exact mul_nonneg (by linarith) (pow_nonneg (by linarith) N)
      · rw [hdiff N]
        have hint_lhs : IntegrableOn (fun x => u x * (1 - (u x)⁻¹) ^ N) (Ioc 0 1) volume :=
          ((integrableOn_g_zpow _).sub (integrable_finsetSum _ fun k _ => hint_one_sub_inv k)).congr_fun
            (hpt N) measurableSet_Ioc
        have hle := setIntegral_mono_on hint_lhs
          (integrableOn_const (C := w⁻¹ * (1 - w) ^ N) (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc fun x hx => by
            have hu := hu_bounds x hx
            have hu_pos : 0 < u x := by linarith [hu.1]
            have hinv_ge : w ≤ (u x)⁻¹ := by rw [← inv_inv w]; exact inv_anti₀ hu_pos hu.2
            have hinv_le : (u x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu.1
            have hpow_le : (1 - (u x)⁻¹) ^ N ≤ (1 - w) ^ N :=
              pow_le_pow_left₀ (by linarith) (by linarith) N
            exact mul_le_mul hu.2 hpow_le (pow_nonneg (by linarith) N) (by positivity)
        simpa [Real.volume_Ioc] using hle
    simpa using hlim.const_sub (f n)
  · have hterm : ∀ k : ℕ,
        (w * ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * w ^ j * f ((n : ℤ) * j)) =
        ∫ x in Ioc (0 : ℝ) 1, w * (1 - w * u x) ^ k := by
      intro k
      have hint : ∀ j ∈ Finset.range (k + 1),
          IntegrableOn (fun x => (-1 : ℝ) ^ j * (k.choose j : ℝ) * w ^ j * (g x) ^ (2 * ((n : ℤ) * j)))
            (Ioc 0 1) volume := fun j _ => (integrableOn_g_zpow _).const_mul _
      have h1 : (w * ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * w ^ j * f ((n : ℤ) * j)) =
          ∫ x in Ioc (0 : ℝ) 1,
            w * ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * w ^ j * (g x) ^ (2 * ((n : ℤ) * j)) := by
        rw [integral_const_mul, integral_finsetSum _ hint]
        congr 1; apply Finset.sum_congr rfl; intro j _
        rw [f_eq_Ioc, integral_const_mul]
      rw [h1]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      congr 1
      have hpow : ∀ j : ℕ, (g x) ^ (2 * ((n : ℤ) * (j : ℤ))) = (u x) ^ j := by
        intro j; dsimp [u]
        have hexp : (2 : ℤ) * ((n : ℤ) * (j : ℤ)) = (((2 * n) * j : ℕ) : ℤ) := by
          push_cast; ring
        rw [hexp, zpow_natCast, pow_mul]
      simp_rw [hpow]
      have hrew : (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * w ^ j * u x ^ j) =
          ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * (w * u x) ^ j := by
        apply Finset.sum_congr rfl; intro j _; rw [mul_pow]; ring
      rw [hrew, binom_one_sub]
    have hnn : ∀ k : ℕ, 0 ≤ w * ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (k.choose j : ℝ) * w ^ j * f ((n : ℤ) * j) := by
      intro k; rw [hterm k]
      refine setIntegral_nonneg measurableSet_Ioc fun x hx => ?_
      have hwu : w * u x ≤ 1 := by
        calc w * u x ≤ w * w⁻¹ := mul_le_mul_of_nonneg_left (hu_bounds x hx).2 hw_pos.le
          _ = 1 := mul_inv_cancel₀ hw_pos.ne'
      exact mul_nonneg hw_pos.le (pow_nonneg (by linarith) k)
    rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
    have hpt : ∀ (N : ℕ) (x : ℝ), x ∈ Ioc (0 : ℝ) 1 →
        (g x) ^ (2 * (-(n : ℤ))) - ∑ k ∈ Finset.range N, w * (1 - w * u x) ^ k =
        (u x)⁻¹ * (1 - w * u x) ^ N := by
      intro N x hx
      have hu_pos : 0 < u x := by linarith [(hu_bounds x hx).1]
      have hgn : (g x) ^ (2 * (-(n : ℤ))) = (u x)⁻¹ := by
        dsimp [u]
        have hexp : (2 : ℤ) * (-(n : ℤ)) = -((2 * n : ℕ) : ℤ) := by push_cast; ring
        rw [hexp, zpow_neg, zpow_natCast]
      rw [hgn]
      have hgeom := geom_sum_mul (1 - w * u x) N
      have hmul : (∑ k ∈ Finset.range N, w * (1 - w * u x) ^ k) =
          (u x)⁻¹ * (1 - (1 - w * u x) ^ N) := by
        rw [← Finset.mul_sum]
        have hsub : (1 - w * u x) - 1 = -(w * u x) := by ring
        rw [hsub] at hgeom
        apply mul_right_cancel₀ (neg_ne_zero.mpr hu_pos.ne')
        calc w * (∑ k ∈ Finset.range N, (1 - w * u x) ^ k) * -(u x)
            = (∑ k ∈ Finset.range N, (1 - w * u x) ^ k) * -(w * u x) := by ring
          _ = (1 - w * u x) ^ N - 1 := hgeom
          _ = (u x)⁻¹ * (1 - (1 - w * u x) ^ N) * -(u x) := by
              field_simp [hu_pos.ne']; ring
      rw [hmul]; ring
    have hdiff : ∀ N : ℕ,
        f (-(n : ℤ)) - ∑ k ∈ Finset.range N,
          (w * ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * w ^ j * f ((n : ℤ) * j)) =
        ∫ x in Ioc (0 : ℝ) 1, (u x)⁻¹ * (1 - w * u x) ^ N := by
      intro N
      simp_rw [hterm]
      rw [← integral_finsetSum _ (fun k _ => hint_one_sub_wu k), f_eq_Ioc,
        ← integral_sub (integrableOn_g_zpow _) (integrable_finsetSum _ (fun k _ => hint_one_sub_wu k))]
      exact setIntegral_congr_fun measurableSet_Ioc (hpt N)
    have hlim : Tendsto (fun N : ℕ => f (-(n : ℤ)) - ∑ k ∈ Finset.range N,
        (w * ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * w ^ j * f ((n : ℤ) * j)))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun N => ?_) (fun N => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one h1mw_nn h1mw_lt)
      · rw [hdiff N]
        refine setIntegral_nonneg measurableSet_Ioc fun x hx => ?_
        have hu := hu_bounds x hx
        have hwu : w * u x ≤ 1 := by
          calc w * u x ≤ w * w⁻¹ := mul_le_mul_of_nonneg_left hu.2 hw_pos.le
            _ = 1 := mul_inv_cancel₀ hw_pos.ne'
        exact mul_nonneg (inv_nonneg.mpr (by linarith)) (pow_nonneg (by linarith) N)
      · rw [hdiff N]
        have hint_lhs : IntegrableOn (fun x => (u x)⁻¹ * (1 - w * u x) ^ N) (Ioc 0 1) volume :=
          ((integrableOn_g_zpow _).sub (integrable_finsetSum _ fun k _ => hint_one_sub_wu k)).congr_fun
            (hpt N) measurableSet_Ioc
        have hle := setIntegral_mono_on hint_lhs
          (integrableOn_const (C := (1 - w) ^ N) (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc fun x hx => by
            have hu := hu_bounds x hx
            have hinv_le : (u x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu.1
            have hwu_ge : w ≤ w * u x := by nlinarith
            have hwu_le : w * u x ≤ 1 := by
              calc w * u x ≤ w * w⁻¹ := mul_le_mul_of_nonneg_left hu.2 hw_pos.le
                _ = 1 := mul_inv_cancel₀ hw_pos.ne'
            have hpow_le : (1 - w * u x) ^ N ≤ (1 - w) ^ N :=
              pow_le_pow_left₀ (by linarith) (by linarith) N
            calc (u x)⁻¹ * (1 - w * u x) ^ N
                ≤ 1 * (1 - w) ^ N := mul_le_mul hinv_le hpow_le (pow_nonneg (by linarith) N) zero_le_one
              _ = (1 - w) ^ N := one_mul _
        simpa [Real.volume_Ioc] using hle
    simpa using hlim.const_sub (f (-(n : ℤ)))
