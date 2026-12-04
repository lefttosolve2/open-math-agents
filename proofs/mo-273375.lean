import OMAStatements.S_mo_273375

namespace OMA.X_mo_273375
open OMA.S_mo_273375 MeasureTheory

noncomputable def g (x : ℝ) : ℝ := (Real.pi * x / 2) / Real.sin (Real.pi * x / 2)

theorem g_meas : Measurable g := by unfold g; fun_prop

theorem g_bounds (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) : 1 ≤ g x ∧ g x ≤ Real.pi / 2 := by
  obtain ⟨h0, h1⟩ := hx
  have hpi := Real.pi_pos
  set y := Real.pi * x / 2 with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ Real.pi / 2 := by rw [hy]; nlinarith
  have hs : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith)
  have hle : Real.sin y ≤ y := Real.sin_le hy0.le
  have hj : 2 / Real.pi * y ≤ Real.sin y := Real.mul_le_sin hy0.le hy1
  have hxs : x ≤ Real.sin y := by
    have : 2 / Real.pi * y = x := by rw [hy]; field_simp
    linarith
  unfold g
  constructor
  · rw [le_div_iff₀ hs]; linarith
  · rw [div_le_iff₀ hs]
    calc y = Real.pi / 2 * x := by rw [hy]; ring
      _ ≤ Real.pi / 2 * Real.sin y := by apply mul_le_mul_of_nonneg_left hxs; positivity

theorem ii (ψ : ℝ → ℝ) (hm : Measurable ψ) (M : ℝ) (hb : ∀ x ∈ Set.Ioc (0 : ℝ) 1, |ψ x| ≤ M) :
    IntervalIntegrable ψ volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne hm.aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun x hx => by
    rw [Real.norm_eq_abs]; exact hb x hx))

theorem geom (φ : ℝ → ℝ) (hm : Measurable φ) (c : ℝ) (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0 : ℝ) 1, c ≤ φ x ∧ φ x ≤ 1) :
    HasSum (fun k : ℕ => ∫ x in (0 : ℝ)..1, (1 - φ x) ^ k) (∫ x in (0 : ℝ)..1, (φ x)⁻¹) := by
  have hI : Set.uIoc (0 : ℝ) 1 = Set.Ioc 0 1 := Set.uIoc_of_le zero_le_one
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k x => (1 - φ x) ^ k)
  · intro k; exact ((hm.const_sub 1).pow_const k).aestronglyMeasurable
  · intro k; refine ae_of_all _ (fun x hx => ?_)
    rw [hI] at hx
    have := hb x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) _)]
  · refine ae_of_all _ (fun x hx => ?_)
    rw [hI] at hx
    have := hb x hx
    exact summable_geometric_of_lt_one (by linarith) (by linarith)
  · have heq : ∀ x ∈ Set.Ioc (0 : ℝ) 1, (∑' k : ℕ, (1 - φ x) ^ k) = (φ x)⁻¹ := by
      intro x hx
      have := hb x hx
      rw [tsum_geometric_of_lt_one (by linarith) (by linarith), sub_sub_cancel]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (integrableOn_congr_fun (fun x hx => (heq x hx).symm) measurableSet_Ioc).mp ?_
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine ii _ hm.inv c⁻¹ (fun x hx => ?_)
    have := hb x hx
    rw [abs_of_pos (inv_pos.mpr (by linarith))]
    exact inv_anti₀ hc this.1
  · refine ae_of_all _ (fun x hx => ?_)
    rw [hI] at hx
    have := hb x hx
    have h := hasSum_geometric_of_lt_one (r := 1 - φ x) (by linarith) (by linarith)
    rwa [sub_sub_cancel] at h

theorem gpow_neg (x : ℝ) (n : ℕ) : g x ^ (2 * (-(n : ℤ))) = (g x ^ (2 * n))⁻¹ := by
  rw [show (2 * (-(n : ℤ))) = -((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]

theorem binom (u : ℝ) (k : ℕ) :
    (1 - u) ^ k = ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j) * u ^ j := by
  rw [show 1 - u = -u + 1 by ring, add_pow]
  apply Finset.sum_congr rfl; intro j _
  rw [one_pow, mul_one, neg_pow]; ring

end OMA.X_mo_273375

open OMA.X_mo_273375 OMA.S_mo_273375 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_273375.main := by
  intro n w
  have hpi := Real.pi_pos
  have hfdef : ∀ m : ℤ, f m = ∫ x in (0 : ℝ)..1, g x ^ (2 * m) := fun m => rfl
  have hGb : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 1 ≤ g x ^ (2 * n) ∧ g x ^ (2 * n) ≤ (Real.pi / 2) ^ (2 * n) := by
    intro x hx
    have := g_bounds x hx
    exact ⟨one_le_pow₀ this.1, pow_le_pow_left₀ (by linarith) this.2 _⟩
  have hGm : Measurable fun x => g x ^ (2 * n) := g_meas.pow_const _
  have hGi : ∀ j : ℕ, IntervalIntegrable (fun x => (g x ^ (2 * n)) ^ j) volume 0 1 := by
    intro j
    refine ii _ (hGm.pow_const j) (((Real.pi / 2) ^ (2 * n)) ^ j) (fun x hx => ?_)
    have := hGb x hx
    rw [abs_of_nonneg (pow_nonneg (by linarith) _)]
    exact pow_le_pow_left₀ (by linarith) this.2 _
  have hGii : ∀ j : ℕ, IntervalIntegrable (fun x => ((g x ^ (2 * n))⁻¹) ^ j) volume 0 1 := by
    intro j
    refine ii _ (hGm.inv.pow_const j) 1 (fun x hx => ?_)
    have := hGb x hx
    rw [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (by linarith)) _)]
    exact pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ this.1)
  have hPd : 0 < (Real.pi / 2) ^ (2 * n) := by positivity
  constructor
  · have hs := geom (fun x => (g x ^ (2 * n))⁻¹) hGm.inv ((Real.pi / 2) ^ (2 * n))⁻¹ (inv_pos.mpr hPd)
      (fun x hx => by
        have := hGb x hx
        exact ⟨inv_anti₀ (by linarith) this.2, inv_le_one_of_one_le₀ this.1⟩)
    have e1 : ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * k.choose j * f (-(n : ℤ) * j)) =
        ∫ x in (0 : ℝ)..1, (1 - (g x ^ (2 * n))⁻¹) ^ k := by
      intro k
      simp_rw [binom]
      rw [intervalIntegral.integral_finset_sum (fun j _ => (hGii j).const_mul _)]
      apply Finset.sum_congr rfl; intro j _
      rw [intervalIntegral.integral_const_mul, hfdef]
      congr 1
      apply intervalIntegral.integral_congr; intro x _
      simp only
      rw [show (2 * (-(n : ℤ) * j)) = (2 * (-(n : ℤ))) * (j : ℤ) by ring, zpow_mul, gpow_neg,
        zpow_natCast]
    have e2 : f n = ∫ x in (0 : ℝ)..1, ((g x ^ (2 * n))⁻¹)⁻¹ := by
      rw [hfdef]; apply intervalIntegral.integral_congr; intro x _
      simp only [inv_inv]; rw [show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    simp_rw [e1]; rw [e2]; exact hs
  · have hw : w = (2 / Real.pi) ^ (2 * n) := rfl
    have hw0 : 0 < w := by rw [hw]; positivity
    have hwP : w * (Real.pi / 2) ^ (2 * n) = 1 := by
      rw [hw, ← mul_pow]; field_simp; simp
    have hs := geom (fun x => w * g x ^ (2 * n)) (hGm.const_mul w) w hw0
      (fun x hx => by
        have := hGb x hx
        constructor
        · nlinarith
        · nlinarith)
    have e1 : ∀ k : ℕ, w * (∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * k.choose j * w ^ j * f ((n : ℤ) * j)) =
        w * ∫ x in (0 : ℝ)..1, (1 - w * g x ^ (2 * n)) ^ k := by
      intro k
      congr 1
      simp_rw [binom, mul_pow]
      rw [intervalIntegral.integral_finset_sum (fun j _ => ((hGi j).const_mul (w ^ j)).const_mul _)]
      apply Finset.sum_congr rfl; intro j _
      rw [mul_assoc, intervalIntegral.integral_const_mul, hfdef,
        intervalIntegral.integral_const_mul]
      congr 2
      apply intervalIntegral.integral_congr; intro x _
      simp only
      rw [show (2 * ((n : ℤ) * j)) = ((2 * n : ℕ) : ℤ) * (j : ℤ) by push_cast; ring, zpow_mul,
        zpow_natCast, zpow_natCast]
    have e2 : f (-(n : ℤ)) = w * ∫ x in (0 : ℝ)..1, (w * g x ^ (2 * n))⁻¹ := by
      rw [hfdef, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro x _
      simp only
      rw [gpow_neg, mul_inv, ← mul_assoc, mul_inv_cancel₀ hw0.ne', one_mul]
    simp_rw [e1]; rw [e2]; exact hs.mul_left w
