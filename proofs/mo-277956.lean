import OMAStatements.S_mo_277956

namespace OMA.P_mo_277956

open OMA.S_mo_277956
open MeasureTheory Set

private lemma integrableOn_E1_integrand {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi a) volume := by
  have hexp : IntegrableOn (fun t : ℝ => Real.exp (-1 * t)) (Ioi a) volume :=
    integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) a
  have hdom : IntegrableOn (fun t : ℝ => a⁻¹ * Real.exp (-1 * t)) (Ioi a) volume :=
    hexp.const_mul a⁻¹
  refine Integrable.mono' hdom ?_ ?_
  · exact ((Real.continuous_exp.comp continuous_neg).measurable.div
      measurable_id).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := lt_trans ha ht
    have hnonneg : 0 ≤ Real.exp (-t) / t := div_nonneg (Real.exp_pos _).le ht_pos.le
    rw [Real.norm_of_nonneg hnonneg]
    have hinv : t⁻¹ ≤ a⁻¹ := (inv_le_inv₀ ht_pos ha).mpr ht.le
    have hmul : Real.exp (-t) * t⁻¹ ≤ Real.exp (-t) * a⁻¹ :=
      mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le
    have heq : Real.exp (-1 * t) = Real.exp (-t) := by congr 1; ring
    rw [div_eq_mul_inv, heq, mul_comm a⁻¹]
    exact hmul

private lemma integrableOn_shifted {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ => Real.exp (-u) / (u + x)) (Ioi 0) volume := by
  have hexp : IntegrableOn (fun u : ℝ => Real.exp (-1 * u)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  have hdom : IntegrableOn (fun u : ℝ => x⁻¹ * Real.exp (-1 * u)) (Ioi 0) volume :=
    hexp.const_mul x⁻¹
  refine Integrable.mono' hdom ?_ ?_
  · exact ((Real.continuous_exp.comp continuous_neg).measurable.div
      (measurable_id.add measurable_const)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hux : 0 < u + x := add_pos hu hx
    have hnonneg : 0 ≤ Real.exp (-u) / (u + x) := div_nonneg (Real.exp_pos _).le hux.le
    rw [Real.norm_of_nonneg hnonneg]
    have hinv : (u + x)⁻¹ ≤ x⁻¹ := (inv_le_inv₀ hux hx).mpr (by linarith [mem_Ioi.mp hu])
    have hmul : Real.exp (-u) * (u + x)⁻¹ ≤ Real.exp (-u) * x⁻¹ :=
      mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le
    have heq : Real.exp (-1 * u) = Real.exp (-u) := by congr 1; ring
    rw [div_eq_mul_inv, heq, mul_comm x⁻¹]
    exact hmul

private lemma exp_mul_E1_eq {x : ℝ} :
    Real.exp x * E1 x = ∫ u in Ioi (0 : ℝ), Real.exp (-u) / (u + x) := by
  have hshift : ∀ h : ℝ → ℝ, (∫ t in Ioi x, h t) = ∫ u in Ioi (0 : ℝ), h (u + x) := by
    intro h
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    rw [← integral_add_right_eq_self (fun u => (Ioi x).indicator h u) x]
    congr 1
    funext u
    by_cases hu : 0 < u
    · have hux : u + x ∈ Ioi x := by simp [hu]
      have hu' : u ∈ Ioi (0 : ℝ) := hu
      rw [indicator_of_mem hux, indicator_of_mem hu']
    · have hux : u + x ∉ Ioi x := fun h => hu (by linarith [mem_Ioi.mp h])
      have hu' : u ∉ Ioi (0 : ℝ) := hu
      rw [indicator_of_notMem hux, indicator_of_notMem hu']
  rw [E1, ← integral_const_mul, hshift]
  congr 1
  funext u
  rw [mul_div_assoc', ← Real.exp_add]
  congr 2
  ring

private lemma strictAntiOn_exp_mul_E1 :
    StrictAntiOn (fun x : ℝ => Real.exp x * E1 x) (Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [exp_mul_E1_eq, exp_mul_E1_eq]
  have hsub : (∫ u in Ioi (0 : ℝ), Real.exp (-u) / (u + x)) -
      (∫ u in Ioi (0 : ℝ), Real.exp (-u) / (u + y)) =
      ∫ u in Ioi (0 : ℝ), (Real.exp (-u) / (u + x) - Real.exp (-u) / (u + y)) :=
    (integral_sub (integrableOn_shifted hx) (integrableOn_shifted hy)).symm
  suffices hpos : 0 < ∫ u in Ioi (0 : ℝ),
      (Real.exp (-u) / (u + x) - Real.exp (-u) / (u + y)) by linarith
  have hdiff_int : IntegrableOn
      (fun u : ℝ => Real.exp (-u) / (u + x) - Real.exp (-u) / (u + y)) (Ioi 0) volume :=
    (integrableOn_shifted hx).sub (integrableOn_shifted hy)
  have hdiff_nonneg : ∀ u ∈ Ioi (0 : ℝ),
      0 ≤ Real.exp (-u) / (u + x) - Real.exp (-u) / (u + y) := by
    intro u hu
    have hux : 0 < u + x := add_pos hu hx
    have huy : 0 < u + y := add_pos hu hy
    have hle : Real.exp (-u) / (u + y) ≤ Real.exp (-u) / (u + x) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le hux (by linarith)
    linarith
  have hsub_set : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun u hu => lt_of_lt_of_le zero_lt_one hu.1
  have hmono_set : (∫ u in Icc (1 : ℝ) 2,
      (Real.exp (-u) / (u + x) - Real.exp (-u) / (u + y))) ≤
      ∫ u in Ioi (0 : ℝ), (Real.exp (-u) / (u + x) - Real.exp (-u) / (u + y)) :=
    setIntegral_mono_set hdiff_int
      (ae_restrict_of_forall_mem measurableSet_Ioi hdiff_nonneg)
      (Filter.Eventually.of_forall hsub_set)
  let c : ℝ := Real.exp (-2) * (y - x) / ((2 + x) * (2 + y))
  have hc_pos : 0 < c := by
    have h1 : 0 < Real.exp (-2) := Real.exp_pos _
    have h2 : 0 < y - x := sub_pos.mpr hxy
    have h3 : 0 < (2 + x) * (2 + y) := mul_pos (by linarith [mem_Ioi.mp hx]) (by linarith [mem_Ioi.mp hy])
    exact div_pos (mul_pos h1 h2) h3
  have hc_le : ∀ u ∈ Icc (1 : ℝ) 2,
      c ≤ Real.exp (-u) / (u + x) - Real.exp (-u) / (u + y) := by
    intro u hu
    have hux : 0 < u + x := by linarith [hu.1, mem_Ioi.mp hx]
    have huy : 0 < u + y := by linarith [hu.1, mem_Ioi.mp hy]
    have hrew : Real.exp (-u) / (u + x) - Real.exp (-u) / (u + y) =
        Real.exp (-u) * (y - x) / ((u + x) * (u + y)) := by
      field_simp [hux.ne', huy.ne']
      ring
    rw [hrew]
    have hnum : Real.exp (-2) * (y - x) ≤ Real.exp (-u) * (y - x) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hu.2])) (sub_nonneg.mpr hxy.le)
    have hden : (u + x) * (u + y) ≤ (2 + x) * (2 + y) :=
      mul_le_mul (by linarith [hu.2]) (by linarith [hu.2]) huy.le (by linarith [mem_Ioi.mp hx])
    have hden_pos : 0 < (u + x) * (u + y) := mul_pos hux huy
    exact (div_le_div_of_nonneg_right hnum
        (mul_pos (by linarith [mem_Ioi.mp hx]) (by linarith [mem_Ioi.mp hy])).le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hxy.le))
        hden_pos hden)
  have hconst_le : (∫ _ in Icc (1 : ℝ) 2, c) ≤
      ∫ u in Icc (1 : ℝ) 2, (Real.exp (-u) / (u + x) - Real.exp (-u) / (u + y)) := by
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (hdiff_int.mono_set hsub_set) measurableSet_Icc hc_le
  have hconst_val : (∫ _ in Icc (1 : ℝ) 2, c) = c := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc]
    norm_num
  linarith

private lemma hasDerivAt_E1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt E1 (-(Real.exp (-x) / x)) x := by
  let a : ℝ := x / 2
  have ha_pos : 0 < a := half_pos hx
  have hax : a < x := half_lt_self hx
  have heq : ∀ y ∈ Ioi a, E1 y = E1 a - ∫ t in a..y, Real.exp (-t) / t := by
    intro y hy
    have hay : a < y := hy
    have hunion : Ioi a = Ioc a y ∪ Ioi y := (Ioc_union_Ioi_eq_Ioi hay.le).symm
    have hdisj : Disjoint (Ioc a y) (Ioi y) := Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1.2 ht2
    have hint_a : IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi a) volume :=
      integrableOn_E1_integrand ha_pos
    have hsplit : E1 a = (∫ t in Ioc a y, Real.exp (-t) / t) + E1 y := by
      dsimp only [E1]
      rw [hunion, setIntegral_union hdisj measurableSet_Ioi
        (hint_a.mono_set (Ioc_subset_Ioi_self)) (integrableOn_E1_integrand (lt_trans ha_pos hay))]
    have hint_eq : (∫ t in a..y, Real.exp (-t) / t) = ∫ t in Ioc a y, Real.exp (-t) / t :=
      intervalIntegral.integral_of_le hay.le
    linarith
  have hftc : HasDerivAt (fun y : ℝ => ∫ t in a..y, Real.exp (-t) / t) (Real.exp (-x) / x) x := by
    apply intervalIntegral.integral_hasDerivAt_right
    · have hint_a := integrableOn_E1_integrand ha_pos
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hax.le]
      exact hint_a.mono_set Ioc_subset_Ioi_self
    · exact ((Real.continuous_exp.comp continuous_neg).measurable.div
        measurable_id).stronglyMeasurable.stronglyMeasurableAtFilter
    · exact (Real.continuous_exp.comp continuous_neg).continuousAt.div continuousAt_id hx.ne'
  have hsub : HasDerivAt (fun y : ℝ => E1 a - ∫ t in a..y, Real.exp (-t) / t)
      (-(Real.exp (-x) / x)) x := by
    have h := (hasDerivAt_const x (E1 a)).sub hftc
    rwa [zero_sub] at h
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hax] with y hy using heq y hy

theorem solution :
    (∀ x₀ : ℝ, 0 < x₀ → E1 x₀ = Real.exp (-x₀) → ∀ x : ℝ, 0 < x → x * E1 x ≤ x₀ * E1 x₀) ∧
      ∀ x₀ x₁ : ℝ, 0 < x₀ → 0 < x₁ → E1 x₀ = Real.exp (-x₀) → E1 x₁ = Real.exp (-x₁) →
        x₀ = x₁ := by
  have hprod_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t : ℝ => t * E1 t) (E1 x - Real.exp (-x)) x := by
    intro x hx
    have h := (hasDerivAt_id x).mul (hasDerivAt_E1 hx)
    dsimp only [id] at h
    have heq : 1 * E1 x + x * -(Real.exp (-x) / x) = E1 x - Real.exp (-x) := by
      rw [one_mul, mul_neg, mul_div_cancel₀ _ hx.ne', sub_eq_add_neg]
    rwa [heq] at h
  constructor
  · intro x₀ hx₀ hE₀ x hx
    have hg0 : Real.exp x₀ * E1 x₀ = 1 := by
      rw [hE₀, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rcases le_total x x₀ with hle | hge
    · have hmono : MonotoneOn (fun t : ℝ => t * E1 t) (Ioc 0 x₀) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 x₀)
        · exact fun t ht => (hprod_deriv t ht.1).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          exact (hprod_deriv t ht.1).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          rw [(hprod_deriv t ht.1).deriv]
          have hgt : 1 < Real.exp t * E1 t := hg0 ▸ strictAntiOn_exp_mul_E1 ht.1 hx₀ ht.2
          have hE_gt : Real.exp (-t) < E1 t := by
            rw [Real.exp_neg]
            have hexp_pos : 0 < Real.exp t := Real.exp_pos t
            rw [inv_lt_iff_one_lt_mul₀' hexp_pos]
            exact hgt
          linarith
      exact hmono ⟨hx, hle⟩ ⟨hx₀, le_rfl⟩ hle
    · have hanti : AntitoneOn (fun t : ℝ => t * E1 t) (Ici x₀) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici x₀)
        · exact fun t ht => (hprod_deriv t (lt_of_lt_of_le hx₀ ht)).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          exact (hprod_deriv t (lt_trans hx₀ ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          rw [(hprod_deriv t (lt_trans hx₀ ht)).deriv]
          have hlt : Real.exp t * E1 t < 1 := hg0 ▸ strictAntiOn_exp_mul_E1 hx₀ (lt_trans hx₀ ht) ht
          have hE_lt : E1 t < Real.exp (-t) := by
            have hmul : Real.exp t * E1 t < Real.exp t * Real.exp (-t) := by
              rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            exact lt_of_mul_lt_mul_left hmul (Real.exp_pos t).le
          linarith
      exact hanti (Set.mem_Ici.mpr le_rfl) hge hge
  · intro x₀ x₁ hx₀ hx₁ h0 h1
    have hg0 : Real.exp x₀ * E1 x₀ = 1 := by
      rw [h0, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hg1 : Real.exp x₁ * E1 x₁ = 1 := by
      rw [h1, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact strictAntiOn_exp_mul_E1.injOn hx₀ hx₁ (hg0.trans hg1.symm)

end OMA.P_mo_277956

theorem OMA.solution : type_of% @OMA.S_mo_277956.main := OMA.P_mo_277956.solution
