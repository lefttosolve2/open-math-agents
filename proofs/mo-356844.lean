import OMAStatements.S_mo_356844

open OMA.S_mo_356844 MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace OMA_mo_356844_Proof

/-! ### Part 1: Basic properties of `positiveIntegral`, `DefinedIntegral`, `absIntegral` -/

private lemma definedIntegral_of_nonneg {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {h : X → ℝ} (hh : ∀ x, 0 ≤ h x) : DefinedIntegral μ h := by
  right
  unfold positiveIntegral
  have h0 : (fun x => ENNReal.ofReal ((-h) x)) = fun _ => 0 := by
    ext x; simp [ENNReal.ofReal_eq_zero, hh x]
  rw [h0, lintegral_zero]
  exact ENNReal.zero_ne_top

private lemma absIntegral_of_nonneg {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {h : X → ℝ} (hh : ∀ x, 0 ≤ h x) :
    absIntegral μ h = ∫⁻ x, ENNReal.ofReal (h x) ∂μ := by
  unfold absIntegral positiveIntegral
  have h0 : ∫⁻ x, ENNReal.ofReal ((-h) x) ∂μ = 0 := by
    have : (fun x => ENNReal.ofReal ((-h) x)) = fun _ => 0 := by
      ext x; simp [ENNReal.ofReal_eq_zero, hh x]
    rw [this, lintegral_zero]
  rw [h0]
  by_cases htop : ∫⁻ x, ENNReal.ofReal (h x) ∂μ = ∞
  · rw [if_pos (Or.inl htop), htop]
  · rw [if_neg (by push_neg; exact ⟨htop, ENNReal.zero_ne_top⟩)]
    simp [ENNReal.ofReal_toReal htop]

/-! ### Part 2: Sign-matched simple function helper -/

private noncomputable def signMatch {X : Type*} [MeasurableSpace X]
    (g : X → ℝ) (hg : Measurable g) (s : SimpleFunc X ℝ) : SimpleFunc X ℝ :=
  SimpleFunc.piecewise {x | 0 ≤ g x} (measurableSet_le measurable_const hg) s (-s)

private lemma signMatch_mul {X : Type*} [MeasurableSpace X]
    {g : X → ℝ} (hg : Measurable g) (s : SimpleFunc X ℝ) (x : X) :
    signMatch g hg s x * g x = s x * |g x| := by
  unfold signMatch
  rw [SimpleFunc.piecewise_apply]
  simp only [mem_setOf_eq]
  by_cases hx : 0 ≤ g x
  · rw [if_pos hx, abs_of_nonneg hx]
  · rw [if_neg hx, abs_of_neg (not_le.mp hx)]
    simp [mul_neg, neg_mul]

private lemma signMatch_enorm {X : Type*} [MeasurableSpace X]
    {g : X → ℝ} (hg : Measurable g) (s : SimpleFunc X ℝ) (x : X) :
    ‖signMatch g hg s x‖ₑ = ‖s x‖ₑ := by
  unfold signMatch
  rw [SimpleFunc.piecewise_apply]
  simp only [mem_setOf_eq]
  by_cases hx : 0 ≤ g x
  · rw [if_pos hx]
  · rw [if_neg hx]; simp

private lemma signMatch_eLpNorm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {g : X → ℝ} (hg : Measurable g) (s : SimpleFunc X ℝ) (p : ℝ≥0∞) :
    eLpNorm (signMatch g hg s) p μ = eLpNorm s p μ :=
  eLpNorm_congr_enorm_ae (Eventually.of_forall (signMatch_enorm hg s))

private lemma signMatch_support {X : Type*} [MeasurableSpace X]
    {g : X → ℝ} (hg : Measurable g) (s : SimpleFunc X ℝ) :
    Function.support (signMatch g hg s) = Function.support s := by
  ext x
  simp only [Function.mem_support, ne_eq]
  unfold signMatch
  rw [SimpleFunc.piecewise_apply]
  simp only [mem_setOf_eq]
  by_cases hx : 0 ≤ g x
  · rw [if_pos hx]
  · rw [if_neg hx]; simp

/-! ### Part 3: Hölder upper bound `dualSup μ p g ≤ eLpNorm g q μ` -/

private lemma lintegral_enorm_mul_le_eLpNorm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {p q : ℝ≥0∞} (hpq : ENNReal.HolderConjugate p q) :
    ∫⁻ x, ‖f x * g x‖ₑ ∂μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  simp_rw [enorm_mul]
  by_cases hp1 : p = 1
  · subst hp1
    have hq : q = ∞ := by
      have h := hpq.inv_add_inv_eq_one
      simp only [inv_one] at h
      have hqinv : q⁻¹ = 0 := by
        by_contra hne
        have hlt : 1 < 1 + q⁻¹ := ENNReal.lt_add_right ENNReal.one_ne_top hne
        exact hlt.ne' h
      exact ENNReal.inv_eq_zero.mp hqinv
    subst hq
    rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_exponent_top]
    calc ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ
        ≤ ∫⁻ x, ‖f x‖ₑ * eLpNormEssSup g μ ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
          gcongr
      _ = (∫⁻ x, ‖f x‖ₑ ∂μ) * eLpNormEssSup g μ := lintegral_mul_const _ hf.enorm
  · by_cases hp_top : p = ∞
    · subst hp_top
      have hq : q = 1 := by
        have h := hpq.inv_add_inv_eq_one
        simp only [ENNReal.inv_top, zero_add] at h
        exact ENNReal.inv_eq_one.mp h
      subst hq
      rw [eLpNorm_exponent_top, eLpNorm_one_eq_lintegral_enorm]
      calc ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ
          ≤ ∫⁻ x, eLpNormEssSup f μ * ‖g x‖ₑ ∂μ := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
            gcongr
        _ = eLpNormEssSup f μ * ∫⁻ x, ‖g x‖ₑ ∂μ := lintegral_const_mul _ hg.enorm
    · have hp0 : p ≠ 0 := hpq.ne_zero
      have hq0 : q ≠ 0 := hpq.symm.ne_zero
      have hq_top : q ≠ ∞ := by
        intro hqt; subst hqt
        have h := hpq.inv_add_inv_eq_one
        simp only [ENNReal.inv_top, add_zero] at h
        exact hp1 (ENNReal.inv_eq_one.mp h)
      have hconj : Real.HolderConjugate p.toReal q.toReal := by
        have h1 := hpq.inv_add_inv_eq_one
        have hpinv_ne : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hp0
        have hqinv_ne : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hq0
        have hsum : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by
          have := congr_arg ENNReal.toReal h1
          rw [ENNReal.toReal_add hpinv_ne hqinv_ne, ENNReal.toReal_inv, ENNReal.toReal_inv,
              ENNReal.toReal_one] at this
          exact this
        have hp_gt1 : 1 < p.toReal := by
          have hqinv_pos : 0 < q.toReal⁻¹ := inv_pos.mpr (ENNReal.toReal_pos hq0 hq_top)
          have hpinv_lt : p.toReal⁻¹ < 1 := by linarith
          have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
          exact (inv_lt_one₀ hp_pos).mp hpinv_lt
        exact Real.holderConjugate_iff.mpr ⟨hp_gt1, by simpa [one_div] using hsum⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hp_top, eLpNorm_eq_lintegral_rpow_enorm hq0 hq_top]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hf.enorm.aemeasurable hg.enorm.aemeasurable

/-! ### Part 4: Existence of a normalized simple function on a positive finite-measure set -/

private lemma exists_norm_one_on_set {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {g : X → ℝ} (hg : Measurable g) {A : Set X} (hA_meas : MeasurableSet A)
    (hA_pos : 0 < μ A) (hA_fin : μ A < ∞) {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    ∃ f : SimpleFunc X ℝ, μ (Function.support f) < ∞ ∧ eLpNorm f p μ = 1 ∧
      DefinedIntegral μ (fun x => f x * g x) := by
  by_cases hp_top : p = ∞
  · subst hp_top
    let s : SimpleFunc X ℝ := SimpleFunc.piecewise A hA_meas (SimpleFunc.const X 1) 0
    refine ⟨signMatch g hg s, ?_, ?_, ?_⟩
    · rw [signMatch_support]
      refine lt_of_le_of_lt (measure_mono ?_) hA_fin
      intro x hx
      simp only [Function.mem_support, s, SimpleFunc.piecewise_apply, SimpleFunc.const_apply,
        SimpleFunc.coe_zero, Pi.zero_apply] at hx
      by_contra hnot; rw [if_neg hnot] at hx; exact hx rfl
    · rw [signMatch_eLpNorm, eLpNorm_exponent_top]
      apply le_antisymm
      · refine essSup_le_of_ae_le 1 (Eventually.of_forall fun x => ?_)
        change ‖SimpleFunc.piecewise A hA_meas (SimpleFunc.const X 1) 0 x‖ₑ ≤ 1
        rw [SimpleFunc.piecewise_apply]; split_ifs <;> simp
      · by_contra hlt
        push_neg at hlt
        have hae := ae_le_eLpNormEssSup (f := (s : X → ℝ)) (μ := μ)
        have hzero : μ A = 0 := by
          have hsub : A ⊆ {x | ¬ (‖(s : X → ℝ) x‖ₑ ≤ eLpNormEssSup (s : X → ℝ) μ)} := by
            intro x hx
            change ¬ (‖SimpleFunc.piecewise A hA_meas (SimpleFunc.const X 1) 0 x‖ₑ ≤
              eLpNormEssSup (s : X → ℝ) μ)
            rw [SimpleFunc.piecewise_apply, if_pos hx]; simp [not_le.mpr hlt]
          exact measure_mono_null hsub hae
        exact hA_pos.ne' hzero
    · refine definedIntegral_of_nonneg μ fun x => ?_
      rw [signMatch_mul]
      refine mul_nonneg ?_ (abs_nonneg _)
      change 0 ≤ SimpleFunc.piecewise A hA_meas (SimpleFunc.const X 1) 0 x
      rw [SimpleFunc.piecewise_apply]; split_ifs <;> norm_num
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    let c : ℝ := (μ A).toReal ^ (-(1 / p.toReal))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (ENNReal.toReal_pos hA_pos.ne' hA_fin.ne) _
    let s : SimpleFunc X ℝ := SimpleFunc.piecewise A hA_meas (SimpleFunc.const X c) 0
    refine ⟨signMatch g hg s, ?_, ?_, ?_⟩
    · rw [signMatch_support]
      refine lt_of_le_of_lt (measure_mono ?_) hA_fin
      intro x hx
      simp only [Function.mem_support, s, SimpleFunc.piecewise_apply, SimpleFunc.const_apply,
        SimpleFunc.coe_zero, Pi.zero_apply] at hx
      by_contra hnot; rw [if_neg hnot] at hx; exact hx rfl
    · rw [signMatch_eLpNorm, eLpNorm_eq_lintegral_rpow_enorm hp0 hp_top]
      have hfn : (fun x => ‖(s : X → ℝ) x‖ₑ ^ p.toReal) =
          A.indicator (fun _ => (ENNReal.ofReal c) ^ p.toReal) := by
        classical
        ext x
        change ‖SimpleFunc.piecewise A hA_meas (SimpleFunc.const X c) 0 x‖ₑ ^ p.toReal = _
        rw [SimpleFunc.piecewise_apply, Set.indicator_apply]
        by_cases hx : x ∈ A
        · rw [if_pos hx, if_pos hx, SimpleFunc.const_apply, Real.enorm_eq_ofReal hc_pos.le]
        · rw [if_neg hx, if_neg hx]; simp [ENNReal.zero_rpow_of_pos hp_pos]
      rw [hfn, lintegral_indicator hA_meas, lintegral_const, Measure.restrict_apply_univ]
      have h1 : (ENNReal.ofReal c) ^ p.toReal = (μ A)⁻¹ := by
        rw [ENNReal.ofReal_rpow_of_pos hc_pos]
        dsimp [c]
        rw [← Real.rpow_mul (ENNReal.toReal_nonneg), neg_mul, one_div_mul_cancel hp_pos.ne',
            Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hA_pos.ne' hA_fin.ne),
            ENNReal.ofReal_toReal hA_fin.ne]
      rw [h1, ENNReal.inv_mul_cancel hA_pos.ne' hA_fin.ne, ENNReal.one_rpow]
    · refine definedIntegral_of_nonneg μ fun x => ?_
      rw [signMatch_mul]
      refine mul_nonneg ?_ (abs_nonneg _)
      change 0 ≤ SimpleFunc.piecewise A hA_meas (SimpleFunc.const X c) 0 x
      rw [SimpleFunc.piecewise_apply]; split_ifs <;> simp [hc_pos.le]

end OMA_mo_356844_Proof

open OMA_mo_356844_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_356844.main := by
  classical
  intro X _ μ g hg hsig p q hpq
  rcases hsig with ⟨E, hE_mono, hE_prop, hsupp_sub⟩
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n => (hE_prop n).1
  have hE_fin : ∀ n, μ (E n) < ∞ := fun n => (hE_prop n).2
  have hp0 : p ≠ 0 := hpq.ne_zero
  have hq0 : q ≠ 0 := hpq.symm.ne_zero
  -- Wait: fix absIntegral_le_lintegral_enorm measurability inline? Let's prove it directly for measurable h!
  have hdual_le : dualSup μ p g ≤ eLpNorm g q μ := by
    unfold dualSup
    refine iSup_le fun f => iSup_le fun _ => iSup_le fun hfp => iSup_le fun _ => ?_
    have hfg_meas : Measurable (fun x => f x * g x) := f.measurable.mul hg
    -- Prove absIntegral (f * g) ≤ ∫⁻ ‖f * g‖ₑ directly using hfg_meas
    have habs_le : absIntegral μ (fun x => f x * g x) ≤ ∫⁻ x, ‖f x * g x‖ₑ ∂μ := by
      unfold absIntegral
      set h : X → ℝ := fun x => f x * g x
      have hpos_le : positiveIntegral μ h ≤ ∫⁻ x, ‖h x‖ₑ ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      have hneg_le : positiveIntegral μ (-h) ≤ ∫⁻ x, ‖h x‖ₑ ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
      by_cases htop : positiveIntegral μ h = ∞ ∨ positiveIntegral μ (-h) = ∞
      · rw [if_pos htop]
        rcases htop with hp | hn
        · rw [hp] at hpos_le; exact hpos_le
        · rw [hn] at hneg_le; exact hneg_le
      · rw [if_neg htop]
        push_neg at htop
        have htri : |(positiveIntegral μ h).toReal - (positiveIntegral μ (-h)).toReal| ≤
            (positiveIntegral μ h).toReal + (positiveIntegral μ (-h)).toReal := by
          calc |(positiveIntegral μ h).toReal - (positiveIntegral μ (-h)).toReal|
              ≤ |(positiveIntegral μ h).toReal| + |(positiveIntegral μ (-h)).toReal| := abs_sub _ _
            _ = (positiveIntegral μ h).toReal + (positiveIntegral μ (-h)).toReal := by
                rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
        calc ENNReal.ofReal |(positiveIntegral μ h).toReal - (positiveIntegral μ (-h)).toReal|
            ≤ ENNReal.ofReal ((positiveIntegral μ h).toReal + (positiveIntegral μ (-h)).toReal) :=
              ENNReal.ofReal_le_ofReal htri
          _ = positiveIntegral μ h + positiveIntegral μ (-h) := by
              rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
                  ENNReal.ofReal_toReal htop.1, ENNReal.ofReal_toReal htop.2]
          _ = ∫⁻ x, (ENNReal.ofReal (h x) + ENNReal.ofReal (-h x)) ∂μ := by
              unfold positiveIntegral
              exact (lintegral_add_left hfg_meas.ennreal_ofReal _).symm
          _ = ∫⁻ x, ‖h x‖ₑ ∂μ := by
              refine lintegral_congr fun x => ?_
              rw [Real.enorm_eq_ofReal_abs]
              rcases le_total 0 (h x) with hx | hx
              · rw [abs_of_nonneg hx, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hx), add_zero]
              · rw [abs_of_nonpos hx, ENNReal.ofReal_eq_zero.mpr hx, zero_add]
    calc absIntegral μ (fun x => f x * g x)
        ≤ ∫⁻ x, ‖f x * g x‖ₑ ∂μ := habs_le
      _ ≤ eLpNorm f p μ * eLpNorm g q μ := lintegral_enorm_mul_le_eLpNorm μ f.measurable hg hpq
      _ = eLpNorm g q μ := by rw [hfp, one_mul]
  -- Lower bound: eLpNorm g q μ ≤ dualSup μ p g
  have hle_dual : eLpNorm g q μ ≤ dualSup μ p g := by
    by_cases hq_top : q = ∞
    · -- Case q = ∞, p = 1
      subst hq_top
      have hp1 : p = 1 := by
        have h := hpq.inv_add_inv_eq_one
        simp only [ENNReal.inv_top, add_zero] at h
        exact ENNReal.inv_eq_one.mp h
      subst hp1
      rw [eLpNorm_exponent_top]
      by_contra hlt_sup
      push_neg at hlt_sup
      obtain ⟨c, hc_gt, hc⟩ := exists_between hlt_sup
      have hB_pos : μ {x | c < ‖g x‖ₑ} ≠ 0 := by
        intro h0
        have hae : ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ c := by
          rw [ae_iff]; simpa only [not_le] using h0
        exact not_le.mpr hc (essSup_le_of_ae_le c hae)
      have hB_sub : {x | c < ‖g x‖ₑ} ⊆ ⋃ n, E n := fun x hx =>
        hsupp_sub (by
          change g x ≠ 0
          intro hgx; simp only [mem_setOf_eq, hgx, enorm_zero] at hx; exact not_lt_zero' hx)
      have hex_n : ∃ n, μ ({x | c < ‖g x‖ₑ} ∩ E n) ≠ 0 := by
        by_contra hall
        push_neg at hall
        have h0 : μ {x | c < ‖g x‖ₑ} = 0 := by
          have heq : {x | c < ‖g x‖ₑ} = ⋃ n, ({x | c < ‖g x‖ₑ} ∩ E n) := by
            ext x; simp only [mem_iUnion, mem_inter_iff]
            exact ⟨fun hx => let ⟨n, hn⟩ := mem_iUnion.mp (hB_sub hx); ⟨n, hx, hn⟩, fun ⟨_, hx, _⟩ => hx⟩
          rw [heq]
          exact measure_iUnion_null hall
        exact hB_pos h0
      obtain ⟨n, hn_pos⟩ := hex_n
      set A := {x | c < ‖g x‖ₑ} ∩ E n
      have hA_meas : MeasurableSet A := (measurableSet_lt measurable_const hg.enorm).inter (hE_meas n)
      have hA_fin : μ A < ∞ := lt_of_le_of_lt (measure_mono inter_subset_right) (hE_fin n)
      have hA_pos : 0 < μ A := pos_iff_ne_zero.mpr hn_pos
      let invA : ℝ := (μ A).toReal⁻¹
      have hinvA_pos : 0 < invA := inv_pos.mpr (ENNReal.toReal_pos hn_pos hA_fin.ne)
      let s : SimpleFunc X ℝ := SimpleFunc.piecewise A hA_meas (SimpleFunc.const X invA) 0
      let f : SimpleFunc X ℝ := signMatch g hg s
      have hf_supp : μ (Function.support f) < ∞ := by
        rw [signMatch_support]
        refine lt_of_le_of_lt (measure_mono ?_) hA_fin
        intro x hx
        simp only [Function.mem_support, s, SimpleFunc.piecewise_apply, SimpleFunc.const_apply,
          SimpleFunc.coe_zero, Pi.zero_apply] at hx
        by_contra hnot; rw [if_neg hnot] at hx; exact hx rfl
      have hf_norm : eLpNorm f 1 μ = 1 := by
        rw [signMatch_eLpNorm, eLpNorm_one_eq_lintegral_enorm]
        have hfn : (fun x => ‖(s : X → ℝ) x‖ₑ) = A.indicator (fun _ => ENNReal.ofReal invA) := by
          ext x
          change ‖SimpleFunc.piecewise A hA_meas (SimpleFunc.const X invA) 0 x‖ₑ = _
          rw [SimpleFunc.piecewise_apply, Set.indicator_apply]
          by_cases hx : x ∈ A
          · rw [if_pos hx, if_pos hx, SimpleFunc.const_apply, Real.enorm_eq_ofReal hinvA_pos.le]
          · rw [if_neg hx, if_neg hx]; simp
        rw [hfn, lintegral_indicator hA_meas, lintegral_const, Measure.restrict_apply_univ]
        rw [show ENNReal.ofReal invA = (μ A)⁻¹ by
          dsimp [invA]
          rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hn_pos hA_fin.ne),
              ENNReal.ofReal_toReal hA_fin.ne]]
        exact ENNReal.inv_mul_cancel hn_pos hA_fin.ne
      have hf_nn : ∀ x, 0 ≤ f x * g x := fun x => by
        rw [signMatch_mul]
        refine mul_nonneg ?_ (abs_nonneg _)
        change 0 ≤ SimpleFunc.piecewise A hA_meas (SimpleFunc.const X invA) 0 x
        rw [SimpleFunc.piecewise_apply]; split_ifs <;> simp [hinvA_pos.le]
      have hf_def : DefinedIntegral μ (fun x => f x * g x) := definedIntegral_of_nonneg μ hf_nn
      have hf_val : c ≤ absIntegral μ (fun x => f x * g x) := by
        rw [absIntegral_of_nonneg μ hf_nn]
        have h1 : ∀ x, A.indicator (fun _ => (μ A)⁻¹ * c) x ≤ ENNReal.ofReal (f x * g x) := by
          intro x
          rw [Set.indicator_apply, signMatch_mul]
          by_cases hx : x ∈ A
          · rw [if_pos hx]
            change _ ≤ ENNReal.ofReal (SimpleFunc.piecewise A hA_meas (SimpleFunc.const X invA) 0 x * |g x|)
            rw [SimpleFunc.piecewise_apply, if_pos hx, SimpleFunc.const_apply]
            rw [ENNReal.ofReal_mul hinvA_pos.le, ← Real.enorm_eq_ofReal_abs]
            rw [show ENNReal.ofReal invA = (μ A)⁻¹ by
              dsimp [invA]
              rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hn_pos hA_fin.ne),
                  ENNReal.ofReal_toReal hA_fin.ne]]
            have hx1 : c ≤ ‖g x‖ₑ := hx.1.le
            gcongr
          · rw [if_neg hx]; exact bot_le
        calc c = (μ A)⁻¹ * c * μ A := by
              rw [mul_comm (μ A)⁻¹ c, mul_assoc, ENNReal.inv_mul_cancel hn_pos hA_fin.ne, mul_one]
          _ = ∫⁻ x, A.indicator (fun _ => (μ A)⁻¹ * c) x ∂μ := by
              rw [lintegral_indicator hA_meas, lintegral_const, Measure.restrict_apply_univ]
          _ ≤ ∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ := lintegral_mono h1
      have hc_le : c ≤ dualSup μ 1 g := by
        unfold dualSup
        refine hf_val.trans (le_trans ?_ (le_iSup _ f))
        refine le_trans ?_ (le_iSup _ hf_supp)
        refine le_trans ?_ (le_iSup _ hf_norm)
        exact le_iSup (fun _ : DefinedIntegral μ (fun x => f x * g x) => absIntegral μ (fun x => f x * g x)) hf_def
      exact not_le.mpr hc_gt hc_le
    · by_cases hq1 : q = 1
      · -- Case q = 1, p = ∞
        subst hq1
        have hp_top : p = ∞ := by
          have h := hpq.inv_add_inv_eq_one
          simp only [inv_one] at h
          have hpinv : p⁻¹ = 0 := by
            by_contra hne
            have hlt : 1 < 1 + p⁻¹ := ENNReal.lt_add_right ENNReal.one_ne_top hne
            rw [add_comm] at hlt
            exact hlt.ne' h
          exact ENNReal.inv_eq_zero.mp hpinv
        subst hp_top
        rw [eLpNorm_one_eq_lintegral_enorm]
        have hmct : ∫⁻ x, ‖g x‖ₑ ∂μ = ⨆ n : ℕ, ∫⁻ x in E n, ‖g x‖ₑ ∂μ := by
          have hfn : ∀ x, ‖g x‖ₑ = ⨆ n : ℕ, (E n).indicator (fun x => ‖g x‖ₑ) x := by
            intro x
            apply le_antisymm
            · by_cases hgx : g x = 0
              · simp [hgx]
              · obtain ⟨n, hn⟩ := mem_iUnion.mp (hsupp_sub hgx)
                refine le_iSup_of_le n ?_
                rw [Set.indicator_of_mem hn]
            · refine iSup_le fun n => Set.indicator_le_self (E n) (fun x => ‖g x‖ₑ) x
          rw [lintegral_congr hfn]
          rw [lintegral_iSup (fun n => hg.enorm.indicator (hE_meas n))
            (fun i j hij x => Set.indicator_le_indicator_of_subset (hE_mono hij) (fun _ => bot_le) x)]
          simp_rw [lintegral_indicator (hE_meas _)]
        rw [hmct]
        refine iSup_le fun n => ?_
        by_cases hEn0 : μ (E n) = 0
        · rw [Measure.restrict_eq_zero.mpr hEn0, lintegral_zero_measure]; exact bot_le
        · let s : SimpleFunc X ℝ := SimpleFunc.piecewise (E n) (hE_meas n) (SimpleFunc.const X 1) 0
          let f : SimpleFunc X ℝ := signMatch g hg s
          have hf_supp : μ (Function.support f) < ∞ := by
            rw [signMatch_support]
            refine lt_of_le_of_lt (measure_mono ?_) (hE_fin n)
            intro x hx
            simp only [Function.mem_support, s, SimpleFunc.piecewise_apply, SimpleFunc.const_apply,
              SimpleFunc.coe_zero, Pi.zero_apply] at hx
            by_contra hnot; rw [if_neg hnot] at hx; exact hx rfl
          have hf_norm : eLpNorm f ∞ μ = 1 := by
            rw [signMatch_eLpNorm, eLpNorm_exponent_top]
            apply le_antisymm
            · refine essSup_le_of_ae_le 1 (Eventually.of_forall fun x => ?_)
              change ‖SimpleFunc.piecewise (E n) (hE_meas n) (SimpleFunc.const X 1) 0 x‖ₑ ≤ 1
              rw [SimpleFunc.piecewise_apply]; split_ifs <;> simp
            · by_contra hlt; push_neg at hlt
              have hae := ae_le_eLpNormEssSup (f := (s : X → ℝ)) (μ := μ)
              have hsub : E n ⊆ {x | ¬ (‖(s : X → ℝ) x‖ₑ ≤ eLpNormEssSup (s : X → ℝ) μ)} := by
                intro x hx
                change ¬ (‖SimpleFunc.piecewise (E n) (hE_meas n) (SimpleFunc.const X 1) 0 x‖ₑ ≤
                  eLpNormEssSup (s : X → ℝ) μ)
                rw [SimpleFunc.piecewise_apply, if_pos hx]; simp [not_le.mpr hlt]
              exact hEn0 (measure_mono_null hsub hae)
          have hf_nn : ∀ x, 0 ≤ f x * g x := fun x => by
            rw [signMatch_mul]
            refine mul_nonneg ?_ (abs_nonneg _)
            change 0 ≤ SimpleFunc.piecewise (E n) (hE_meas n) (SimpleFunc.const X 1) 0 x
            rw [SimpleFunc.piecewise_apply]; split_ifs <;> norm_num
          have hf_def : DefinedIntegral μ (fun x => f x * g x) := definedIntegral_of_nonneg μ hf_nn
          have hf_val : ∫⁻ x in E n, ‖g x‖ₑ ∂μ = absIntegral μ (fun x => f x * g x) := by
            rw [absIntegral_of_nonneg μ hf_nn, ← lintegral_indicator (hE_meas n)]
            refine lintegral_congr fun x => ?_
            rw [signMatch_mul, Set.indicator_apply]
            change _ = ENNReal.ofReal
              (SimpleFunc.piecewise (E n) (hE_meas n) (SimpleFunc.const X 1) 0 x * |g x|)
            rw [SimpleFunc.piecewise_apply]
            by_cases hx : x ∈ E n
            · rw [if_pos hx, if_pos hx, SimpleFunc.const_apply, one_mul, Real.enorm_eq_ofReal_abs]
            · rw [if_neg hx, if_neg hx]; simp
          rw [hf_val]
          unfold dualSup
          refine le_trans ?_ (le_iSup _ f)
          refine le_trans ?_ (le_iSup _ hf_supp)
          refine le_trans ?_ (le_iSup _ hf_norm)
          exact le_iSup (fun _ : DefinedIntegral μ (fun x => f x * g x) => absIntegral μ (fun x => f x * g x)) hf_def
      · -- Case 1 < q < ∞, 1 < p < ∞
        have hp_top : p ≠ ∞ := by
          intro hpt; subst hpt
          have h := hpq.inv_add_inv_eq_one
          simp only [ENNReal.inv_top, zero_add] at h
          exact hq1 (ENNReal.inv_eq_one.mp h)
        have hconj : Real.HolderConjugate p.toReal q.toReal := by
          have h1 := hpq.inv_add_inv_eq_one
          have hpinv_ne : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hp0
          have hqinv_ne : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hq0
          have hsum : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by
            have := congr_arg ENNReal.toReal h1
            rw [ENNReal.toReal_add hpinv_ne hqinv_ne, ENNReal.toReal_inv, ENNReal.toReal_inv,
                ENNReal.toReal_one] at this
            exact this
          have hp_gt1 : 1 < p.toReal := by
            have hqinv_pos : 0 < q.toReal⁻¹ := inv_pos.mpr (ENNReal.toReal_pos hq0 hq_top)
            have hpinv_lt : p.toReal⁻¹ < 1 := by linarith
            have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
            exact (inv_lt_one₀ hp_pos).mp hpinv_lt
          exact Real.holderConjugate_iff.mpr ⟨hp_gt1, by simpa [one_div] using hsum⟩
        have hp_gt1 : 1 < p.toReal := hconj.lt
        have hq_gt1 : 1 < q.toReal := hconj.symm.lt
        have hp_pos : 0 < p.toReal := by linarith
        have hq_pos : 0 < q.toReal := by linarith
        rw [eLpNorm_eq_lintegral_rpow_enorm hq0 hq_top]
        -- Approximate ‖g x‖ₑ from below by simple functions supported on E k
        let a : ℕ → SimpleFunc X ℝ≥0∞ := SimpleFunc.eapprox (fun x => ‖g x‖ₑ)
        have ha_le : ∀ k x, a k x ≤ ‖g x‖ₑ := fun k x =>
          (le_iSup (fun n => a n x) k).trans_eq (SimpleFunc.iSup_eapprox_apply hg.enorm x)
        let s : ℕ → SimpleFunc X ℝ := fun k =>
          SimpleFunc.piecewise (E k) (hE_meas k) ((a k).map ENNReal.toReal) 0
        have hs_nn : ∀ k x, 0 ≤ s k x := fun k x => by
          dsimp [s, Set.piecewise]; split_ifs
          · exact ENNReal.toReal_nonneg
          · exact le_refl 0
        have hs_le : ∀ k x, ENNReal.ofReal (s k x) ≤ ‖g x‖ₑ := fun k x => by
          dsimp [s, Set.piecewise]; split_ifs
          · have hle : a k x ≤ ‖g x‖ₑ := ha_le k x
            have hfin : a k x ≠ ∞ := ne_top_of_le_ne_top enorm_ne_top hle
            rwa [ENNReal.ofReal_toReal hfin]
          · simp
        have hs_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → ∀ x, ENNReal.ofReal (s i x) ≤ ENNReal.ofReal (s j x) := by
          intro i j hij x
          dsimp [s, Set.piecewise]
          by_cases hxi : x ∈ E i
          · rw [if_pos hxi, if_pos (hE_mono hij hxi)]
            have h1 : a i x ≤ a j x := SimpleFunc.monotone_eapprox (fun x => ‖g x‖ₑ) hij x
            have hfin_i : a i x ≠ ∞ := ne_top_of_le_ne_top enorm_ne_top (ha_le i x)
            have hfin_j : a j x ≠ ∞ := ne_top_of_le_ne_top enorm_ne_top (ha_le j x)
            rwa [ENNReal.ofReal_toReal hfin_i, ENNReal.ofReal_toReal hfin_j]
          · rw [if_neg hxi]; simp
        have hs_sup : ∀ x, (⨆ k : ℕ, ENNReal.ofReal (s k x) ^ q.toReal) = ‖g x‖ₑ ^ q.toReal := by
          intro x
          apply le_antisymm
          · exact iSup_le fun k => ENNReal.rpow_le_rpow (hs_le k x) hq_pos.le
          · by_cases hgx : g x = 0
            · simp [hgx, ENNReal.zero_rpow_of_pos hq_pos]
            · obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp (hsupp_sub hgx)
              have hsup_a : ⨆ k : ℕ, a k x = ‖g x‖ₑ :=
                SimpleFunc.iSup_eapprox_apply hg.enorm x
              rw [← hsup_a]
              have hle_sup : ⨆ k : ℕ, a k x ≤ ⨆ k : ℕ, ENNReal.ofReal (s k x) := by
                refine iSup_le fun k => ?_
                refine le_iSup_of_le (max k n₀) ?_
                dsimp [s, Set.piecewise]; rw [if_pos (hE_mono (le_max_right k n₀) hn₀)]
                have hfin : a (max k n₀) x ≠ ∞ :=
                  ne_top_of_le_ne_top enorm_ne_top (ha_le _ x)
                rw [ENNReal.ofReal_toReal hfin]
                exact SimpleFunc.monotone_eapprox _ (le_max_left k n₀) x
              calc (⨆ k : ℕ, a k x) ^ q.toReal
                  ≤ (⨆ k : ℕ, ENNReal.ofReal (s k x)) ^ q.toReal :=
                    ENNReal.rpow_le_rpow hle_sup hq_pos.le
                _ = ⨆ k : ℕ, ENNReal.ofReal (s k x) ^ q.toReal := by
                    apply le_antisymm
                    · by_contra hlt; push_neg at hlt
                      have h1 : (⨆ k : ℕ, ENNReal.ofReal (s k x)) ≤
                          (⨆ k : ℕ, ENNReal.ofReal (s k x) ^ q.toReal) ^ (1 / q.toReal) := by
                        refine iSup_le fun k => ?_
                        calc ENNReal.ofReal (s k x)
                            = (ENNReal.ofReal (s k x) ^ q.toReal) ^ (1 / q.toReal) := by
                              rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
                          _ ≤ (⨆ j : ℕ, ENNReal.ofReal (s j x) ^ q.toReal) ^ (1 / q.toReal) :=
                              ENNReal.rpow_le_rpow (le_iSup (fun j => ENNReal.ofReal (s j x) ^ q.toReal) k)
                                (by positivity)
                      have h2 := ENNReal.rpow_le_rpow h1 hq_pos.le
                      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at h2
                      exact not_le.mpr hlt h2
                    · exact iSup_le fun k => ENNReal.rpow_le_rpow
                        (le_iSup (fun j => ENNReal.ofReal (s j x)) k) hq_pos.le
        have hmct : ∫⁻ x, ‖g x‖ₑ ^ q.toReal ∂μ = ⨆ k : ℕ, ∫⁻ x, ENNReal.ofReal (s k x) ^ q.toReal ∂μ := by
          simp_rw [← hs_sup]
          exact lintegral_iSup (fun k => ((s k).measurable.ennreal_ofReal).pow_const q.toReal)
            (fun i j hij x => ENNReal.rpow_le_rpow (hs_mono hij x) hq_pos.le)
        rw [hmct]
        -- Show (⨆ k, I k) ^ (1/q) ≤ dualSup
        have hrpow_le : (⨆ k : ℕ, ∫⁻ x, ENNReal.ofReal (s k x) ^ q.toReal ∂μ) ^ (1 / q.toReal) ≤
            ⨆ k : ℕ, (∫⁻ x, ENNReal.ofReal (s k x) ^ q.toReal ∂μ) ^ (1 / q.toReal) := by
          by_contra hlt; push_neg at hlt
          have h1 : (⨆ k : ℕ, ∫⁻ x, ENNReal.ofReal (s k x) ^ q.toReal ∂μ) ≤
              (⨆ k : ℕ, (∫⁻ x, ENNReal.ofReal (s k x) ^ q.toReal ∂μ) ^ (1 / q.toReal)) ^ q.toReal := by
            refine iSup_le fun k => ?_
            calc ∫⁻ x, ENNReal.ofReal (s k x) ^ q.toReal ∂μ
                = ((∫⁻ x, ENNReal.ofReal (s k x) ^ q.toReal ∂μ) ^ (1 / q.toReal)) ^ q.toReal := by
                  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
              _ ≤ (⨆ j : ℕ, (∫⁻ x, ENNReal.ofReal (s j x) ^ q.toReal ∂μ) ^ (1 / q.toReal)) ^ q.toReal :=
                  ENNReal.rpow_le_rpow
                    (le_iSup (fun j : ℕ => (∫⁻ x, ENNReal.ofReal (s j x) ^ q.toReal ∂μ) ^ (1 / q.toReal)) k)
                    hq_pos.le
          have h2 := ENNReal.rpow_le_rpow h1 (show 0 ≤ 1 / q.toReal by positivity)
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at h2
          exact not_le.mpr hlt h2
        refine hrpow_le.trans (iSup_le fun k => ?_)
        set Ik := ∫⁻ x, ENNReal.ofReal (s k x) ^ q.toReal ∂μ
        by_cases hIk0 : Ik = 0
        · rw [hIk0, ENNReal.zero_rpow_of_pos (by positivity)]; exact bot_le
        · have hIk_fin : Ik < ∞ := by
            obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, s k x ≤ M := by
              rcases (s k).range.eq_empty_or_nonempty with hemp | hne
              · refine ⟨0, fun x => ?_⟩
                exact absurd ((s k).mem_range_self x) (by simp [hemp])
              · exact ⟨(s k).range.max' hne, fun x => Finset.le_max' _ _ ((s k).mem_range_self x)⟩
            have hle_ind : ∀ x, ENNReal.ofReal (s k x) ^ q.toReal ≤
                (E k).indicator (fun _ => ENNReal.ofReal (max M 0) ^ q.toReal) x := by
              intro x
              rw [Set.indicator_apply]
              by_cases hx : x ∈ E k
              · rw [if_pos hx]
                exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ((hM x).trans (le_max_left _ _))) hq_pos.le
              · rw [if_neg hx]
                have hs0 : s k x = 0 := by dsimp [s, Set.piecewise]; rw [if_neg hx]
                rw [hs0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hq_pos]
            calc Ik ≤ ∫⁻ x, (E k).indicator (fun _ => ENNReal.ofReal (max M 0) ^ q.toReal) x ∂μ :=
                  lintegral_mono hle_ind
              _ = ENNReal.ofReal (max M 0) ^ q.toReal * μ (E k) := by
                  rw [lintegral_indicator (hE_meas k), lintegral_const, Measure.restrict_apply_univ]
              _ < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top) (hE_fin k)
          have hIk_pos : 0 < Ik := pos_iff_ne_zero.mpr hIk0
          have hIp_fin : Ik ^ (1 / p.toReal) ≠ ∞ :=
            (ENNReal.rpow_lt_top_of_nonneg (by positivity) hIk_fin.ne).ne
          have hIp_pos : 0 < Ik ^ (1 / p.toReal) := ENNReal.rpow_pos hIk_pos hIk_fin.ne
          let ck : ℝ := (Ik ^ (1 / p.toReal)).toReal⁻¹
          have hck_pos : 0 < ck := inv_pos.mpr (ENNReal.toReal_pos hIp_pos.ne' hIp_fin)
          have hck_ofReal : ENNReal.ofReal ck = (Ik ^ (1 / p.toReal))⁻¹ := by
            dsimp [ck]
            rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hIp_pos.ne' hIp_fin),
                ENNReal.ofReal_toReal hIp_fin]
          let tk : SimpleFunc X ℝ := (s k).map (fun r => ck * r ^ (q.toReal - 1))
          let fk : SimpleFunc X ℝ := signMatch g hg tk
          have htk_nn : ∀ x, 0 ≤ tk x := fun x =>
            mul_nonneg hck_pos.le (Real.rpow_nonneg (hs_nn k x) _)
          have hfk_supp : μ (Function.support fk) < ∞ := by
            rw [signMatch_support]
            refine lt_of_le_of_lt (measure_mono ?_) (hE_fin k)
            intro x hx
            simp only [Function.mem_support, tk, SimpleFunc.coe_map, Function.comp_apply] at hx
            by_contra hnot
            have hs0 : s k x = 0 := by dsimp [s, Set.piecewise]; rw [if_neg hnot]
            rw [hs0, Real.zero_rpow (by linarith), mul_zero] at hx
            exact hx rfl
          have hqp_rel : (q.toReal - 1) * p.toReal = q.toReal := by
            have := hconj.inv_add_inv_eq_one
            field_simp [hp_pos.ne', hq_pos.ne'] at this ⊢
            linarith
          have hfk_norm : eLpNorm fk p μ = 1 := by
            rw [signMatch_eLpNorm, eLpNorm_eq_lintegral_rpow_enorm hp0 hp_top]
            have hfn : ∀ x, ‖(tk : X → ℝ) x‖ₑ ^ p.toReal =
                Ik⁻¹ * ENNReal.ofReal (s k x) ^ q.toReal := by
              intro x
              rw [Real.enorm_eq_ofReal (htk_nn x)]
              dsimp [tk]
              rw [ENNReal.ofReal_mul hck_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
                  hck_ofReal, ENNReal.inv_rpow, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
                  ENNReal.rpow_one, ← ENNReal.ofReal_rpow_of_nonneg (hs_nn k x) (by linarith),
                  ← ENNReal.rpow_mul, hqp_rel]
            rw [lintegral_congr hfn]
            rw [lintegral_const_mul _ (((s k).measurable.ennreal_ofReal).pow_const q.toReal)]
            change (Ik⁻¹ * Ik) ^ (1 / p.toReal) = 1
            rw [ENNReal.inv_mul_cancel hIk0 hIk_fin.ne, ENNReal.one_rpow]
          have hfk_nn : ∀ x, 0 ≤ fk x * g x := fun x => by
            rw [signMatch_mul]; exact mul_nonneg (htk_nn x) (abs_nonneg _)
          have hfk_def : DefinedIntegral μ (fun x => fk x * g x) := definedIntegral_of_nonneg μ hfk_nn
          have hfk_val : Ik ^ (1 / q.toReal) ≤ absIntegral μ (fun x => fk x * g x) := by
            rw [absIntegral_of_nonneg μ hfk_nn]
            have hpt : ∀ x, (Ik ^ (1 / p.toReal))⁻¹ * ENNReal.ofReal (s k x) ^ q.toReal ≤
                ENNReal.ofReal (fk x * g x) := by
              intro x
              rw [signMatch_mul, ENNReal.ofReal_mul (htk_nn x), ← Real.enorm_eq_ofReal_abs]
              dsimp [tk]
              rw [ENNReal.ofReal_mul hck_pos.le, hck_ofReal,
                  ← ENNReal.ofReal_rpow_of_nonneg (hs_nn k x) (by linarith), mul_assoc]
              have hle_g : ENNReal.ofReal (s k x) ^ q.toReal ≤
                  ENNReal.ofReal (s k x) ^ (q.toReal - 1) * ‖g x‖ₑ := by
                by_cases hs0 : s k x = 0
                · simp [hs0, ENNReal.zero_rpow_of_pos hq_pos]
                · have hs_pos : 0 < s k x := lt_of_le_of_ne (hs_nn k x) (Ne.symm hs0)
                  have hof_pos : ENNReal.ofReal (s k x) ≠ 0 := (ENNReal.ofReal_pos.mpr hs_pos).ne'
                  calc ENNReal.ofReal (s k x) ^ q.toReal
                      = ENNReal.ofReal (s k x) ^ ((q.toReal - 1) + 1) := by ring_nf
                    _ = ENNReal.ofReal (s k x) ^ (q.toReal - 1) * ENNReal.ofReal (s k x) := by
                        rw [ENNReal.rpow_add _ _ hof_pos ENNReal.ofReal_ne_top, ENNReal.rpow_one]
                    _ ≤ ENNReal.ofReal (s k x) ^ (q.toReal - 1) * ‖g x‖ₑ := by
                        have := hs_le k x; gcongr
              gcongr
            calc Ik ^ (1 / q.toReal)
                = (Ik ^ (1 / p.toReal))⁻¹ * Ik := by
                  have hexp : 1 - 1 / p.toReal = 1 / q.toReal := by
                    have := hconj.inv_add_inv_eq_one
                    rw [one_div, one_div]; linarith
                  rw [← hexp, ENNReal.rpow_sub _ _ hIk0 hIk_fin.ne, ENNReal.rpow_one,
                      div_eq_mul_inv, mul_comm]
              _ = ∫⁻ x, (Ik ^ (1 / p.toReal))⁻¹ * ENNReal.ofReal (s k x) ^ q.toReal ∂μ := by
                  rw [lintegral_const_mul _ (((s k).measurable.ennreal_ofReal).pow_const q.toReal)]
              _ ≤ ∫⁻ x, ENNReal.ofReal (fk x * g x) ∂μ := lintegral_mono hpt
          unfold dualSup
          refine hfk_val.trans (le_trans ?_ (le_iSup _ fk))
          refine le_trans ?_ (le_iSup _ hfk_supp)
          refine le_trans ?_ (le_iSup _ hfk_norm)
          exact le_iSup (fun _ : DefinedIntegral μ (fun x => fk x * g x) => absIntegral μ (fun x => fk x * g x)) hfk_def
  refine ⟨le_antisymm hle_dual hdual_le, fun htop => ?_⟩
  -- Part 2: eLpNorm g q μ = ∞ → ∃ f, ...
  have hex_n : ∃ n, 0 < μ (E n) := by
    by_contra hall
    push_neg at hall
    have h0 : ∀ n, μ (E n) = 0 := fun n => nonpos_iff_eq_zero.mp (hall n)
    have hsupp0 : μ (Function.support g) = 0 :=
      measure_mono_null hsupp_sub (measure_iUnion_null h0)
    have hae0 : g =ᵐ[μ] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      simpa [Function.support] using hsupp0
    rw [eLpNorm_congr_ae hae0, eLpNorm_zero] at htop
    exact ENNReal.zero_ne_top htop
  obtain ⟨n, hn_pos⟩ := hex_n
  exact exists_norm_one_on_set μ hg (hE_meas n) hn_pos (hE_fin n) hp0
