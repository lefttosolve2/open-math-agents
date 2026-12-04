import OMAStatements.S_mo_477241
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace OMA.MO477241

noncomputable def g0 (δ u : ℝ) : ℝ := Set.indicator (Set.Icc 0 δ) (fun _ => (1 : ℝ)) (Int.fract u)

noncomputable def g (δ x s : ℝ) : ℝ := g0 δ (s - x)

noncomputable def cc (δ x t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, g δ x s

lemma g0_meas (δ : ℝ) : Measurable (g0 δ) :=
  (measurable_const.indicator measurableSet_Icc).comp measurable_fract

lemma g0_ii (δ a b : ℝ) : IntervalIntegrable (g0 δ) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun (g0_meas δ).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun s => ?_)
  simp only [g0, Set.indicator_apply, Real.norm_eq_abs]
  split_ifs <;> simp

lemma g_ii (δ x a b : ℝ) : IntervalIntegrable (g δ x) volume a b := by
  have := (g0_ii δ (a - x) (b - x)).comp_sub_right x
  simp only [sub_add_cancel] at this
  exact this

lemma cc_eq (δ x t : ℝ) :
    cc δ x t = (∫ u in (0 : ℝ)..(t - x), g0 δ u) - ∫ u in (0 : ℝ)..(-x), g0 δ u := by
  rw [intervalIntegral.integral_interval_sub_left (g0_ii δ _ _) (g0_ii δ _ _)]
  have := intervalIntegral.integral_comp_sub_right (g0 δ) (a := 0) (b := t) x
  simp only [zero_sub] at this
  exact this

lemma cc_cont (δ t : ℝ) : Continuous (fun x => cc δ x t) := by
  have hF := intervalIntegral.continuous_primitive (μ := volume) (g0_ii δ) 0
  simp_rw [cc_eq]
  exact (hF.comp (continuous_const.sub continuous_id)).sub (hF.comp continuous_neg)

lemma period (δ x q : ℝ) (k : ℕ) : cc δ x (k + q) - cc δ x k = cc δ x q := by
  rw [cc, cc, intervalIntegral.integral_interval_sub_left (g_ii _ _ _ _) (g_ii _ _ _ _)]
  have h1 : (∫ s in (0 : ℝ)..q, g δ x (s + k)) = ∫ s in (0 : ℝ) + k..q + k, g δ x s :=
    intervalIntegral.integral_comp_add_right _ _
  have h2 : (fun s => g δ x (s + k)) = g δ x := by
    funext s
    simp only [g, g0]
    rw [show s + (k : ℝ) - x = (s - x) + k by ring, Int.fract_add_natCast]
  rw [h2, zero_add, add_comm q] at h1
  rw [cc, h1]

lemma g_one {δ x s : ℝ} (h0 : 0 ≤ s - x) (h1 : s - x ≤ δ) (hδ : δ < 1) : g δ x s = 1 := by
  simp only [g, g0]
  rw [Int.fract_eq_self.2 ⟨h0, by linarith⟩]
  simp [Set.mem_Icc, h0, h1]

lemma g_zero_a {δ x s : ℝ} (h0 : δ < s - x) (h1 : s - x < 1) (hδ : 0 < δ) : g δ x s = 0 := by
  simp only [g, g0]
  rw [Int.fract_eq_self.2 ⟨by linarith, h1⟩]
  simp only [Set.indicator_apply, Set.mem_Icc]
  rw [if_neg]
  intro h
  linarith [h.2]

lemma g_zero_b {δ x s : ℝ} (h0 : -1 ≤ s - x) (h1 : s - x < 0) (h2 : δ < s - x + 1) :
    g δ x s = 0 := by
  have : Int.fract (s - x) = s - x + 1 := by
    rw [Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, -1, by push_cast; ring⟩
  simp only [g, g0]
  rw [this]
  simp only [Set.indicator_apply, Set.mem_Icc]
  rw [if_neg]
  intro h
  linarith [h.2]

lemma geom {δ x y : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < 1 ∧
      ((∀ s ∈ Set.Icc l r, g δ x s = 0 ∧ g δ y s = 1) ∨
        (∀ s ∈ Set.Icc l r, g δ x s = 1 ∧ g δ y s = 0)) := by
  by_cases hc : δ < y - x
  · set η := min δ ((1 - y) / 2) with hη
    have hη1 : η ≤ δ := min_le_left _ _
    have hη2 : η ≤ (1 - y) / 2 := min_le_right _ _
    have hη0 : 0 < η := lt_min hδ0 (by linarith)
    refine ⟨y, y + η, by linarith, by linarith, by linarith, Or.inl fun s hs => ⟨?_, ?_⟩⟩
    · exact g_zero_a (by linarith [hs.1]) (by linarith [hs.2]) hδ0
    · exact g_one (by linarith [hs.1]) (by linarith [hs.2]) hδ1
  · push Not at hc
    set η := min ((y - x) / 2) ((1 - δ) / 2) with hη
    have hη1 : η ≤ (y - x) / 2 := min_le_left _ _
    have hη2 : η ≤ (1 - δ) / 2 := min_le_right _ _
    have hη0 : 0 < η := lt_min (by linarith) (by linarith)
    refine ⟨y - η, y - η / 2, by linarith, by linarith, by linarith, Or.inr fun s hs => ⟨?_, ?_⟩⟩
    · exact g_one (by linarith [hs.1]) (by linarith [hs.2]) hδ1
    · exact g_zero_b (by linarith [hs.1]) (by linarith [hs.2]) (by linarith [hs.1])

noncomputable def Φ (δ x : ℝ) : ℚ → ℝ := fun q => if (0 : ℚ) < q ∧ q < 1 then cc δ x q else 0

lemma Φ_meas (δ : ℝ) : Measurable (Φ δ) := by
  refine measurable_pi_lambda _ (fun q => ?_)
  by_cases hq : (0 : ℚ) < q ∧ q < 1
  · simp only [Φ, hq, and_self, if_true]
    exact (cc_cont δ q).measurable
  · simp only [Φ, hq, if_false]
    exact measurable_const

lemma int_const_on {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (h : ∀ s ∈ Set.Icc a b, f s = c) :
    ∫ s in a..b, f s = (b - a) * c := by
  rw [intervalIntegral.integral_congr (g := fun _ => c)]
  · simp
  · intro s hs
    rw [Set.uIcc_of_le hab] at hs
    exact h s hs

lemma key {δ x y : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : 0 < x) (hxy : x < y) (hy : y < 1)
    (h : Φ δ x = Φ δ y) : False := by
  obtain ⟨l, r, hl, hlr, hr, hcase⟩ := geom hδ0 hδ1 hx hxy hy
  obtain ⟨a, hla, har⟩ := exists_rat_btwn hlr
  obtain ⟨b, hab, hbr⟩ := exists_rat_btwn har
  have hab' : (a : ℝ) < b := hab
  have ha0 : (0 : ℚ) < a := by exact_mod_cast hl.trans hla
  have ha1 : a < (1 : ℚ) := by exact_mod_cast (har.trans hr)
  have hb0 : (0 : ℚ) < b := by exact_mod_cast (hl.trans hla).trans hab'
  have hb1 : b < (1 : ℚ) := by exact_mod_cast (hbr.trans hr)
  have ha := congrFun h a
  have hb := congrFun h b
  simp only [Φ, ha0, ha1, hb0, hb1, and_self, if_true] at ha hb
  have ex : cc δ x b - cc δ x a = ∫ s in (a : ℝ)..b, g δ x s :=
    intervalIntegral.integral_interval_sub_left (g_ii _ _ _ _) (g_ii _ _ _ _)
  have ey : cc δ y b - cc δ y a = ∫ s in (a : ℝ)..b, g δ y s :=
    intervalIntegral.integral_interval_sub_left (g_ii _ _ _ _) (g_ii _ _ _ _)
  have hsub : ∀ s ∈ Set.Icc (a : ℝ) b, s ∈ Set.Icc l r := fun s hs =>
    ⟨hla.le.trans hs.1, hs.2.trans hbr.le⟩
  rcases hcase with hc | hc
  · rw [int_const_on hab'.le (c := 0) fun s hs => (hc s (hsub s hs)).1] at ex
    rw [int_const_on hab'.le (c := 1) fun s hs => (hc s (hsub s hs)).2] at ey
    rw [ha, hb] at ex
    linarith
  · rw [int_const_on hab'.le (c := 1) fun s hs => (hc s (hsub s hs)).1] at ex
    rw [int_const_on hab'.le (c := 0) fun s hs => (hc s (hsub s hs)).2] at ey
    rw [ha, hb] at ex
    linarith

lemma Φ_inj {δ x y : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (h : Φ δ x = Φ δ y) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key hδ0 hδ1 hx.1 hlt hy.2 h
  · exact key hδ0 hδ1 hy.1 hlt hx.2 h.symm

lemma exists_inv (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ ψ : (ℚ → ℝ) → ℝ, Measurable ψ ∧ ∀ x ∈ Set.Ioo (0 : ℝ) 1, ψ (Φ δ x) = x := by
  have : StandardBorelSpace (Set.Ioo (0 : ℝ) 1) := measurableSet_Ioo.standardBorel
  have hf : Measurable (fun x : Set.Ioo (0 : ℝ) 1 => Φ δ x.1) :=
    (Φ_meas δ).comp measurable_subtype_coe
  have hinj : Function.Injective (fun x : Set.Ioo (0 : ℝ) 1 => Φ δ x.1) :=
    fun a b h => Subtype.ext (Φ_inj hδ0 hδ1 a.2 b.2 h)
  have hemb := hf.measurableEmbedding hinj
  obtain ⟨ψ, hψ, hψeq⟩ := hemb.exists_measurable_extend (g := Subtype.val)
    measurable_subtype_coe (fun _ => ⟨(0 : ℝ)⟩)
  refine ⟨ψ, hψ, fun x hx => ?_⟩
  exact congrFun hψeq ⟨x, hx⟩

end OMA.MO477241



namespace OMA.MO477241
open OMA.S_mo_477241

/-- SLLN for the increments `W (i + q) - W i`. -/
lemma slln_incr {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (q : ℝ≥0) (hq : q ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      (W ((i : ℝ≥0) + q) ω - W (i : ℝ≥0) ω)) atTop (𝓝 0) := by
  set ξ : ℕ → Ω → ℝ := fun i ω => W ((i : ℝ≥0) + q) ω - W (i : ℝ≥0) ω with hξ
  have hint : Integrable (ξ 0) P :=
    (hW.integrable_eval _).sub (hW.integrable_eval _)
  have hmean : P[ξ 0] = 0 := by
    simp only [hξ]
    rw [integral_sub (hW.integrable_eval _) (hW.integrable_eval _), hW.integral_eval,
      hW.integral_eval, sub_zero]
  -- times τq (2i) = i, τq (2i+1) = i + q
  set τq : ℕ → ℝ≥0 := fun m => ((m / 2 : ℕ) : ℝ≥0) + ((m % 2 : ℕ) : ℝ≥0) * q with hτq
  have hτ_even : ∀ i : ℕ, τq (2 * i) = i := by
    intro i
    simp only [hτq]
    rw [show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega]
    simp
  have hτ_odd : ∀ i : ℕ, τq (2 * i + 1) = i + q := by
    intro i
    simp only [hτq]
    rw [show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega]
    simp
  have hmono : Monotone τq := by
    refine monotone_nat_of_le_succ fun m => ?_
    rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
    · rw [hτ_even, hτ_odd]
      exact le_self_add
    · rw [hτ_odd, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, hτ_even]
      push_cast
      exact add_le_add_right hq _
  have hind := hW.hasIndepIncrements.nat hmono
  have hξeq : ∀ i, ξ i = fun ω => W (τq (2 * i + 1)) ω - W (τq (2 * i)) ω := by
    intro i
    funext ω
    rw [hτ_even, hτ_odd]
  have hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) ξ) := by
    intro i j hij
    have := hind.indepFun (show 2 * i ≠ 2 * j by omega)
    simp only [Function.onFun]
    rw [hξeq i, hξeq j]
    exact this
  have hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 q) P := by
    intro i
    have h := hW.hasLaw_sub ((i : ℝ≥0) + q) (i : ℝ≥0)
    convert h using 2
    · rfl
    · apply NNReal.eq
      rw [coe_nndist, Real.dist_eq]
      simp
  have hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P := fun i =>
    ⟨(hlaw i).aemeasurable, (hlaw 0).aemeasurable, (hlaw i).map_eq.trans (hlaw 0).map_eq.symm⟩
  have := strong_law_ae ξ hint hindep hident
  rw [hmean] at this
  exact this

end OMA.MO477241

namespace OMA.MO477241
open OMA.S_mo_477241

theorem mainthm : ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (A σ δ : ℝ), 0 < δ → δ < 1 → 0 < A → 0 < σ →
    Measurable X → HasLaw X (volume.restrict (Set.Icc (0 : ℝ) 1)) P →
    (∀ t, Measurable (W t)) → IsBrownianReal W P → IndepFun X (fun ω t => W t ω) P →
    ∀ τ : ℕ → ℝ≥0, Monotone τ → Tendsto τ atTop atTop →
      (∀ᵐ ω ∂P, Tendsto (fun n => (P[X | natFilt (Ysol X W A σ δ) (τ n)]) ω) atTop (𝓝 (X ω))) ∧
      Tendsto (fun n => ∫ ω, |(P[X | natFilt (Ysol X W A σ δ) (τ n)]) ω - X ω| ∂P) atTop (𝓝 0) := by
  intro Ω mΩ P hP X W A σ δ hδ0 hδ1 hA hσ hXm hXlaw hWm hW _hind τ hτm hτ
  have hA0 : A ≠ 0 := hA.ne'
  set Y := Ysol X W A σ δ with hYdef
  have hYeq : ∀ s ω, Y s ω = A * cc δ (X ω) s + σ * W s ω := fun s ω => rfl
  have hYm : ∀ s, Measurable (Y s) := by
    intro s
    have : Y s = fun ω => A * cc δ (X ω) s + σ * W s ω := funext (hYeq s)
    rw [this]
    exact (((cc_cont δ s).measurable.comp hXm).const_mul A).add ((hWm s).const_mul σ)
  have hle : ∀ t, natFilt Y t ≤ mΩ := fun t => iSup₂_le fun s _ => (hYm s).comap_le
  have hmono : Monotone (natFilt Y) := fun t t' h =>
    iSup₂_mono' fun s hs => ⟨s, hs.trans h, le_rfl⟩
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun n => natFilt Y (τ n)
      mono' := fun n m h => hmono (hτm h)
      le' := fun n => hle _ }
  have hYF : ∀ s, Measurable[⨆ n, ℱ n] (Y s) := by
    intro s
    obtain ⟨n, hn⟩ := (hτ.eventually_ge_atTop s).exists
    rw [measurable_iff_comap_le]
    refine le_trans ?_ (le_iSup (fun n => ℱ n) n)
    exact le_iSup₂ (f := fun (s' : ℝ≥0) (_ : s' ≤ τ n) => MeasurableSpace.comap (Y s') (borel ℝ))
      s hn
  have hlim : ∀ q : ℚ, 0 < q → q < 1 → ∃ L : Ω → ℝ, Measurable[⨆ n, ℱ n] L ∧
      ∀ᵐ ω ∂P, L ω = A * cc δ (X ω) q := by
    intro q hq0 hq1
    set qq : ℝ≥0 := ⟨(q : ℝ), by exact_mod_cast hq0.le⟩ with hqq
    have hqq1 : qq ≤ 1 := by
      rw [← NNReal.coe_le_coe]
      show (q : ℝ) ≤ ((1 : ℝ≥0) : ℝ)
      rw [NNReal.coe_one]
      exact_mod_cast hq1.le
    have hs := slln_incr hW qq hqq1
    set avg : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      (Y ((i : ℝ≥0) + qq) ω - Y (i : ℝ≥0) ω) with havg
    refine ⟨fun ω => limsup (fun n => avg n ω) atTop, ?_, ?_⟩
    · refine Measurable.limsup (fun n => ?_)
      exact measurable_const.mul (Finset.measurable_sum _ (fun i _ => (hYF _).sub (hYF _)))
    · filter_upwards [hs] with ω hω
      apply Tendsto.limsup_eq
      have hterm : ∀ i : ℕ, Y ((i : ℝ≥0) + qq) ω - Y (i : ℝ≥0) ω =
          A * cc δ (X ω) q + σ * (W ((i : ℝ≥0) + qq) ω - W (i : ℝ≥0) ω) := by
        intro i
        rw [hYeq, hYeq]
        have hp := period δ (X ω) q i
        have hc : (((i : ℝ≥0) + qq : ℝ≥0) : ℝ) = (i : ℝ) + (q : ℝ) := by
          rw [NNReal.coe_add, NNReal.coe_natCast]
          rfl
        have hc2 : ((i : ℝ≥0) : ℝ) = (i : ℝ) := by simp
        rw [hc, hc2]
        linear_combination A * hp
      have hid : ∀ n : ℕ, avg n ω = ((n : ℝ)⁻¹ * n) * (A * cc δ (X ω) q) +
          σ * ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (W ((i : ℝ≥0) + qq) ω - W (i : ℝ≥0) ω)) := by
        intro n
        simp only [havg]
        rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, smul_eq_mul]
        ring
      have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * n) atTop (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [inv_mul_cancel₀ (by exact_mod_cast (show n ≠ 0 by omega))]
      have := (h1.mul_const (A * cc δ (X ω) q)).add (hω.const_mul σ)
      rw [one_mul, mul_zero, add_zero] at this
      exact this.congr (fun n => (hid n).symm)
  choose! L hLm hLae using hlim
  obtain ⟨ψ, hψm, hψ⟩ := exists_inv δ hδ0 hδ1
  set H : Ω → (ℚ → ℝ) := fun ω q => if (0 : ℚ) < q ∧ q < 1 then L q ω / A else 0 with hH
  have hHm : Measurable[⨆ n, ℱ n] H := by
    let _ : MeasurableSpace Ω := ⨆ n, ℱ n
    refine measurable_pi_lambda _ (fun q => ?_)
    by_cases hq : (0 : ℚ) < q ∧ q < 1
    · simp only [hH, hq, and_self, if_true]
      exact (measurable_id.div_const A).comp (hLm q hq.1 hq.2)
    · simp only [hH, hq, if_false]
      exact measurable_const
  have hHae : ∀ᵐ ω ∂P, H ω = Φ δ (X ω) := by
    have : ∀ q : ℚ, ∀ᵐ ω ∂P, H ω q = Φ δ (X ω) q := by
      intro q
      by_cases hq : (0 : ℚ) < q ∧ q < 1
      · filter_upwards [hLae q hq.1 hq.2] with ω hω
        simp only [hH, Φ, hq, and_self, if_true, hω]
        rw [mul_div_cancel_left₀ _ hA0]
      · exact Filter.Eventually.of_forall (fun ω => by simp only [hH, Φ, hq, if_false])
    filter_upwards [ae_all_iff.2 this] with ω hω
    exact funext hω
  have hXin : ∀ᵐ ω ∂P, X ω ∈ Set.Ioo (0 : ℝ) 1 := by
    have h01 : (volume : Measure ℝ) ({0, 1} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
    have hv : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), x ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h01] with x hx hxI
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
      exact ⟨lt_of_le_of_ne hxI.1 (Ne.symm hx.1), lt_of_le_of_ne hxI.2 hx.2⟩
    rw [← hXlaw.map_eq] at hv
    exact ae_of_ae_map hXm.aemeasurable hv
  set Xt : Ω → ℝ := fun ω => ψ (H ω) with hXt
  have hXtm : Measurable[⨆ n, ℱ n] Xt := hψm.comp hHm
  have hXae : X =ᵐ[P] Xt := by
    filter_upwards [hXin, hHae] with ω h1 h2
    simp only [hXt, h2, hψ _ h1]
  have hXint : Integrable X P := by
    refine (memLp_top_of_bound hXm.aestronglyMeasurable 1 ?_).integrable le_top
    filter_upwards [hXin] with ω h
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.1, h.2]
  have hXtint : Integrable Xt P := hXint.congr hXae
  have hXtsm : StronglyMeasurable[⨆ n, ℱ n] Xt := hXtm.stronglyMeasurable
  have hae := hXtint.tendsto_ae_condExp (ℱ := ℱ) hXtsm
  have hL1 := hXtint.tendsto_eLpNorm_condExp (ℱ := ℱ) hXtsm
  have hce : ∀ n, P[X | ℱ n] =ᵐ[P] P[Xt | ℱ n] := fun n => condExp_congr_ae hXae
  refine ⟨?_, ?_⟩
  · filter_upwards [hae, ae_all_iff.2 hce, hXae] with ω h1 h2 h3
    rw [h3]
    refine h1.congr (fun n => ?_)
    exact (h2 n).symm
  · have hEq : ∀ n, ∫ ω, |(P[X | ℱ n]) ω - X ω| ∂P = (eLpNorm (P[Xt | ℱ n] - Xt) 1 P).toReal := by
      intro n
      have hae2 : (fun ω => P[X | ℱ n] ω - X ω) =ᵐ[P] (P[Xt | ℱ n] - Xt) := by
        filter_upwards [hce n, hXae] with ω h1 h2
        simp [h1, h2]
      rw [← eLpNorm_congr_ae hae2, eLpNorm_one_eq_lintegral_enorm,
        ← integral_norm_eq_lintegral_enorm]
      · simp [Real.norm_eq_abs]
      · exact (integrable_condExp.sub hXint).aestronglyMeasurable
    have : Tendsto (fun n => (eLpNorm (P[Xt | ℱ n] - Xt) 1 P).toReal) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1
      rw [ENNReal.toReal_zero] at this
      exact this
    exact this.congr (fun n => (hEq n).symm)

end OMA.MO477241

theorem OMA.solution : type_of% @OMA.S_mo_477241.main := OMA.MO477241.mainthm
