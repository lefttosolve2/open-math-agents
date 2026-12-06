import OMAStatements.S_mo_206067

namespace OMA.S_mo_206067
open Filter MeasureTheory Metric
open scoped Topology ENNReal

lemma lebesgue_ae {d : ℕ} (F : Point d → ℝ) (hF : Integrable F volume) :
    ∀ᵐ x ∂(volume : Measure (Point d)), Tendsto (fun r : ℝ =>
      (∫⁻ y in closedBall x r, ‖F y - F x‖ₑ) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure (Point d))).ae_tendsto_lintegral_enorm_sub_div
    hF.locallyIntegrable] with x hx
  exact hx.comp (Besicovitch.tendsto_filterAt _ x)

lemma summable_w (C c : ℝ) (hC : 0 < C) (hc : 0 < c) (d : ℕ) :
    Summable (fun k : ℕ => C * Real.sqrt (c * (k + 1)) ^ d * Real.exp (-k)) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ d * Real.exp (-1 * n)) :=
    Real.summable_pow_mul_exp_neg_nat_mul d one_pos
  have h2 := (summable_nat_add_iff 1).2 h1
  have h3 : Summable (fun k : ℕ => C * (c + 1) ^ d * Real.exp 1 *
      (((k + 1 : ℕ) : ℝ) ^ d * Real.exp (-1 * ((k + 1 : ℕ) : ℝ)))) := h2.mul_left _
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h3
  have hs : Real.sqrt (c * (k + 1)) ≤ (c + 1) * (k + 1) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have : (0:ℝ) ≤ k := k.cast_nonneg
    nlinarith [mul_pos hc hc]
  have hexp : Real.exp (-(k:ℝ)) = Real.exp 1 * Real.exp (-1 * ((k + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  have hp : Real.sqrt (c * (k + 1)) ^ d ≤ ((c + 1) * (k + 1)) ^ d :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hs d
  rw [mul_pow] at hp
  push_cast
  have := Real.exp_pos 1
  have := Real.exp_pos (-1 * ((k:ℝ) + 1))
  calc C * Real.sqrt (c * (k + 1)) ^ d * (Real.exp 1 * Real.exp (-1 * ((k:ℝ) + 1)))
      ≤ C * ((c + 1) ^ d * ((k:ℝ) + 1) ^ d) * (Real.exp 1 * Real.exp (-1 * ((k:ℝ) + 1))) := by
        gcongr
    _ = _ := by ring

lemma floor_bound (c t z : ℝ) (hc : 0 < c) (ht : 0 < t) (_hz : 0 ≤ z) :
    z ≤ Real.sqrt (c * t * ((⌊z ^ 2 / (c * t)⌋₊ : ℕ) + 1)) ∧
    Real.exp (-z ^ 2 / (c * t)) ≤ Real.exp (-(⌊z ^ 2 / (c * t)⌋₊ : ℕ)) := by
  have hct : 0 < c * t := mul_pos hc ht
  have h0 : 0 ≤ z ^ 2 / (c * t) := by positivity
  have hlt := Nat.lt_floor_add_one (z ^ 2 / (c * t))
  have hle := Nat.floor_le h0
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [div_lt_iff₀ hct] at hlt
    nlinarith
  · apply Real.exp_le_exp.2
    rw [neg_div]; linarith

lemma rpow_identity (C c t : ℝ) (d k : ℕ) (hc : 0 < c) (ht : 0 < t) :
    C / Real.rpow t ((d : ℝ) / 2) * Real.exp (-(k:ℝ)) * Real.sqrt (c * t * (k + 1)) ^ d
      = C * Real.sqrt (c * (k + 1)) ^ d * Real.exp (-(k:ℝ)) := by
  have h1 : Real.rpow t ((d : ℝ) / 2) = Real.sqrt t ^ d := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    show t ^ ((d:ℝ)/2) = _
    congr 1; ring
  have h2 : Real.sqrt (c * t * (k + 1)) = Real.sqrt t * Real.sqrt (c * (k + 1)) := by
    rw [← Real.sqrt_mul ht.le]; congr 1; ring
  have h3 : 0 < Real.sqrt t ^ d := pow_pos (Real.sqrt_pos.2 ht) d
  rw [h1, h2, mul_pow]
  field_simp

lemma D_bounded {d : ℕ} (F : Point d → ℝ) (hF : Integrable F volume) (x : Point d)
    (hx : Tendsto (fun r : ℝ =>
      (∫⁻ y in closedBall x r, ‖F y - F x‖ₑ) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 0)) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ r : ℝ, 0 < r →
      (∫⁻ y in closedBall x r, ‖F y - F x‖ₑ) / volume (closedBall x r) ≤ B := by
  have hev : ∀ᶠ r in 𝓝[>] (0:ℝ),
      (∫⁻ y in closedBall x r, ‖F y - F x‖ₑ) / volume (closedBall x r) < 1 :=
    hx (Iio_mem_nhds zero_lt_one)
  obtain ⟨ε, hε, hεs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  have hε0 : (0:ℝ) < ε := hε
  set N := ∫⁻ y, ‖F y‖ₑ
  have hN : N ≠ ∞ := hF.2.ne
  set vε := volume (closedBall x ε)
  have hvε : vε ≠ 0 := (measure_closedBall_pos volume x hε0).ne'
  refine ⟨max 1 (N / vε + ‖F x‖ₑ), ?_, ?_⟩
  · refine max_ne_top ENNReal.one_ne_top ?_
    exact ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top hN hvε, enorm_ne_top⟩
  intro r hr
  by_cases hrε : r ≤ ε
  · exact le_trans (le_of_lt (hεs ⟨hr, hrε⟩)) (le_max_left _ _)
  · push Not at hrε
    refine le_trans ?_ (le_max_right _ _)
    set v := volume (closedBall x r)
    have hv0 : v ≠ 0 := (measure_closedBall_pos volume x hr).ne'
    have hvt : v ≠ ∞ := measure_closedBall_lt_top.ne
    have h1 : (∫⁻ y in closedBall x r, ‖F y - F x‖ₑ) ≤ N + ‖F x‖ₑ * v := by
      calc (∫⁻ y in closedBall x r, ‖F y - F x‖ₑ)
          ≤ ∫⁻ y in closedBall x r, (‖F y‖ₑ + ‖F x‖ₑ) := lintegral_mono (fun y => enorm_sub_le)
        _ = (∫⁻ y in closedBall x r, ‖F y‖ₑ) + ‖F x‖ₑ * v := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const]
        _ ≤ N + ‖F x‖ₑ * v := by
            gcongr
            exact setLIntegral_le_lintegral _ _
    calc (∫⁻ y in closedBall x r, ‖F y - F x‖ₑ) / v ≤ (N + ‖F x‖ₑ * v) / v := by gcongr
      _ = N / v + ‖F x‖ₑ := by rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hv0 hvt]
      _ ≤ N / vε + ‖F x‖ₑ := by
          gcongr
          exact measure_mono (μ := volume) (closedBall_subset_closedBall (x := x) hrε.le)

lemma tsum_tendsto (d : ℕ) (C c : ℝ) (hC : 0 < C) (hc : 0 < c) (V : ℝ≥0∞) (hV : V ≠ ∞)
    (D : ℝ → ℝ≥0∞) (hD : Tendsto D (𝓝[>] 0) (𝓝 0)) (B : ℝ≥0∞) (hB : B ≠ ∞)
    (hDB : ∀ r : ℝ, 0 < r → D r ≤ B) :
    Tendsto (fun t : ℝ => ∑' k : ℕ, ENNReal.ofReal (C * Real.sqrt (c * (k + 1)) ^ d *
      Real.exp (-k)) * V * D (Real.sqrt (c * t * (k + 1)))) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [← lintegral_count]
  have hlim0 : (0 : ℝ≥0∞) = ∫⁻ _k : ℕ, (0 : ℝ≥0∞) ∂Measure.count := by simp
  rw [hlim0]
  refine tendsto_lintegral_filter_of_dominated_convergence'
    (fun k : ℕ => ENNReal.ofReal (C * Real.sqrt (c * (k + 1)) ^ d * Real.exp (-k)) * V * B)
    (Eventually.of_forall fun _ => Measurable.of_discrete.aemeasurable) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    refine Eventually.of_forall fun k => ?_
    gcongr
    apply hDB
    apply Real.sqrt_pos.2
    positivity
  · rw [lintegral_count, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ hV) hB
    exact (summable_w C c hC hc d).tsum_ofReal_ne_top
  · refine Eventually.of_forall fun k => ?_
    have hρ : Tendsto (fun t : ℝ => Real.sqrt (c * t * (k + 1))) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hcont : Continuous (fun t : ℝ => Real.sqrt (c * t * (k + 1))) := by fun_prop
        have := hcont.tendsto 0
        simp only [mul_zero, zero_mul, Real.sqrt_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact Real.sqrt_pos.2 (by positivity)
    have := (hD.comp hρ)
    have h2 := ENNReal.Tendsto.const_mul this
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV)
        : (0:ℝ≥0∞) ≠ 0 ∨ ENNReal.ofReal (C * Real.sqrt (c * (k + 1)) ^ d * Real.exp (-k)) * V ≠ ∞)
    simpa using h2

lemma pointwise_bound {d : ℕ} (C c t : ℝ) (hC : 0 < C) (hc : 0 < c) (ht : 0 < t)
    (x y : Point d) (g : Point d → ℝ≥0∞) :
    ENNReal.ofReal (C / Real.rpow t ((d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (c * t))) * g y ≤
      ∑' k : ℕ, ENNReal.ofReal (C / Real.rpow t ((d : ℝ) / 2) * Real.exp (-(k:ℝ))) *
        (closedBall x (Real.sqrt (c * t * (k + 1)))).indicator g y := by
  set k := ⌊‖x - y‖ ^ 2 / (c * t)⌋₊
  obtain ⟨h1, h2⟩ := floor_bound c t ‖x - y‖ hc ht (norm_nonneg _)
  refine le_trans ?_ (ENNReal.le_tsum k)
  have hmem : y ∈ closedBall x (Real.sqrt (c * t * (k + 1))) := by
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h1
  rw [Set.indicator_of_mem hmem]
  gcongr
  have : 0 ≤ C / Real.rpow t ((d : ℝ) / 2) := by
    apply div_nonneg hC.le; exact Real.rpow_nonneg ht.le _
  exact this

lemma term_eq {d : ℕ} (C c t : ℝ) (hC : 0 < C) (hc : 0 < c) (ht : 0 < t) (k : ℕ)
    (x : Point d) (g : Point d → ℝ≥0∞) :
    ∫⁻ y, ENNReal.ofReal (C / Real.rpow t ((d : ℝ) / 2) * Real.exp (-(k:ℝ))) *
        (closedBall x (Real.sqrt (c * t * (k + 1)))).indicator g y
      = ENNReal.ofReal (C * Real.sqrt (c * (k + 1)) ^ d * Real.exp (-(k:ℝ))) *
          volume (closedBall (0 : Point d) 1) *
          ((∫⁻ y in closedBall x (Real.sqrt (c * t * (k + 1))), g y) /
            volume (closedBall x (Real.sqrt (c * t * (k + 1))))) := by
  set ρ := Real.sqrt (c * t * (k + 1))
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_closedBall]
  have hv0 : volume (closedBall x ρ) ≠ 0 := (measure_closedBall_pos volume x hρ).ne'
  have hvt : volume (closedBall x ρ) ≠ ∞ := measure_closedBall_lt_top.ne
  have hvol : volume (closedBall x ρ) = ENNReal.ofReal (ρ ^ d) * volume (closedBall (0 : Point d) 1) := by
    rw [Measure.addHaar_closedBall' volume x hρ.le, finrank_euclideanSpace_fin]
  have key : ENNReal.ofReal (C * Real.sqrt (c * (k + 1)) ^ d * Real.exp (-(k:ℝ))) =
      ENNReal.ofReal (C / Real.rpow t ((d : ℝ) / 2) * Real.exp (-(k:ℝ))) * ENNReal.ofReal (ρ ^ d) := by
    rw [← rpow_identity C c t d k hc ht, ENNReal.ofReal_mul]
    apply mul_nonneg
    · apply div_nonneg hC.le; exact Real.rpow_nonneg ht.le _
    · exact (Real.exp_pos _).le
  rw [key, mul_assoc, mul_assoc, ← mul_assoc (ENNReal.ofReal (ρ ^ d)), ← hvol,
    mul_comm (volume (closedBall x ρ)), ENNReal.div_mul_cancel hv0 hvt]

lemma kernel_bound {d : ℕ} (C c t : ℝ) (hC : 0 < C) (hc : 0 < c) (ht : 0 < t)
    (x : Point d) (g : Point d → ℝ≥0∞) (hg : AEMeasurable g volume) :
    ∫⁻ y, ENNReal.ofReal (C / Real.rpow t ((d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (c * t))) * g y
      ≤ ∑' k : ℕ, ENNReal.ofReal (C * Real.sqrt (c * (k + 1)) ^ d * Real.exp (-(k:ℝ))) *
          volume (closedBall (0 : Point d) 1) *
          ((∫⁻ y in closedBall x (Real.sqrt (c * t * (k + 1))), g y) /
            volume (closedBall x (Real.sqrt (c * t * (k + 1))))) := by
  calc _ ≤ ∫⁻ y, ∑' k : ℕ, ENNReal.ofReal (C / Real.rpow t ((d : ℝ) / 2) * Real.exp (-(k:ℝ))) *
        (closedBall x (Real.sqrt (c * t * (k + 1)))).indicator g y :=
        lintegral_mono (fun y => pointwise_bound C c t hC hc ht x y g)
    _ = _ := by
      rw [lintegral_tsum]
      · congr 1; ext k; exact term_eq C c t hC hc ht k x g
      · intro k
        exact (hg.indicator measurableSet_closedBall).const_mul _

lemma main_at {d : ℕ} (Ω : Set (Point d)) (hΩ : MeasurableSet Ω) (hΩf : volume Ω < ∞)
    (K : ℝ → Point d → Point d → ℝ) (C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hmeas : ∀ t x, 0 < t → x ∈ Ω → Measurable (K t x))
    (hbd : ∀ t x y, 0 < t → t ≤ 1 → x ∈ Ω → y ∈ Ω →
          0 ≤ K t x y ∧
          K t x y ≤ C / Real.rpow t ((d : ℝ) / 2) *
            Real.exp (-‖x - y‖ ^ 2 / (c * t)))
    (f : Point d → ℝ) (hfint : IntegrableOn f Ω volume)
    (x : Point d) (hxΩ : x ∈ Ω)
    (hx : Tendsto (fun r : ℝ =>
      (∫⁻ y in closedBall x r, ‖Ω.indicator f y - Ω.indicator f x‖ₑ) /
        volume (closedBall x r)) (𝓝[>] 0) (𝓝 0))
    (hmass : Tendsto (fun t => ∫ y, K t x y ∂(volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    Tendsto (fun t => ∫ y, K t x y * f y ∂(volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  set μ := volume.restrict Ω with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩf.ne
  set F := Ω.indicator f with hFdef
  have hF : Integrable F volume := (integrable_indicator_iff hΩ).2 hfint
  set g : Point d → ℝ≥0∞ := fun y => ‖F y - F x‖ₑ with hg
  have hgm : AEMeasurable g volume := (hF.aemeasurable.sub_const _).enorm
  obtain ⟨B, hB, hDB⟩ := D_bounded F hF x hx
  set V := volume (closedBall (0 : Point d) 1)
  have hV : V ≠ ∞ := measure_closedBall_lt_top.ne
  have hS := tsum_tendsto d C c hC hc V hV _ hx B hB hDB
  set S := fun t : ℝ => ∑' k : ℕ, ENNReal.ofReal (C * Real.sqrt (c * (k + 1)) ^ d *
      Real.exp (-k)) * V * ((∫⁻ y in closedBall x (Real.sqrt (c * t * (k + 1))), g y) /
        volume (closedBall x (Real.sqrt (c * t * (k + 1))))) with hSdef
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t ≤ 1 := by
    have h1 : Set.Ioc (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) := Ioc_mem_nhdsGT zero_lt_one
    filter_upwards [h1] with t ht using ht
  have hKint : ∀ t, 0 < t → t ≤ 1 → Integrable (K t x) μ := by
    intro t ht ht1
    refine Integrable.of_bound (hmeas t x ht hxΩ).aestronglyMeasurable
      (C / Real.rpow t ((d : ℝ) / 2)) ?_
    filter_upwards [ae_restrict_mem hΩ] with y hy
    obtain ⟨h0, h1⟩ := hbd t x y ht ht1 hxΩ hy
    rw [Real.norm_of_nonneg h0]
    refine h1.trans ?_
    have : 0 ≤ C / Real.rpow t ((d : ℝ) / 2) := by
      apply div_nonneg hC.le; exact Real.rpow_nonneg ht.le _
    have h2 : Real.exp (-‖x - y‖ ^ 2 / (c * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      apply div_nonpos_of_nonpos_of_nonneg
      · nlinarith [sq_nonneg ‖x - y‖]
      · positivity
    nlinarith
  have hfμ : Integrable f μ := hfint
  set E := fun t => ∫ y, K t x y * (f y - f x) ∂μ with hE
  have hEbound : ∀ t, 0 < t → t ≤ 1 → ‖E t‖ₑ ≤ S t := by
    intro t ht ht1
    calc ‖E t‖ₑ ≤ ∫⁻ y, ‖K t x y * (f y - f x)‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y in Ω, ENNReal.ofReal (C / Real.rpow t ((d : ℝ) / 2) *
            Real.exp (-‖x - y‖ ^ 2 / (c * t))) * g y := by
          refine setLIntegral_mono' hΩ (fun y hy => ?_)
          obtain ⟨h0, h1⟩ := hbd t x y ht ht1 hxΩ hy
          rw [enorm_mul, Real.enorm_of_nonneg h0]
          have : g y = ‖f y - f x‖ₑ := by
            simp only [hg, hFdef, Set.indicator_of_mem hy, Set.indicator_of_mem hxΩ]
          rw [this]
          gcongr
      _ ≤ ∫⁻ y, ENNReal.ofReal (C / Real.rpow t ((d : ℝ) / 2) *
            Real.exp (-‖x - y‖ ^ 2 / (c * t))) * g y := setLIntegral_le_lintegral _ _
      _ ≤ S t := kernel_bound C c t hC hc ht x g hgm
  have hE0 : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t => ‖E t‖ₑ) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [hev] with t ht using hEbound t ht.1 ht.2
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Function.comp_def] using h2
  have hdec : ∀ t, 0 < t → t ≤ 1 →
      ∫ y, K t x y * f y ∂μ = E t + f x * ∫ y, K t x y ∂μ := by
    intro t ht ht1
    have hK := hKint t ht ht1
    have hbK : ∀ᵐ y ∂μ, ‖K t x y‖ ≤ C / Real.rpow t ((d : ℝ) / 2) := by
      filter_upwards [ae_restrict_mem hΩ] with y hy
      obtain ⟨h0, h1⟩ := hbd t x y ht ht1 hxΩ hy
      rw [Real.norm_of_nonneg h0]
      refine h1.trans ?_
      have : 0 ≤ C / Real.rpow t ((d : ℝ) / 2) := by
        apply div_nonneg hC.le; exact Real.rpow_nonneg ht.le _
      have h2 : Real.exp (-‖x - y‖ ^ 2 / (c * t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        apply div_nonpos_of_nonpos_of_nonneg
        · nlinarith [sq_nonneg ‖x - y‖]
        · positivity
      nlinarith
    have hI1 : Integrable (fun y => K t x y * (f y - f x)) μ :=
      (hfμ.sub (integrable_const _)).bdd_mul hK.aestronglyMeasurable hbK
    rw [hE, ← integral_const_mul, ← integral_add hI1 (hK.const_mul _)]
    congr 1; ext y; ring
  have hlim : Tendsto (fun t => E t + f x * ∫ y, K t x y ∂μ) (𝓝[>] 0) (𝓝 (0 + f x * 1)) :=
    hE0.add (hmass.const_mul _)
  rw [zero_add, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with t ht using (hdec t ht.1 ht.2).symm

end OMA.S_mo_206067

theorem OMA.solution : type_of% @OMA.S_mo_206067.main := by
  intro d Ω _hd hΩo hΩb μ K C c hC hc hmeas hbd hmass f hf
  have hΩ : MeasurableSet Ω := hΩo.measurableSet
  have hΩf : MeasureTheory.volume Ω < ⊤ := hΩb.measure_lt_top
  have : MeasureTheory.IsFiniteMeasure μ := MeasureTheory.isFiniteMeasure_restrict.2 hΩf.ne
  have hfint : MeasureTheory.IntegrableOn f Ω MeasureTheory.volume :=
    hf.integrable (by norm_num)
  have hF : MeasureTheory.Integrable (Ω.indicator f) MeasureTheory.volume :=
    (MeasureTheory.integrable_indicator_iff hΩ).2 hfint
  filter_upwards [MeasureTheory.ae_restrict_mem hΩ,
    MeasureTheory.ae_restrict_of_ae (OMA.S_mo_206067.lebesgue_ae _ hF), hmass] with x hx hL hm
  exact OMA.S_mo_206067.main_at Ω hΩ hΩf K C c hC hc hmeas hbd f hfint x hx hL hm
