import OMAStatements.S_mo_392912

open Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_392912

noncomputable section

def clip (s : ℝ) : ℝ := max 0 (min 1 s)

def wave (x : ℝ) (w : Sample) : ℝ := Real.Angle.cos (w.2 + ↑(x * clip w.1))

private theorem clip_ae : (fun s => clip s) =ᵐ[uniform] id := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc (s := Ioc (0 : ℝ) 1)] with s hs
  simp [clip, min_eq_right hs.2, max_eq_right hs.1.le]

private theorem continuous_clip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)

theorem continuous_wave (x : ℝ) : Continuous (wave x) := by
  exact Real.Angle.continuous_cos.comp
    (continuous_snd.add (Real.Angle.continuous_coe.comp (continuous_const.mul
      (continuous_clip.comp continuous_fst))))

theorem modulus_measurable {f : ℝ → Sample → ℝ} (h : ∀ x, Continuous (f x)) (δ : ℝ) :
    Measurable (modulus f δ) := by
  apply LowerSemicontinuous.measurable
  exact lowerSemicontinuous_iSup fun p =>
    (ENNReal.continuous_ofReal.comp (((h p.1.1).sub (h p.1.2)).pow 2)).lowerSemicontinuous

theorem wave_bounded (x : ℝ) (w : Sample) : |wave x w| ≤ 1 := by
  rcases w with ⟨s, θ⟩
  induction θ using Real.Angle.induction_on with
  | h θ =>
      rw [wave, ← Real.Angle.coe_add, Real.Angle.cos_coe]
      exact Real.abs_cos_le_one _

theorem wave_modulus_pointwise (x y : ℝ) (w : Sample) : |wave x w - wave y w| ≤ |x - y| := by
  rcases w with ⟨s, θ⟩
  induction θ using Real.Angle.induction_on with
  | h θ =>
      simp only [wave, ← Real.Angle.coe_add, Real.Angle.cos_coe]
      apply le_trans (Real.abs_cos_sub_cos_le _ _)
      rw [show θ + x * clip s - (θ + y * clip s) = (x - y) * clip s by ring, abs_mul,
        abs_of_nonneg (show 0 ≤ clip s from le_max_left _ _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (max_le (by norm_num) (min_le_left _ _))

theorem wave_modulus (δ : ℝ) (_hδ : 0 ≤ δ) :
    (∫⁻ w, modulus wave δ w ∂probability) ≤ ENNReal.ofReal (δ ^ 2) := by
  calc
    _ ≤ ∫⁻ _ : Sample, ENNReal.ofReal (δ ^ 2) ∂probability := by
      refine lintegral_mono fun w => iSup_le fun p => ENNReal.ofReal_le_ofReal ?_
      have hp := (wave_modulus_pointwise p.1.1 p.1.2 w).trans p.2
      simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hp 2)
    _ = _ := by simp

theorem same_law (x : ℝ) : Measure.map (wave x) probability = Measure.map Real.Angle.cos phase := by
  have hpres : MeasurePreserving (fun w : Sample => (w.1, w.2 + ↑(x * clip w.1)))
      probability probability := by
    apply (MeasurePreserving.id uniform).skew_product (g := fun s (θ : Real.Angle) => θ + ↑(x * clip s))
    · exact (continuous_snd.add (Real.Angle.continuous_coe.comp (continuous_const.mul
        (continuous_clip.comp continuous_fst)))).measurable
    · exact Filter.Eventually.of_forall fun s => (measurePreserving_add_right phase _).map_eq
  have h : MeasurePreserving (fun w : Sample => w.2 + ↑(x * clip w.1)) probability phase :=
    (measurePreserving_snd (μ := uniform) (ν := phase)).comp hpres
  rw [show wave x = Real.Angle.cos ∘ (fun w : Sample => w.2 + ↑(x * clip w.1)) from rfl]
  rw [← Measure.map_map Real.Angle.continuous_cos.measurable h.measurable, h.map_eq]

theorem wave_memLp (x : ℝ) : MemLp (wave x) 2 probability :=
  MemLp.of_bound (continuous_wave x).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using wave_bounded x w)

noncomputable def waveLp (x : ℝ) : Lp ℝ 2 probability := (wave_memLp x).toLp (wave x)

private theorem integral_phase_difference (a b : ℝ) :
    (∫ θ : Real.Angle, (Real.Angle.cos (θ + ↑a) - Real.Angle.cos (θ + ↑b)) ^ 2 ∂phase)
      = 1 - Real.cos (a - b) := by
  let C := fun θ : Real.Angle => (Real.Angle.cos (θ + ↑a) - Real.Angle.cos (θ + ↑b)) ^ 2
  let S := fun θ : Real.Angle => (Real.Angle.sin (θ + ↑a) - Real.Angle.sin (θ + ↑b)) ^ 2
  have hC : Continuous C :=
    ((Real.Angle.continuous_cos.comp (continuous_id.add continuous_const)).sub
      (Real.Angle.continuous_cos.comp (continuous_id.add continuous_const))).pow 2
  have hS : Continuous S :=
    ((Real.Angle.continuous_sin.comp (continuous_id.add continuous_const)).sub
      (Real.Angle.continuous_sin.comp (continuous_id.add continuous_const))).pow 2
  have hCi : Integrable C phase := hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace C)
  have hSi : Integrable S phase := hS.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace S)
  have hshift : (∫ θ, C θ ∂phase) = ∫ θ, S θ ∂phase := by
    calc
      _ = ∫ θ : Real.Angle, C (θ + ↑(Real.pi / 2)) ∂phase :=
        (integral_add_right_eq_self (μ := phase) C _).symm
      _ = _ := by
        apply integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
        simp only [C, S,
          show ∀ d : Real.Angle, (θ + ↑(Real.pi / 2)) + d = (θ + d) + ↑(Real.pi / 2) by
            intro d; abel,
          Real.Angle.cos_add_pi_div_two]
        ring
  have htrig (θ : Real.Angle) : C θ + S θ = 2 - 2 * Real.cos (a - b) := by
    induction θ using Real.Angle.induction_on with
    | h θ =>
        simp only [C, S, ← Real.Angle.coe_add, Real.Angle.cos_coe, Real.Angle.sin_coe]
        rw [show a - b = (θ + a) - (θ + b) by ring, Real.cos_sub]
        linear_combination Real.cos_sq_add_sin_sq (θ + a) + Real.cos_sq_add_sin_sq (θ + b)
  have hsum : (∫ θ, C θ ∂phase) + (∫ θ, S θ ∂phase) = 2 - 2 * Real.cos (a - b) := by
    rw [← integral_add hCi hSi]
    simp_rw [htrig]
    simp
  change (∫ θ, C θ ∂phase) = _
  linarith

private theorem wave_difference_integral (x y : ℝ) :
    (∫ w, (wave x w - wave y w) ^ 2 ∂probability) =
      ∫ s in (0 : ℝ)..1, 1 - Real.cos ((x - y) * s) := by
  have hd : MemLp (wave x - wave y) 2 probability := (wave_memLp x).sub (wave_memLp y)
  have hi : Integrable (fun w => (wave x w - wave y w) ^ 2) probability := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using hd.integrable_norm_pow (by norm_num)
  unfold probability at hi ⊢
  rw [integral_prod _ hi, intervalIntegral.integral_of_le (by norm_num)]
  change (∫ s, (∫ θ, (wave x (s, θ) - wave y (s, θ)) ^ 2 ∂phase) ∂uniform) = _
  apply integral_congr_ae
  filter_upwards [clip_ae] with s hs
  simp only [wave, hs, id_eq, ← sub_mul, integral_phase_difference]

def frequency (n : ℤ) : ℝ := (n : ℝ) * (2 * Real.pi)

private theorem integral_frequency_difference {m n : ℤ} (hmn : m ≠ n) :
    (∫ s in (0 : ℝ)..1, 1 - Real.cos ((frequency m - frequency n) * s)) = 1 := by
  let c := frequency m - frequency n
  have hc : c ≠ 0 := by
    unfold c frequency
    rw [← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hmn)) (by positivity)
  have hsin : Real.sin c = 0 := by
    rw [show c = ((2 * (m - n) : ℤ) : ℝ) * Real.pi by unfold c frequency; push_cast; ring]
    exact Real.sin_int_mul_pi _
  change (∫ s in (0 : ℝ)..1, 1 - Real.cos (c * s)) = 1
  have h₁ : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable ..
  have h₂ : IntervalIntegrable (fun s : ℝ => Real.cos (c * s)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable ..
  have hsplit := intervalIntegral.integral_sub h₁ h₂
  change (∫ s in (0 : ℝ)..1, 1 - Real.cos (c * s)) = _ at hsplit
  have hcos := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) Real.cos hc
  change (∫ s in (0 : ℝ)..1, Real.cos (c * s)) = _ at hcos
  rw [hsplit, hcos, intervalIntegral.integral_const]
  simp [integral_cos, hsin]

private theorem lp_dist_sq (x y : ℝ) :
    dist (waveLp x) (waveLp y) ^ 2 = ∫ w, (wave x w - wave y w) ^ 2 ∂probability := by
  rw [dist_eq_norm, @norm_sq_eq_re_inner ℝ, MeasureTheory.L2.inner_def]
  simp only [RCLike.re_to_real]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (waveLp x) (waveLp y), (wave_memLp x).coeFn_toLp,
    (wave_memLp y).coeFn_toLp] with w hw hx hy
  have hx' : (waveLp x : Sample → ℝ) w = wave x w := hx
  have hy' : (waveLp y : Sample → ℝ) w = wave y w := hy
  change ((waveLp x - waveLp y : Lp ℝ 2 probability) : Sample → ℝ) w *
    ((waveLp x - waveLp y : Lp ℝ 2 probability) : Sample → ℝ) w = _
  rw [hw]
  change ((waveLp x : Sample → ℝ) w - (waveLp y : Sample → ℝ) w) *
    ((waveLp x : Sample → ℝ) w - (waveLp y : Sample → ℝ) w) = _
  rw [hx', hy', pow_two]

theorem packed_distance {m n : ℤ} (hmn : m ≠ n) :
    dist (waveLp (frequency m)) (waveLp (frequency n)) = 1 := by
  have h := lp_dist_sq (frequency m) (frequency n)
  rw [wave_difference_integral, integral_frequency_difference hmn] at h
  nlinarith [dist_nonneg (x := waveLp (frequency m)) (y := waveLp (frequency n))]

theorem infinite_covering_number :
    Metric.externalCoveringNumber (1 / 4 : ℝ≥0) (range waveLp) = ⊤ := by
  let D := range (waveLp ∘ frequency)
  have hinj : Function.Injective (waveLp ∘ frequency) := by
    intro m n h
    by_contra hmn
    have hd := packed_distance hmn
    change waveLp (frequency m) = waveLp (frequency n) at h
    rw [h, dist_self] at hd
    norm_num at hd
  have hsub : D ⊆ range waveLp := range_comp_subset_range _ _
  have hsep : Metric.IsSeparated (2 * (1 / 4 : ℝ≥0)) D := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ h
    have hmn : m ≠ n := fun he => h (congrArg (waveLp ∘ frequency) he)
    change (↑(2 * (1 / 4 : ℝ≥0)) : ℝ≥0∞) < edist (waveLp (frequency m)) (waveLp (frequency n))
    rw [edist_dist, packed_distance hmn]
    norm_num
  have htop : D.encard = ⊤ := (infinite_range_of_injective hinj).encard_eq
  have hpack := hsep.encard_le_packingNumber hsub
  have hcover := Metric.packingNumber_two_mul_le_externalCoveringNumber (1 / 4 : ℝ≥0) (range waveLp)
  exact top_unique (htop ▸ hpack.trans hcover)

theorem counterexample :
    ∃ (f : ℝ → Sample → ℝ) (F : ℝ → Lp ℝ 2 probability),
      (∀ x, Continuous (f x)) ∧
      (∀ x w, |f x w| ≤ 1) ∧
      (∀ x, Measure.map (f x) probability = Measure.map (f 0) probability) ∧
      (∀ x, (F x : Sample → ℝ) =ᵐ[probability] f x) ∧
      (∀ δ ≥ 0, Measurable (modulus f δ) ∧
        (∫⁻ w, modulus f δ w ∂probability) ≤ ENNReal.ofReal (δ ^ 2)) ∧
      (∀ ε : ℝ≥0, ε ≤ 1 / 4 → Metric.externalCoveringNumber ε (range F) = ⊤) := by
  refine ⟨wave, waveLp, continuous_wave, wave_bounded, ?_, ?_, ?_, ?_⟩
  · exact fun x => (same_law x).trans (same_law 0).symm
  · exact fun x => (wave_memLp x).coeFn_toLp
  · exact fun δ hδ => ⟨modulus_measurable continuous_wave δ, wave_modulus δ hδ⟩
  · intro ε hε
    exact top_unique (infinite_covering_number ▸ Metric.externalCoveringNumber_anti hε)

end

end OMA.S_mo_392912

theorem OMA.solution : type_of% @OMA.S_mo_392912.main :=
  OMA.S_mo_392912.counterexample
