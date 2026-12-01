import OMAStatements.S_mo_241906
import Mathlib

namespace W209G

open MeasureTheory Filter Topology ENNReal ProbabilityTheory OMA.S_mo_241906

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def L : E2 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ) + EuclideanSpace.proj 1

lemma L_apply (y : E2) : L y = y 0 + y 1 := rfl

def A : Set E2 := L ⁻¹' Set.Iic 0

lemma nbhd_one (ε : ℝ) (_hε : 0 < ε) :
    lpNbhd 1 A ε \ A = L ⁻¹' Set.Ioc 0 ε := by
  ext y
  simp only [lpNbhd, lpDist, A, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic,
    Set.mem_Ioc, not_le, L_apply]
  constructor
  · rintro ⟨⟨x, hx, hd⟩, hy⟩
    refine ⟨hy, ?_⟩
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two] at hd
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs] at hd
    have h0 := neg_abs_le (x 0 - y 0)
    have h1 := neg_abs_le (x 1 - y 1)
    linarith
  · rintro ⟨hy, hy2⟩
    refine ⟨⟨WithLp.toLp 2 (fun i => y i - (y 0 + y 1) / 2), ?_, ?_⟩, hy⟩
    · simp only
      linarith
    · rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs,
        sub_sub_cancel_left, abs_neg]
      rw [abs_of_pos (by linarith)]
      linarith

lemma nbhd_top (ε : ℝ) (_hε : 0 < ε) :
    lpNbhd ⊤ A ε \ A = L ⁻¹' Set.Ioc 0 (2 * ε) := by
  ext y
  simp only [lpNbhd, lpDist, A, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic,
    Set.mem_Ioc, not_le, L_apply]
  constructor
  · rintro ⟨⟨x, hx, hd⟩, hy⟩
    refine ⟨hy, ?_⟩
    have h0 := (PiLp.norm_apply_le (WithLp.toLp ⊤ (WithLp.ofLp (x - y)) :
      PiLp ⊤ (fun _ : Fin 2 => ℝ)) 0).trans hd
    have h1 := (PiLp.norm_apply_le (WithLp.toLp ⊤ (WithLp.ofLp (x - y)) :
      PiLp ⊤ (fun _ : Fin 2 => ℝ)) 1).trans hd
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs] at h0 h1
    have h0' := neg_abs_le (x 0 - y 0)
    have h1' := neg_abs_le (x 1 - y 1)
    linarith
  · rintro ⟨hy, hy2⟩
    refine ⟨⟨WithLp.toLp 2 (fun i => y i - (y 0 + y 1) / 2), ?_, ?_⟩, hy⟩
    · simp only
      linarith
    · rw [PiLp.norm_eq_ciSup]
      apply ciSup_le
      intro i
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs,
        sub_sub_cancel_left, abs_neg]
      rw [abs_of_pos (by linarith)]
      linarith

lemma L_ne : L ≠ 0 := by
  intro h
  have := congrArg (fun f : E2 →L[ℝ] ℝ => f (WithLp.toLp 2 (fun _ => (1:ℝ)))) h
  simp only [L_apply, zero_apply] at this
  norm_num at this

lemma map_L : ∃ v : NNReal, v ≠ 0 ∧ (stdGaussian E2).map L = gaussianReal 0 v := by
  refine ⟨(Var[L; stdGaussian E2]).toNNReal, ?_, ?_⟩
  · rw [variance_dual_stdGaussian]
    have : 0 < ‖L‖ := norm_pos_iff.2 L_ne
    intro h
    rw [Real.toNNReal_eq_zero] at h
    nlinarith
  · rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian]

lemma pdf_lower (v : NNReal) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    gaussianPDFReal 0 v 1 ≤ gaussianPDFReal 0 v x := by
  simp only [gaussianPDFReal_def, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Real.sqrt_nonneg _))
  apply Real.exp_le_exp.2
  rw [neg_div, neg_div, neg_le_neg_iff]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

lemma pdf_upper (v : NNReal) (x : ℝ) :
    gaussianPDFReal 0 v x ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
  simp only [gaussianPDFReal_def]
  apply mul_le_of_le_one_right (inv_nonneg.2 (Real.sqrt_nonneg _))
  apply Real.exp_le_one_iff.2
  rw [neg_div]
  apply neg_nonpos.2
  positivity

lemma g_lower (v : NNReal) (hv : v ≠ 0) (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1) :
    ENNReal.ofReal (gaussianPDFReal 0 v 1) ≤ gaussianReal 0 v (Set.Ioc 0 δ) / ENNReal.ofReal δ := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using h0)) (Or.inl ENNReal.ofReal_ne_top),
    gaussianReal_apply _ hv]
  calc ENNReal.ofReal (gaussianPDFReal 0 v 1) * ENNReal.ofReal δ
      = ∫⁻ x in Set.Ioc 0 δ, ENNReal.ofReal (gaussianPDFReal 0 v 1) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    _ ≤ ∫⁻ x in Set.Ioc 0 δ, gaussianPDF 0 v x := by
        apply setLIntegral_mono' measurableSet_Ioc
        intro x hx
        rw [gaussianPDF]
        exact ENNReal.ofReal_le_ofReal (pdf_lower v x hx.1.le (hx.2.trans h1))

lemma g_upper (v : NNReal) (hv : v ≠ 0) (δ : ℝ) (h0 : 0 < δ) :
    gaussianReal 0 v (Set.Ioc 0 δ) / ENNReal.ofReal δ ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹) := by
  rw [ENNReal.div_le_iff (by simpa using h0) ENNReal.ofReal_ne_top, gaussianReal_apply _ hv]
  calc ∫⁻ x in Set.Ioc 0 δ, gaussianPDF 0 v x
      ≤ ∫⁻ x in Set.Ioc 0 δ, ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹) := by
        apply setLIntegral_mono' measurableSet_Ioc
        intro x _
        rw [gaussianPDF]
        exact ENNReal.ofReal_le_ofReal (pdf_upper v x)
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero]

end W209G

open MeasureTheory Filter Topology ENNReal ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_241906.main) := by
  intro h
  obtain ⟨v, hv, hmap⟩ := W209G.map_L
  have hg : ∀ δ, stdGaussian W209G.E2 (W209G.L ⁻¹' Set.Ioc 0 δ) =
      gaussianReal 0 v (Set.Ioc 0 δ) := by
    intro δ
    rw [← hmap, Measure.map_apply W209G.L.continuous.measurable measurableSet_Ioc]
  have hconv : Convex ℝ W209G.A :=
    (convex_Iic (0:ℝ)).linear_preimage (W209G.L : W209G.E2 →ₗ[ℝ] ℝ)
  have hclosed : IsClosed W209G.A := isClosed_Iic.preimage W209G.L.continuous
  have hint : (interior W209G.A).Nonempty := by
    refine ⟨WithLp.toLp 2 (fun _ => (-1:ℝ)), interior_maximal
      (Set.preimage_mono Set.Iio_subset_Iic_self) (isOpen_Iio.preimage W209G.L.continuous) ?_⟩
    simp only [Set.mem_preimage, Set.mem_Iio, W209G.L_apply]
    norm_num
  have h1 := h 2 (by norm_num) 1 le_rfl W209G.A hconv hclosed hint
  have h2 := h 2 (by norm_num) ⊤ le_top W209G.A hconv hclosed hint
  set R := (∫⁻ x in frontier W209G.A, ENNReal.ofReal (OMA.S_mo_241906.gaussDensity 2 x)
    ∂OMA.S_mo_241906.surfaceMeasure 2) with hR
  set g : ℝ → ℝ≥0∞ := fun δ => gaussianReal 0 v (Set.Ioc 0 δ) with hgdef
  have F1 : Tendsto (fun ε : ℝ => g ε / ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 R) := by
    refine h1.congr' (eventually_mem_nhdsWithin.mono (fun ε hε => ?_))
    simp only
    rw [W209G.nbhd_one ε hε, hg]
  have F2 : Tendsto (fun ε : ℝ => g (2 * ε) / ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 R) := by
    refine h2.congr' (eventually_mem_nhdsWithin.mono (fun ε hε => ?_))
    simp only
    rw [W209G.nbhd_top ε hε, hg]
  have T : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_mem_nhdsWithin.mono (fun ε hε => ?_)⟩
    · have := ((continuous_const.mul continuous_id).tendsto' (0:ℝ) 0 (by simp) :
        Tendsto (fun ε : ℝ => 2 * ε) (𝓝 0) (𝓝 0))
      exact this.mono_left nhdsWithin_le_nhds
    · have : (0:ℝ) < ε := hε
      show (0:ℝ) < 2 * ε
      linarith
  have F3 : Tendsto (fun ε : ℝ => 2 * (g (2 * ε) / ENNReal.ofReal (2 * ε))) (𝓝[>] 0)
      (𝓝 (2 * R)) :=
    ENNReal.Tendsto.const_mul (F1.comp T) (Or.inr ENNReal.ofNat_ne_top)
  have F4 : Tendsto (fun ε : ℝ => g (2 * ε) / ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 (2 * R)) := by
    refine F3.congr' (eventually_mem_nhdsWithin.mono (fun ε hε => ?_))
    have hε' : (0:ℝ) < ε := hε
    simp only
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    calc 2 * (g (2 * ε) * (2⁻¹ * (ENNReal.ofReal ε)⁻¹))
        = g (2 * ε) * ((2 * 2⁻¹) * (ENNReal.ofReal ε)⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hRR : R = 2 * R := tendsto_nhds_unique F2 F4
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have hlow : ENNReal.ofReal (gaussianPDFReal 0 v 1) ≤ R :=
    ge_of_tendsto F1 (hev.mono (fun ε hε => W209G.g_lower v hv ε hε.1 hε.2.le))
  have hup : R ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹) :=
    le_of_tendsto F1 (hev.mono (fun ε hε => W209G.g_upper v hv ε hε.1))
  have hpos : 0 < ENNReal.ofReal (gaussianPDFReal 0 v 1) :=
    ENNReal.ofReal_pos.2 (gaussianPDFReal_pos 0 v 1 hv)
  have hR0 : R ≠ 0 := (lt_of_lt_of_le hpos hlow).ne'
  have hRt : R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  have := congrArg ENNReal.toReal hRR
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this
  have h0 : R.toReal = 0 := by linarith
  rcases (ENNReal.toReal_eq_zero_iff R).1 h0 with h | h
  · exact hR0 h
  · exact hRt h
