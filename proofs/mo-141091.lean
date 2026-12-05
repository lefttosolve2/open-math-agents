import OMAStatements.S_mo_141091

-- Problem: Degree of a function in $H^{\frac{1}{2}}(\mathbb{S}^1,\mathbb{S}^1)$
-- Upstream: formal-conjectures statements/mo-141091.lean:0 (declaration OMA.S_mo_141091.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory OMA.S_mo_141091 in
theorem OMA.solution : type_of% @OMA.S_mo_141091.main := by
  have hw : ∀ n : ℤ, weight (-n) = weight n := by
    intro n; simp [weight, abs_neg]
  have hwpos : ∀ n : ℤ, 0 < weight n := by
    intro n; unfold weight; positivity
  have hcoeff : ∀ (f : OMA.S_mo_141091.Circle → ℂ) (n : ℤ),
      fourierCoeff (fun x => (starRingEnd ℂ) (f x)) n =
        (starRingEnd ℂ) (fourierCoeff f (-n)) := by
    intro f n
    simp only [fourierCoeff, smul_eq_mul]
    rw [← integral_conj]
    congr 1
    ext x
    rw [map_mul, neg_neg, fourier_neg]
  intro f hf h1
  have hinv : (fun x => (f x)⁻¹) =ᵐ[haar] (fun x => (starRingEnd ℂ) (f x)) := by
    filter_upwards [h1] with x hx
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hx]
    simp
  refine ⟨hinv, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- MemLp of the inverse
    have hc : MemLp (fun x => (starRingEnd ℂ) (f x)) 2 haar :=
      hf.1.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hf.1.1)
        (ae_of_all _ fun x => (Complex.norm_conj _).symm)
    exact hc.ae_eq hinv.symm
  · -- weighted summability of the inverse
    have hfc : fourierCoeff (fun x => (f x)⁻¹) = fourierCoeff (fun x => (starRingEnd ℂ) (f x)) :=
      fourierCoeff_congr_ae hinv
    have : (fun n : ℤ => weight n * ‖fourierCoeff (fun x => (f x)⁻¹) n‖ ^ 2) =
        (fun n : ℤ => weight n * ‖fourierCoeff f n‖ ^ 2) ∘ (Equiv.neg ℤ) := by
      ext n
      simp only [hfc, hcoeff, Function.comp_apply, Equiv.neg_apply, Complex.norm_conj, hw]
    rw [this]
    exact (Equiv.neg ℤ).summable_iff.mpr hf.2
  · filter_upwards [h1] with x hx
    rw [norm_inv, hx, inv_one]
  · -- H^{-1/2}
    unfold HminusHalf
    refine Summable.of_nonneg_of_le (fun n => div_nonneg (sq_nonneg _) (hwpos n).le) ?_ hf.2
    intro n
    have hn : ‖angularDerivative f n‖ = |(n : ℝ)| * ‖fourierCoeff f n‖ := by
      simp [angularDerivative, Complex.norm_I]
    rw [hn, div_le_iff₀ (hwpos n)]
    have h0 : 0 ≤ |(n : ℝ)| := abs_nonneg _
    have h2 : 0 ≤ ‖fourierCoeff f n‖ ^ 2 := sq_nonneg _
    unfold weight
    have : (|(n : ℝ)| * ‖fourierCoeff f n‖) ^ 2 = |(n : ℝ)| ^ 2 * ‖fourierCoeff f n‖ ^ 2 := by
      ring
    rw [this]
    nlinarith [mul_nonneg h0 h2, mul_nonneg (mul_nonneg h0 h0) h2]
  · -- pairing
    intro g hg
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ (hg.2.add hf.2)
    intro n
    have hn : ‖(starRingEnd ℂ) (fourierCoeff g n) * angularDerivative f n‖ =
        ‖fourierCoeff g n‖ * (|(n : ℝ)| * ‖fourierCoeff f n‖) := by
      simp [angularDerivative, Complex.norm_I]
    rw [hn]
    set a := ‖fourierCoeff g n‖
    set b := ‖fourierCoeff f n‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have h0 : 0 ≤ |(n : ℝ)| := abs_nonneg _
    unfold weight
    nlinarith [mul_nonneg h0 (sq_nonneg (a - b)), mul_nonneg ha hb, sq_nonneg a, sq_nonneg b,
      mul_nonneg h0 (mul_nonneg ha hb)]
  · -- the identity
    have hpt : ∀ n : ℤ, (starRingEnd ℂ) (fourierCoeff f n) * angularDerivative f n =
        Complex.I * ((n : ℂ) * (‖fourierCoeff f n‖ : ℂ) ^ 2) := by
      intro n
      unfold angularDerivative
      rw [← Complex.conj_mul']
      ring
    simp_rw [hpt]
    rw [tsum_mul_left, mul_div_cancel_left₀ _ Complex.I_ne_zero]
