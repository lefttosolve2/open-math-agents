import OMAStatements.S_mo_460068

open MeasureTheory

private lemma measurable_inner (ψ φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hψ : Continuous ψ) (hφ : Continuous φ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      ψ p.2 ^ 2 * φ p.1 ^ 2 / ‖p.2 - p.1‖ ^ 2) := by
  have hnum : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      ψ p.2 ^ 2 * φ p.1 ^ 2) :=
    ((hψ.comp continuous_snd).pow 2 |>.mul ((hφ.comp continuous_fst).pow 2)).measurable
  have hden : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      ‖p.2 - p.1‖ ^ 2) :=
    ((continuous_snd.sub continuous_fst).norm.pow 2).measurable
  exact hnum.div hden

private lemma hardy_pointwise (K : ℝ)
    (hHardy : ∀ ψ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      HasCompactSupport ψ →
      ∫ x, ψ x ^ 2 / ‖x‖ ^ 2 ≤ K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2)
    (ψ φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψ_supp : HasCompactSupport ψ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    ∫ x, ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2 ≤
      K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2 := by
  have htop_ne0 : (((⊤ : ℕ∞) : WithTop ℕ∞)) ≠ 0 := by decide
  let ψy : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ψ (x + y)
  have hψy_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψy :=
    hψ_smooth.comp (contDiff_id.add contDiff_const)
  have hψy_supp : HasCompactSupport ψy :=
    hψ_supp.comp_homeomorph (Homeomorph.addRight y)
  have hhy := hHardy ψy hψy_smooth hψy_supp
  have hlhs : ∫ x, ψy x ^ 2 / ‖x‖ ^ 2 = ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2 := by
    simpa [ψy] using integral_add_right_eq_self (fun x => ψ x ^ 2 / ‖x - y‖ ^ 2) y
  have hfderiv_y : ∀ x, fderiv ℝ ψy x = fderiv ℝ ψ (x + y) := by
    intro x
    have h1 : HasFDerivAt (fun z => z + y) (ContinuousLinearMap.id ℝ _) x :=
      (hasFDerivAt_id x).add_const y
    have h2 : HasFDerivAt ψ (fderiv ℝ ψ (x + y)) (x + y) :=
      (hψ_smooth.differentiable htop_ne0 (x + y)).hasFDerivAt
    have hcomp := (h2.comp x h1).fderiv
    simpa [ψy, Function.comp_def] using hcomp
  have hrhs : ∫ x, ‖fderiv ℝ ψy x‖ ^ 2 = ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 := by
    simp_rw [hfderiv_y]
    exact integral_add_right_eq_self (fun x => ‖fderiv ℝ ψ x‖ ^ 2) y
  rw [hlhs, hrhs] at hhy
  have h1 : ∫ x, ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2 =
      φ y ^ 2 * ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2 := by
    rw [← integral_const_mul]
    congr 1; ext x; ring
  have h2 : ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2 =
      φ y ^ 2 * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 := by
    rw [← integral_const_mul]
    congr 1; ext x; ring
  rw [h1, h2]
  have hmul := mul_le_mul_of_nonneg_left hhy (sq_nonneg (φ y))
  linarith

private lemma measurable_lhs (ψ φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hψ : Continuous ψ) (hφ : Continuous φ) :
    AEStronglyMeasurable (fun y => ∫ x, ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2) volume :=
  ((measurable_inner ψ φ hψ hφ).stronglyMeasurable.integral_prod_right').aestronglyMeasurable

private lemma integrable_sq_of_compact (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hφ : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Integrable (fun y => φ y ^ 2) := by
  have hK : IsCompact (tsupport φ) := hφ_supp.isCompact
  have hKm : MeasurableSet (tsupport φ) := (isClosed_tsupport φ).measurableSet
  have hKfin : volume (tsupport φ) < ⊤ := hK.measure_lt_top
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hφ.pow 2).continuousOn
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := (tsupport φ).indicator (fun _ => max C 0)
  have hg : Integrable g := by
    rw [integrable_indicator_iff hKm]
    exact integrableOn_const (hs := hKfin.ne)
  refine Integrable.mono' hg (hφ.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  dsimp only [g]
  by_cases hy : y ∈ tsupport φ
  · rw [Set.indicator_of_mem hy]
    exact (hC y hy).trans (le_max_left C 0)
  · rw [Set.indicator_of_notMem hy]
    have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [h0]

private lemma hardy_conv (K : ℝ)
    (hHardy : ∀ ψ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      HasCompactSupport ψ →
      ∫ x, ψ x ^ 2 / ‖x‖ ^ 2 ≤ K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2)
    (ψ φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψ_supp : HasCompactSupport ψ)
    (hφ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    ∫ y, ∫ x, ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2
      ≤ K * ∫ y, ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2 := by
  have hpt := hardy_pointwise K hHardy ψ φ hψ_smooth hψ_supp
  have hφ2_int := integrable_sq_of_compact φ hφ_smooth.continuous hφ_supp
  have hrhs_int : Integrable (fun y => K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2) := by
    have heq : (fun y => K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2) =
        fun y => (K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2) * φ y ^ 2 := by
      ext y
      have h2 : ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2 =
          φ y ^ 2 * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 := by
        rw [← integral_const_mul]
        congr 1; ext x; ring
      rw [h2]; ring
    rw [heq]
    exact hφ2_int.const_mul _
  have hlhs_int : Integrable (fun y => ∫ x, ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2) := by
    refine Integrable.mono' hrhs_int (measurable_lhs ψ φ hψ_smooth.continuous hφ_smooth.continuous) ?_
    refine Filter.Eventually.of_forall fun y => ?_
    have hnn : 0 ≤ ∫ x, ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2 :=
      integral_nonneg fun x => by positivity
    rw [Real.norm_of_nonneg hnn]
    exact hpt y
  calc ∫ y, ∫ x, ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2
      ≤ ∫ y, K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2 := integral_mono hlhs_int hrhs_int hpt
    _ = K * ∫ y, ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2 := integral_const_mul K _

theorem OMA.solution : type_of% @OMA.S_mo_460068.main :=
  hardy_conv
