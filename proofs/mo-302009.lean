import OMAStatements.S_mo_302009
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Disproof of MathOverflow 302009

We show that not every quadratic polynomial vector field `X = P ∂_x + Q ∂_y` on `ℝ²` yields a
geodesic foliation on `M = ℝ² \ C` (`C = {y P - x Q = 0}`) with the local isocline property.

First, expressing the Riemannian metric `g` of the orthonormal frame
`{((x² + y²) / (y P - x Q)) · X, W}` (with `W(x, y) = h(x, y) · (x, y)`) via its dual coframe
`ω₁ = (y dx - x dy) / (x² + y²)` (which is closed) and `ω₂ = (-Q dx + P dy) / (h D)` (where
`D = y P - x Q`), we prove from the first variation of energy that any isocline geodesic through
`p ∈ M` forces `dω₂` to vanish at `p`, i.e., `(P_x + Q_y) · (h D) = P · ∂_x(h D) + Q · ∂_y(h D)`.

We then exhibit the explicit quadratic polynomial vector field (vanishing at the origin)
`P(x, y) = x/4 - 5y/3 + 2x²/3 - xy/2 + 2y²/3`, `Q(x, y) = x + x²/2`, for which the circle
`γ(t) = (cos t, 1/2 + sin t)` is an algebraic hyperbolic limit cycle contained in `M`. For every
smooth nowhere-vanishing radial field `W` on `M`, the periodic function
`Φ(t) = log (h(γ(t)) D(γ(t)) / (1 + (1/2) cos t)) - (4/3) sin t` would satisfy
`Φ'(t) = -(2/3) cos² t / (1 + (1/2) cos t) ≤ 0` with strict inequality on `(0, 1)`, contradicting
`Φ(2π) = Φ(0)`.
-/

open scoped ContDiff

namespace Mo302009

open OMA.S_mo_302009 MeasureTheory

lemma infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp
lemma infty_add_one_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp

lemma contDiffAt_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {s : ℝ} (hf : ContDiffAt ℝ ∞ f s) :
    ContDiffAt ℝ ∞ (deriv f) s :=
  (ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt.comp s
    (hf.fderiv_right (m := ∞) infty_add_one_le)

lemma hasDerivAt_prod {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => (f t, g t)) (f', g') x := by
  simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

/-- Every multivariate polynomial over `ℝ` in two variables evaluates smoothly on `ℝ²`. -/
lemma contDiff_eval_mvPoly (R : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => MvPolynomial.eval ![p.1, p.2] R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.eval_C] using contDiff_const
  | add f g hf hg => simpa [map_add] using hf.add hg
  | mul_X f i hf =>
    have hi : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ) i) := by
      fin_cases i
      · simpa using contDiff_fst
      · simpa using contDiff_snd
    simpa [map_mul, MvPolynomial.eval_X] using hf.mul hi

/-- A continuous function vanishing against all sine test functions on subintervals is zero. -/
lemma eq_zero_of_integral_sin_mul_eq_zero {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContinuousOn f I)
    (hint : ∀ a b : ℝ, a < b → Set.Icc a b ⊆ I →
      ∫ s in a..b, Real.sin (Real.pi * (s - a) / (b - a)) * f s = 0) :
    ∀ s ∈ I, f s = 0 := by
  intro s₀ hs₀
  by_contra hne
  have hpos_case : ∀ g : ℝ → ℝ, ContinuousOn g I → 0 < g s₀ →
      (∀ a b : ℝ, a < b → Set.Icc a b ⊆ I →
        ∫ s in a..b, Real.sin (Real.pi * (s - a) / (b - a)) * g s = 0) → False := by
    intro g hg hg0 hgint
    have hmem : {s : ℝ | s ∈ I ∧ g s₀ / 2 < g s} ∈ nhds s₀ := by
      have hc : ContinuousAt g s₀ := hg.continuousAt (hI.mem_nhds hs₀)
      exact Filter.inter_mem (hI.mem_nhds hs₀) (hc.eventually (lt_mem_nhds (half_lt_self hg0)))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
    let a := s₀ - δ / 2
    let b := s₀ + δ / 2
    have hab : a < b := by simp [a, b]; linarith
    have hsub : Set.Icc a b ⊆ {s : ℝ | s ∈ I ∧ g s₀ / 2 < g s} := fun s hs => by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      rcases hs with ⟨hs1, hs2⟩
      simp only [a, b] at hs1 hs2
      rw [abs_lt]; constructor <;> linarith
    have hsubI : Set.Icc a b ⊆ I := fun s hs => (hsub hs).1
    let φ : ℝ → ℝ := fun s => Real.sin (Real.pi * (s - a) / (b - a))
    have hφ_cont : Continuous φ :=
      Real.continuous_sin.comp
        ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _)
    have hφg_cont : ContinuousOn (fun s => φ s * g s) (Set.Icc a b) :=
      hφ_cont.continuousOn.mul (hg.mono hsubI)
    have hφg_nonneg : ∀ s ∈ Set.Icc a b, 0 ≤ φ s * g s := fun s hs => by
      have hsin : 0 ≤ φ s := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · exact div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hs.1)) (sub_pos.mpr hab).le
        · rw [div_le_iff₀ (sub_pos.mpr hab)]
          exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) Real.pi_pos.le
      exact mul_nonneg hsin (le_trans (half_pos hg0).le (hsub hs).2.le)
    have hs₀_mem : s₀ ∈ Set.Icc a b := ⟨by simp [a]; linarith, by simp [b]; linarith⟩
    have hφg_pos : 0 < φ s₀ * g s₀ := by
      have harg : Real.pi * (s₀ - a) / (b - a) = Real.pi / 2 := by
        have hba : b - a = δ := by simp [a, b]
        have hsa : s₀ - a = δ / 2 := by simp [a]
        rw [hba, hsa]; field_simp [hδ.ne']
      have hsin : φ s₀ = 1 := by simp only [φ, harg, Real.sin_pi_div_two]
      rw [hsin, one_mul]; exact hg0
    have hint_pos : 0 < ∫ s in a..b, φ s * g s :=
      intervalIntegral.integral_pos hab hφg_cont
        (fun s hs => hφg_nonneg s (Set.Ioc_subset_Icc_self hs)) ⟨s₀, hs₀_mem, hφg_pos⟩
    linarith [hgint a b hab hsubI]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine hpos_case (fun s => -f s) hf.neg (neg_pos.mpr hlt) fun a b hab hsub => ?_
    have : (fun s => Real.sin (Real.pi * (s - a) / (b - a)) * -f s) =
        fun s => -(Real.sin (Real.pi * (s - a) / (b - a)) * f s) := funext fun s => mul_neg _ _
    rw [this, intervalIntegral.integral_neg, hint a b hab hsub, neg_zero]
  · exact hpos_case f hf hgt hint

/-- A continuous real function on a nonempty open interval with constant square is constant. -/
lemma eq_of_sq_eq_const {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioo a b))
    {C : ℝ} (hsq : ∀ s ∈ Set.Ioo a b, f s ^ 2 = C) {s s₀ : ℝ}
    (hs : s ∈ Set.Ioo a b) (hs₀ : s₀ ∈ Set.Ioo a b) :
    f s = f s₀ := by
  have heq : f s ^ 2 = f s₀ ^ 2 := (hsq s hs).trans (hsq s₀ hs₀).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
  · exact h
  · by_cases h0 : f s₀ = 0
    · rw [h, h0, neg_zero]
    · exfalso
      have hC : 0 < C := by rw [← hsq s₀ hs₀]; exact sq_pos_of_ne_zero h0
      have hconn : IsPreconnected (f '' Set.Ioo a b) :=
        isPreconnected_Ioo.image f hf
      have h0mem : (0 : ℝ) ∈ Set.uIcc (f s) (f s₀) := by
        rw [h, Set.mem_uIcc]
        rcases lt_or_gt_of_ne h0 with hn | hp
        · exact Or.inr ⟨hn.le, by linarith⟩
        · exact Or.inl ⟨by linarith, hp.le⟩
      have hmem : (0 : ℝ) ∈ f '' Set.Ioo a b :=
        hconn.ordConnected.uIcc_subset ⟨s, hs, rfl⟩ ⟨s₀, hs₀, rfl⟩ h0mem
      obtain ⟨t, ht, hft⟩ := hmem
      have := hsq t ht
      rw [hft, zero_pow two_ne_zero] at this
      linarith

/-- Cartan's first-variation identity for a smooth planar 1-form `A dx + B dy`. -/
lemma hasDerivAt_oneForm_var {M : Set (ℝ × ℝ)} (hM : IsOpen M)
    {A B : ℝ × ℝ → ℝ} (hA : ContDiffOn ℝ ∞ A M) (hB : ContDiffOn ℝ ∞ B M)
    {I : Set ℝ} (hI : IsOpen I) {α η : ℝ → ℝ × ℝ}
    (hα : ContDiffOn ℝ ∞ α I) (hη : ContDiffOn ℝ ∞ η I)
    {s : ℝ} (hs : s ∈ I) (hαs : α s ∈ M) :
    let Ax := fderiv ℝ A (α s) (1, 0)
    let Ay := fderiv ℝ A (α s) (0, 1)
    let Bx := fderiv ℝ B (α s) (1, 0)
    let By := fderiv ℝ B (α s) (0, 1)
    let _ := (Ax, By)
    HasDerivAt
      (fun r : ℝ =>
        A (α s + r • η s) * (deriv α s + r • deriv η s).1 +
          B (α s + r • η s) * (deriv α s + r • deriv η s).2)
      (deriv (fun τ => A (α τ) * (η τ).1 + B (α τ) * (η τ).2) s +
        (Bx - Ay) * ((η s).1 * (deriv α s).2 - (η s).2 * (deriv α s).1))
      0 := by
  intro Ax Ay Bx By _
  have hAd : DifferentiableAt ℝ A (α s) :=
    (hA.contDiffAt (hM.mem_nhds hαs)).differentiableAt infty_ne_zero
  have hBd : DifferentiableAt ℝ B (α s) :=
    (hB.contDiffAt (hM.mem_nhds hαs)).differentiableAt infty_ne_zero
  have hαd : HasDerivAt α (deriv α s) s :=
    ((hα.contDiffAt (hI.mem_nhds hs)).differentiableAt infty_ne_zero).hasDerivAt
  have hηd : HasDerivAt η (deriv η s) s :=
    ((hη.contDiffAt (hI.mem_nhds hs)).differentiableAt infty_ne_zero).hasDerivAt
  have decomp : ∀ (L : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ),
      L v = v.1 * L (1, 0) + v.2 * L (0, 1) := fun L v => by
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hγ : HasDerivAt (fun r : ℝ => α s + r • η s) (η s) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (η s)).const_add (α s)
  have hγ' : HasDerivAt (fun r : ℝ => deriv α s + r • deriv η s) (deriv η s) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (deriv η s)).const_add (deriv α s)
  have hγ'1 : HasDerivAt (fun r : ℝ => (deriv α s + r • deriv η s).1) (deriv η s).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ'
  have hγ'2 : HasDerivAt (fun r : ℝ => (deriv α s + r • deriv η s).2) (deriv η s).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ'
  have hAd0 : HasFDerivAt A (fderiv ℝ A (α s)) (α s + (0 : ℝ) • η s) := by
    simpa using hAd.hasFDerivAt
  have hBd0 : HasFDerivAt B (fderiv ℝ B (α s)) (α s + (0 : ℝ) • η s) := by
    simpa using hBd.hasFDerivAt
  have hAr : HasDerivAt (fun r : ℝ => A (α s + r • η s)) ((η s).1 * Ax + (η s).2 * Ay) 0 := by
    have h := hAd0.comp_hasDerivAt 0 hγ
    rwa [decomp (fderiv ℝ A (α s)) (η s)] at h
  have hBr : HasDerivAt (fun r : ℝ => B (α s + r • η s)) ((η s).1 * Bx + (η s).2 * By) 0 := by
    have h := hBd0.comp_hasDerivAt 0 hγ
    rwa [decomp (fderiv ℝ B (α s)) (η s)] at h
  have hr := ((hAr.mul hγ'1).add (hBr.mul hγ'2))
  -- Also compute d/ds [A(α s) η₁(s) + B(α s) η₂(s)]
  have hAs : HasDerivAt (fun τ => A (α τ)) ((deriv α s).1 * Ax + (deriv α s).2 * Ay) s := by
    have h := hAd.hasFDerivAt.comp_hasDerivAt s hαd
    rwa [decomp (fderiv ℝ A (α s)) (deriv α s)] at h
  have hBs : HasDerivAt (fun τ => B (α τ)) ((deriv α s).1 * Bx + (deriv α s).2 * By) s := by
    have h := hBd.hasFDerivAt.comp_hasDerivAt s hαd
    rwa [decomp (fderiv ℝ B (α s)) (deriv α s)] at h
  have hη1 : HasDerivAt (fun τ => (η τ).1) (deriv η s).1 s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hηd
  have hη2 : HasDerivAt (fun τ => (η τ).2) (deriv η s).2 s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hηd
  have hds : deriv (fun τ => A (α τ) * (η τ).1 + B (α τ) * (η τ).2) s =
      ((deriv α s).1 * Ax + (deriv α s).2 * Ay) * (η s).1 + A (α s) * (deriv η s).1 +
        (((deriv α s).1 * Bx + (deriv α s).2 * By) * (η s).2 + B (α s) * (deriv η s).2) :=
    ((hAs.mul hη1).add (hBs.mul hη2)).deriv
  refine hr.congr_deriv ?_
  rw [hds]
  simp only [zero_smul, add_zero]
  ring

/-- Parametric differentiation of the Riemannian energy along a compact subinterval `[a, b]`. -/
lemma energy_first_variation {M : Set (ℝ × ℝ)} (hM : IsOpen M)
    {A₁ B₁ A₂ B₂ : ℝ × ℝ → ℝ}
    (hA₁ : ContDiffOn ℝ ∞ A₁ M) (hB₁ : ContDiffOn ℝ ∞ B₁ M)
    (hA₂ : ContDiffOn ℝ ∞ A₂ M) (hB₂ : ContDiffOn ℝ ∞ B₂ M)
    (hcurl₁ : ∀ p ∈ M, fderiv ℝ B₁ p (1, 0) - fderiv ℝ A₁ p (0, 1) = 0)
    {g : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ}
    (hg : ∀ p ∈ M, ∀ u v : ℝ × ℝ,
      g p u v = (A₁ p * u.1 + B₁ p * u.2) * (A₁ p * v.1 + B₁ p * v.2) +
        (A₂ p * u.1 + B₂ p * u.2) * (A₂ p * v.1 + B₂ p * v.2))
    {I : Set ℝ} {α : ℝ → ℝ × ℝ} (hgeo : IsGeodesicOn M g α I)
    {a b : ℝ} (hab : a < b) (hsub : Set.Icc a b ⊆ I)
    {η : ℝ → ℝ × ℝ} (hη : ContDiffOn ℝ ∞ η I) (hηa : η a = 0) (hηb : η b = 0) :
    let ξ₁ : ℝ → ℝ := fun s => A₁ (α s) * (deriv α s).1 + B₁ (α s) * (deriv α s).2
    let ξ₂ : ℝ → ℝ := fun s => A₂ (α s) * (deriv α s).1 + B₂ (α s) * (deriv α s).2
    let curl₂ : ℝ × ℝ → ℝ := fun p => fderiv ℝ B₂ p (1, 0) - fderiv ℝ A₂ p (0, 1)
    ∫ s in a..b,
      (ξ₁ s * deriv (fun τ => A₁ (α τ) * (η τ).1 + B₁ (α τ) * (η τ).2) s +
        ξ₂ s * deriv (fun τ => A₂ (α τ) * (η τ).1 + B₂ (α τ) * (η τ).2) s +
        ξ₂ s * curl₂ (α s) * ((η s).1 * (deriv α s).2 - (η s).2 * (deriv α s).1)) = 0 := by
  rcases hgeo with ⟨hI, hα, hαM, _, hvar⟩
  intro ξ₁ ξ₂ curl₂
  -- Choose δ > 0 so that α s + r • η s ∈ M for all (r, s) ∈ [-δ, δ] × [a, b]
  let Φ : ℝ × ℝ → ℝ × ℝ := fun rs => α rs.2 + rs.1 • η rs.2
  have hΦ_cont : ContinuousOn Φ (Set.univ ×ˢ Set.Icc a b) :=
    ((hα.continuousOn.mono hsub).comp continuousOn_snd (fun rs hrs => hrs.2)).add
      (continuousOn_fst.smul
        ((hη.continuousOn.mono hsub).comp continuousOn_snd (fun rs hrs => hrs.2)))
  have hU : IsOpen {rs : ℝ × ℝ | rs.2 ∈ I ∧ Φ rs ∈ M} := by
    have hΦI : ContinuousOn Φ (Set.univ ×ˢ I) :=
      (hα.continuousOn.comp continuousOn_snd (fun rs hrs => hrs.2)).add
        (continuousOn_fst.smul (hη.continuousOn.comp continuousOn_snd (fun rs hrs => hrs.2)))
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ I) := isOpen_univ.prod hI
    have hpre : IsOpen (((Set.univ : Set ℝ) ×ˢ I) ∩ Φ ⁻¹' M) :=
      hΦI.isOpen_inter_preimage hopen hM
    convert hpre using 1; ext ⟨r, t⟩; simp
  have hslice : ({(0 : ℝ)} : Set ℝ) ×ˢ Set.Icc a b ⊆ {rs : ℝ × ℝ | rs.2 ∈ I ∧ Φ rs ∈ M} := by
    rintro ⟨r, s⟩ ⟨hr, hs⟩
    have hr0 : r = 0 := Set.mem_singleton_iff.mp hr
    exact ⟨hsub hs, by simp [Φ, hr0, hαM s (hsub hs)]⟩
  obtain ⟨V₁, V₂, hV₁, _, h0V₁, hKV₂, hVsub⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ))) (isCompact_Icc (a := a) (b := b)) hU hslice
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hV₁ (0 : ℝ) (h0V₁ (Set.mem_singleton (0 : ℝ)))
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hbox : ∀ r ∈ Set.Icc (-δ) δ, ∀ s ∈ Set.Icc a b, α s + r • η s ∈ M := fun r hr s hs => by
    have hrV : r ∈ V₁ := hball (by
      rcases hr with ⟨hr1, hr2⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [show δ = δ₀ / 2 from rfl])
    exact (hVsub (Set.mk_mem_prod hrV (hKV₂ hs))).2
  -- Smoothness of α' and η' on I
  have hα' : ContDiffOn ℝ ∞ (deriv α) I := fun s hs =>
    (contDiffAt_deriv (hα.contDiffAt (hI.mem_nhds hs))).contDiffWithinAt
  have hη' : ContDiffOn ℝ ∞ (deriv η) I := fun s hs =>
    (contDiffAt_deriv (hη.contDiffAt (hI.mem_nhds hs))).contDiffWithinAt
  let ω₁ : ℝ → ℝ → ℝ := fun r s =>
    A₁ (α s + r • η s) * (deriv α s + r • deriv η s).1 +
      B₁ (α s + r • η s) * (deriv α s + r • deriv η s).2
  let ω₂ : ℝ → ℝ → ℝ := fun r s =>
    A₂ (α s + r • η s) * (deriv α s + r • deriv η s).1 +
      B₂ (α s + r • η s) * (deriv α s + r • deriv η s).2
  let F : ℝ → ℝ → ℝ := fun r s =>
    g (α s + r • η s) (deriv α s + r • deriv η s) (deriv α s + r • deriv η s)
  let F' : ℝ → ℝ → ℝ := fun r s =>
    2 * ω₁ r s *
      ((fderiv ℝ A₁ (α s + r • η s) (η s)) * (deriv α s + r • deriv η s).1 +
        A₁ (α s + r • η s) * (deriv η s).1 +
        (fderiv ℝ B₁ (α s + r • η s) (η s)) * (deriv α s + r • deriv η s).2 +
        B₁ (α s + r • η s) * (deriv η s).2) +
    2 * ω₂ r s *
      ((fderiv ℝ A₂ (α s + r • η s) (η s)) * (deriv α s + r • deriv η s).1 +
        A₂ (α s + r • η s) * (deriv η s).1 +
        (fderiv ℝ B₂ (α s + r • η s) (η s)) * (deriv α s + r • deriv η s).2 +
        B₂ (α s + r • η s) * (deriv η s).2)
  have hF_eq : ∀ r ∈ Set.Icc (-δ) δ, ∀ s ∈ Set.Icc a b,
      F r s = ω₁ r s ^ 2 + ω₂ r s ^ 2 := fun r hr s hs => by
    simp only [F, hg _ (hbox r hr s hs), ω₁, ω₂, sq]
  have hF'_cont : ContinuousOn (fun rs : ℝ × ℝ => F' rs.1 rs.2)
      (Set.Icc (-δ) δ ×ˢ Set.Icc a b) := by
    have hK_sub : ∀ rs ∈ Set.Icc (-δ) δ ×ˢ Set.Icc a b, Φ rs ∈ M :=
      fun rs hrs => hbox rs.1 hrs.1 rs.2 hrs.2
    have hΦK : ContinuousOn Φ (Set.Icc (-δ) δ ×ˢ Set.Icc a b) :=
      hΦ_cont.mono fun rs hrs => ⟨Set.mem_univ _, hrs.2⟩
    have hcA : ∀ {C : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ C M →
        ContinuousOn (fun rs : ℝ × ℝ => C (Φ rs)) (Set.Icc (-δ) δ ×ˢ Set.Icc a b) :=
      fun hC => hC.continuousOn.comp hΦK hK_sub
    have hcdA : ∀ {C : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ C M →
        ContinuousOn (fun rs : ℝ × ℝ => fderiv ℝ C (Φ rs) (η rs.2))
          (Set.Icc (-δ) δ ×ˢ Set.Icc a b) := fun {C} hC => by
      have hdf : ContinuousOn (fderiv ℝ C) M := fun p hp =>
        ((hC.contDiffAt (hM.mem_nhds hp)).fderiv_right
          (m := ∞) infty_add_one_le).continuousAt.continuousWithinAt
      exact (hdf.comp hΦK hK_sub).clm_apply
        ((hη.continuousOn.mono hsub).comp continuousOn_snd fun rs hrs => hrs.2)
    have hvel : ContinuousOn (fun rs : ℝ × ℝ => deriv α rs.2 + rs.1 • deriv η rs.2)
        (Set.Icc (-δ) δ ×ˢ Set.Icc a b) :=
      ((hα'.continuousOn.mono hsub).comp continuousOn_snd (fun rs hrs => hrs.2)).add
        (continuousOn_fst.smul
          ((hη'.continuousOn.mono hsub).comp continuousOn_snd (fun rs hrs => hrs.2)))
    have hη'K : ContinuousOn (fun rs : ℝ × ℝ => deriv η rs.2)
        (Set.Icc (-δ) δ ×ˢ Set.Icc a b) :=
      (hη'.continuousOn.mono hsub).comp continuousOn_snd (fun rs hrs => hrs.2)
    have hω1 : ContinuousOn (fun rs : ℝ × ℝ => ω₁ rs.1 rs.2)
        (Set.Icc (-δ) δ ×ˢ Set.Icc a b) :=
      ((hcA hA₁).mul (continuous_fst.comp_continuousOn hvel)).add
        ((hcA hB₁).mul (continuous_snd.comp_continuousOn hvel))
    have hω2 : ContinuousOn (fun rs : ℝ × ℝ => ω₂ rs.1 rs.2)
        (Set.Icc (-δ) δ ×ˢ Set.Icc a b) :=
      ((hcA hA₂).mul (continuous_fst.comp_continuousOn hvel)).add
        ((hcA hB₂).mul (continuous_snd.comp_continuousOn hvel))
    have hd1 : ContinuousOn
        (fun rs : ℝ × ℝ =>
          (fderiv ℝ A₁ (Φ rs) (η rs.2)) * (deriv α rs.2 + rs.1 • deriv η rs.2).1 +
            A₁ (Φ rs) * (deriv η rs.2).1 +
            (fderiv ℝ B₁ (Φ rs) (η rs.2)) * (deriv α rs.2 + rs.1 • deriv η rs.2).2 +
            B₁ (Φ rs) * (deriv η rs.2).2)
        (Set.Icc (-δ) δ ×ˢ Set.Icc a b) :=
      ((((hcdA hA₁).mul (continuous_fst.comp_continuousOn hvel)).add
        ((hcA hA₁).mul (continuous_fst.comp_continuousOn hη'K))).add
        ((hcdA hB₁).mul (continuous_snd.comp_continuousOn hvel))).add
        ((hcA hB₁).mul (continuous_snd.comp_continuousOn hη'K))
    have hd2 : ContinuousOn
        (fun rs : ℝ × ℝ =>
          (fderiv ℝ A₂ (Φ rs) (η rs.2)) * (deriv α rs.2 + rs.1 • deriv η rs.2).1 +
            A₂ (Φ rs) * (deriv η rs.2).1 +
            (fderiv ℝ B₂ (Φ rs) (η rs.2)) * (deriv α rs.2 + rs.1 • deriv η rs.2).2 +
            B₂ (Φ rs) * (deriv η rs.2).2)
        (Set.Icc (-δ) δ ×ˢ Set.Icc a b) :=
      ((((hcdA hA₂).mul (continuous_fst.comp_continuousOn hvel)).add
        ((hcA hA₂).mul (continuous_fst.comp_continuousOn hη'K))).add
        ((hcdA hB₂).mul (continuous_snd.comp_continuousOn hvel))).add
        ((hcA hB₂).mul (continuous_snd.comp_continuousOn hη'K))
    exact ((continuousOn_const.mul hω1).mul hd1).add ((continuousOn_const.mul hω2).mul hd2)
  obtain ⟨BND, hBND⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont
  have hF_der : ∀ r ∈ Set.Ioo (-δ) δ, ∀ s ∈ Set.Icc a b,
      HasDerivAt (fun t => F t s) (F' r s) r := fun r hr s hs => by
    have hr' : r ∈ Set.Icc (-δ) δ := Set.Ioo_subset_Icc_self hr
    have hpm : α s + r • η s ∈ M := hbox r hr' s hs
    have hγ : HasDerivAt (fun t : ℝ => α s + t • η s) (η s) r := by
      simpa using ((hasDerivAt_id r).smul_const (η s)).const_add (α s)
    have hγ' : HasDerivAt (fun t : ℝ => deriv α s + t • deriv η s) (deriv η s) r := by
      simpa using ((hasDerivAt_id r).smul_const (deriv η s)).const_add (deriv α s)
    have hγ'1 : HasDerivAt (fun t : ℝ => (deriv α s + t • deriv η s).1) (deriv η s).1 r :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hγ'
    have hγ'2 : HasDerivAt (fun t : ℝ => (deriv α s + t • deriv η s).2) (deriv η s).2 r :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hγ'
    have hdω : ∀ {C D : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ C M → ContDiffOn ℝ ∞ D M →
        HasDerivAt
          (fun t : ℝ => C (α s + t • η s) * (deriv α s + t • deriv η s).1 +
            D (α s + t • η s) * (deriv α s + t • deriv η s).2)
          (fderiv ℝ C (α s + r • η s) (η s) * (deriv α s + r • deriv η s).1 +
            C (α s + r • η s) * (deriv η s).1 +
            fderiv ℝ D (α s + r • η s) (η s) * (deriv α s + r • deriv η s).2 +
            D (α s + r • η s) * (deriv η s).2) r := fun hC hD => by
      have hCd := ((hC.contDiffAt (hM.mem_nhds hpm)).differentiableAt
        infty_ne_zero).hasFDerivAt.comp_hasDerivAt r hγ
      have hDd := ((hD.contDiffAt (hM.mem_nhds hpm)).differentiableAt
        infty_ne_zero).hasFDerivAt.comp_hasDerivAt r hγ
      exact ((hCd.mul hγ'1).add (hDd.mul hγ'2)).congr_deriv (by simp only [Function.comp_apply]; ring)
    have h1 := (hdω hA₁ hB₁).pow 2
    have h2 := (hdω hA₂ hB₂).pow 2
    have hsum : HasDerivAt (fun t => ω₁ t s ^ 2 + ω₂ t s ^ 2) (F' r s) r := by
      refine (h1.add h2).congr_deriv ?_
      simp only [F', ω₁, ω₂, Nat.cast_ofNat]; ring
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    exact hF_eq t (Set.Ioo_subset_Icc_self ht) s hs
  have hF_meas : ∀ᶠ r in nhds (0 : ℝ),
      AEStronglyMeasurable (F r) (volume.restrict (Set.uIoc a b)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩] with r hr
    have hr' : r ∈ Set.Icc (-δ) δ := Set.Ioo_subset_Icc_self hr
    have hc : ContinuousOn (F r) (Set.Icc a b) := by
      have h1 : ContinuousOn (fun s => ω₁ r s ^ 2 + ω₂ r s ^ 2) (Set.Icc a b) := by
        have hγs : ContinuousOn (fun s => α s + r • η s) (Set.Icc a b) :=
          (hα.continuousOn.mono hsub).add
            ((continuousOn_const (c := r)).smul (hη.continuousOn.mono hsub))
        have hvs : ContinuousOn (fun s => deriv α s + r • deriv η s) (Set.Icc a b) :=
          (hα'.continuousOn.mono hsub).add
            ((continuousOn_const (c := r)).smul (hη'.continuousOn.mono hsub))
        have hm : Set.MapsTo (fun s => α s + r • η s) (Set.Icc a b) M :=
          fun s hs => hbox r hr' s hs
        exact (((hA₁.continuousOn.comp hγs hm).mul (continuous_fst.comp_continuousOn hvs)).add
          ((hB₁.continuousOn.comp hγs hm).mul (continuous_snd.comp_continuousOn hvs))).pow 2 |>.add
          ((((hA₂.continuousOn.comp hγs hm).mul (continuous_fst.comp_continuousOn hvs)).add
          ((hB₂.continuousOn.comp hγs hm).mul (continuous_snd.comp_continuousOn hvs))).pow 2)
      exact h1.congr fun s hs => hF_eq r hr' s hs
    rw [Set.uIoc_of_le hab.le]
    exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF0_int : IntervalIntegrable (F 0) volume a b := by
    have hr' : (0 : ℝ) ∈ Set.Icc (-δ) δ := ⟨by linarith, by linarith⟩
    have hc : ContinuousOn (F 0) (Set.Icc a b) := by
      have hm : Set.MapsTo α (Set.Icc a b) M := fun s hs => hαM s (hsub hs)
      have hαc := hα.continuousOn.mono hsub
      have hvc := hα'.continuousOn.mono hsub
      have h1 : ContinuousOn (fun s => (A₁ (α s) * (deriv α s).1 + B₁ (α s) * (deriv α s).2) ^ 2 +
          (A₂ (α s) * (deriv α s).1 + B₂ (α s) * (deriv α s).2) ^ 2) (Set.Icc a b) :=
        ((((hA₁.continuousOn.comp hαc hm).mul (continuous_fst.comp_continuousOn hvc)).add
          ((hB₁.continuousOn.comp hαc hm).mul (continuous_snd.comp_continuousOn hvc))).pow 2).add
          ((((hA₂.continuousOn.comp hαc hm).mul (continuous_fst.comp_continuousOn hvc)).add
          ((hB₂.continuousOn.comp hαc hm).mul (continuous_snd.comp_continuousOn hvc))).pow 2)
      exact h1.congr fun s hs => by simpa [ω₁, ω₂] using hF_eq 0 hr' s hs
    exact hc.intervalIntegrable_of_Icc hab.le
  have hF'0_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Set.uIoc a b)) := by
    have hr' : (0 : ℝ) ∈ Set.Icc (-δ) δ := ⟨by linarith, by linarith⟩
    have hc : ContinuousOn (F' 0) (Set.Icc a b) :=
      hF'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hr', hs⟩
    rw [Set.uIoc_of_le hab.le]
    exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hdom : ∀ᵐ s ∂volume, s ∈ Set.uIoc a b → ∀ r ∈ Metric.ball (0 : ℝ) δ,
      ‖F' r s‖ ≤ BND := by
    refine Filter.Eventually.of_forall fun s hs r hr => ?_
    rw [Set.uIoc_of_le hab.le] at hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hr
    exact hBND (r, s) ⟨⟨hr.1.le, hr.2.le⟩, Set.Ioc_subset_Icc_self hs⟩
  have hder_all : ∀ᵐ s ∂volume, s ∈ Set.uIoc a b → ∀ r ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun t => F t s) (F' r s) r := by
    refine Filter.Eventually.of_forall fun s hs r hr => ?_
    rw [Set.uIoc_of_le hab.le] at hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hr
    exact hF_der r hr s (Set.Ioc_subset_Icc_self hs)
  have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 hδ) hF_meas hF0_int hF'0_meas hdom
    (intervalIntegrable_const (μ := volume) (c := BND)) hder_all).2
  have hzero : ∫ s in a..b, F' 0 s = 0 := hleib.unique (hvar a b hab hsub η hη hηa hηb)
  -- Identify F' 0 s with 2 * (Cartan integrand) for every s ∈ [a, b]
  have hpt : ∀ s ∈ Set.Icc a b,
      F' 0 s = 2 *
        (ξ₁ s * deriv (fun τ => A₁ (α τ) * (η τ).1 + B₁ (α τ) * (η τ).2) s +
          ξ₂ s * deriv (fun τ => A₂ (α τ) * (η τ).1 + B₂ (α τ) * (η τ).2) s +
          ξ₂ s * curl₂ (α s) * ((η s).1 * (deriv α s).2 - (η s).2 * (deriv α s).1)) := by
    intro s hs
    have hsI : s ∈ I := hsub hs
    have hpm : α s ∈ M := hαM s hsI
    have hc1 := hasDerivAt_oneForm_var hM hA₁ hB₁ hI hα hη hsI hpm
    have hc2 := hasDerivAt_oneForm_var hM hA₂ hB₂ hI hα hη hsI hpm
    have hd := (hF_der 0 ⟨neg_lt_zero.mpr hδ, hδ⟩ s hs).unique <| by
      have hsum := (hc1.pow 2).add (hc2.pow 2)
      refine hsum.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩] with t ht
      exact hF_eq t (Set.Ioo_subset_Icc_self ht) s hs
    rw [hd]
    simp only [hcurl₁ (α s) hpm, zero_mul, add_zero, zero_smul, ξ₁, ξ₂, curl₂,
      Nat.cast_ofNat]
    ring
  have hint_eq : (∫ s in a..b, F' 0 s) = 2 * ∫ s in a..b,
      (ξ₁ s * deriv (fun τ => A₁ (α τ) * (η τ).1 + B₁ (α τ) * (η τ).2) s +
        ξ₂ s * deriv (fun τ => A₂ (α τ) * (η τ).1 + B₂ (α τ) * (η τ).2) s +
        ξ₂ s * curl₂ (α s) * ((η s).1 * (deriv α s).2 - (η s).2 * (deriv α s).1)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s hs => by
      rw [Set.uIcc_of_le hab.le] at hs; exact hpt s hs
  linarith

/-- Necessary condition for an isocline geodesic through `p ∈ M`: at `p`, the coframe `ω₂` is
closed, yielding `(P_x(p) + Q_y(p)) · (h(p) D(p)) = P(p) · ∂_x(h D)(p) + Q(p) · ∂_y(h D)(p)`. -/
lemma isocline_implies_div_eq (P Q : MvPolynomial (Fin 2) ℝ) (W : ℝ × ℝ → ℝ × ℝ)
    (hW : IsSmoothRadialField (surfaceDomain P Q) W) :
    let M := surfaceDomain P Q
    let fP : ℝ × ℝ → ℝ := fun p => MvPolynomial.eval ![p.1, p.2] P
    let fQ : ℝ × ℝ → ℝ := fun p => MvPolynomial.eval ![p.1, p.2] Q
    let D : ℝ × ℝ → ℝ := fun p => p.2 * fP p - p.1 * fQ p
    let h : ℝ × ℝ → ℝ := fun p => (p.1 * (W p).1 + p.2 * (W p).2) / (p.1 ^ 2 + p.2 ^ 2)
    let K : ℝ × ℝ → ℝ := fun p => h p * D p
    ∀ p ∈ M, (∃ α : ℝ → ℝ × ℝ, IsIsoclineThrough P Q W p α) →
      (fderiv ℝ fP p (1, 0) + fderiv ℝ fQ p (0, 1)) * K p =
        fP p * fderiv ℝ K p (1, 0) + fQ p * fderiv ℝ K p (0, 1) := by
  intro M fP fQ D h K p hp ⟨α, s₀, ε, θ, hε, hα0, _, hgeo, htrans, hang⟩
  rcases hW with ⟨hW_sm, hW_ne, hW_rad⟩
  have hfP : ContDiff ℝ ∞ fP := contDiff_eval_mvPoly P
  have hfQ : ContDiff ℝ ∞ fQ := contDiff_eval_mvPoly Q
  have hD : ContDiff ℝ ∞ D := (contDiff_snd.mul hfP).sub (contDiff_fst.mul hfQ)
  have hD_ne : ∀ q ∈ M, D q ≠ 0 := fun q hq => hq
  have hM_open : IsOpen M := isOpen_compl_iff.mpr (isClosed_eq hD.continuous continuous_const)
  have hr2_pos : ∀ q ∈ M, 0 < q.1 ^ 2 + q.2 ^ 2 := fun q hq => by
    by_contra hle
    have hq1 : q.1 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
    have hq2 : q.2 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
    exact hD_ne q hq (by simp [D, hq1, hq2])
  have hW_eq : ∀ q ∈ M, W q = h q • q := fun q hq => by
    obtain ⟨c, hc⟩ := hW_rad q hq
    have hne : q.1 ^ 2 + q.2 ^ 2 ≠ 0 := (hr2_pos q hq).ne'
    have hceq : h q = c := by
      simp only [h, hc, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp [hne]
    rw [hceq, hc]
  have hh_ne : ∀ q ∈ M, h q ≠ 0 := fun q hq h0 =>
    hW_ne q hq (by rw [hW_eq q hq, h0, zero_smul])
  have hh_sm : ContDiffOn ℝ ∞ h M :=
    ((contDiffOn_fst.mul (contDiff_fst.comp_contDiffOn hW_sm)).add
      (contDiffOn_snd.mul (contDiff_snd.comp_contDiffOn hW_sm))).div
      ((contDiffOn_fst.pow 2).add (contDiffOn_snd.pow 2))
      fun q hq => (hr2_pos q hq).ne'
  have hK_sm : ContDiffOn ℝ ∞ K M := hh_sm.mul hD.contDiffOn
  have hK_ne : ∀ q ∈ M, K q ≠ 0 := fun q hq => mul_ne_zero (hh_ne q hq) (hD_ne q hq)
  -- Define dual coframe ω₁ = A₁ dx + B₁ dy, ω₂ = A₂ dx + B₂ dy
  let r2 : ℝ × ℝ → ℝ := fun q => q.1 ^ 2 + q.2 ^ 2
  let hr2_cd : ContDiff ℝ ∞ r2 := (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  let A₁ : ℝ × ℝ → ℝ := fun q => q.2 / r2 q
  let B₁ : ℝ × ℝ → ℝ := fun q => -q.1 / r2 q
  let A₂ : ℝ × ℝ → ℝ := fun q => -fQ q / K q
  let B₂ : ℝ × ℝ → ℝ := fun q => fP q / K q
  have hA₁ : ContDiffOn ℝ ∞ A₁ M :=
    contDiffOn_snd.div hr2_cd.contDiffOn fun q hq => (hr2_pos q hq).ne'
  have hB₁ : ContDiffOn ℝ ∞ B₁ M :=
    contDiffOn_fst.neg.div hr2_cd.contDiffOn fun q hq => (hr2_pos q hq).ne'
  have hA₂ : ContDiffOn ℝ ∞ A₂ M := hfQ.neg.contDiffOn.div hK_sm hK_ne
  have hB₂ : ContDiffOn ℝ ∞ B₂ M := hfP.contDiffOn.div hK_sm hK_ne
  -- Verify g = ω₁ ⊗ ω₁ + ω₂ ⊗ ω₂ on M
  let E₁ := flowFrameField P Q
  let g := frameMetric E₁ W
  have hg_eq : ∀ q ∈ M, ∀ u v : ℝ × ℝ,
      g q u v = (A₁ q * u.1 + B₁ q * u.2) * (A₁ q * v.1 + B₁ q * v.2) +
        (A₂ q * u.1 + B₂ q * u.2) * (A₂ q * v.1 + B₂ q * v.2) := by
    intro q hq u v
    have hrne : r2 q ≠ 0 := (hr2_pos q hq).ne'
    have hdne : D q ≠ 0 := hD_ne q hq
    have hhne : h q ≠ 0 := hh_ne q hq
    have hkne : K q ≠ 0 := hK_ne q hq
    have hdet : (E₁ q).1 * (W q).2 - (E₁ q).2 * (W q).1 = r2 q * h q := by
      simp only [E₁, flowFrameField, polyVecField, hW_eq q hq, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      change r2 q / D q * fP q * (h q * q.2) - r2 q / D q * fQ q * (h q * q.1) = r2 q * h q
      have hDdef : q.2 * fP q - q.1 * fQ q = D q := rfl
      field_simp [hdne]; linear_combination r2 q * h q * hDdef
    have h1 : ∀ w : ℝ × ℝ, (w.1 * (W q).2 - w.2 * (W q).1) / (r2 q * h q) =
        A₁ q * w.1 + B₁ q * w.2 := fun w => by
      simp only [hW_eq q hq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, A₁, B₁]
      field_simp [hrne, hhne]; ring
    have h2 : ∀ w : ℝ × ℝ, ((E₁ q).1 * w.2 - (E₁ q).2 * w.1) / (r2 q * h q) =
        A₂ q * w.1 + B₂ q * w.2 := fun w => by
      simp only [E₁, flowFrameField, polyVecField, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        A₂, B₂, K]
      change (r2 q / D q * fP q * w.2 - r2 q / D q * fQ q * w.1) / (r2 q * h q) =
        -fQ q / (h q * D q) * w.1 + fP q / (h q * D q) * w.2
      field_simp [hrne, hhne, hdne]; ring
    simp only [g, frameMetric, hdet, h1, h2]
  -- Verify curl(ω₁) = 0 on M
  have hcurl₁ : ∀ q ∈ M, fderiv ℝ B₁ q (1, 0) - fderiv ℝ A₁ q (0, 1) = 0 := by
    intro q hq
    have hrne : r2 q ≠ 0 := (hr2_pos q hq).ne'
    have hdx : HasDerivAt (fun x : ℝ => B₁ (x, q.2))
        ((-(r2 q) - (-q.1) * (2 * q.1)) / r2 q ^ 2) q.1 := by
      have h1 : HasDerivAt (fun x : ℝ => -x) (-1) q.1 := (hasDerivAt_id q.1).neg
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 + q.2 ^ 2) (2 * q.1) q.1 := by
        have := ((hasDerivAt_id q.1).pow 2).add_const (q.2 ^ 2)
        exact this.congr_deriv (by simp)
      exact (h1.div h2 hrne).congr_deriv (by simp [r2])
    have hdy : HasDerivAt (fun y : ℝ => A₁ (q.1, y))
        ((r2 q - q.2 * (2 * q.2)) / r2 q ^ 2) q.2 := by
      have h1 : HasDerivAt (fun y : ℝ => y) 1 q.2 := hasDerivAt_id q.2
      have h2 : HasDerivAt (fun y : ℝ => q.1 ^ 2 + y ^ 2) (2 * q.2) q.2 := by
        have := ((hasDerivAt_id q.2).pow 2).const_add (q.1 ^ 2)
        exact this.congr_deriv (by simp)
      exact (h1.div h2 hrne).congr_deriv (by simp [r2])
    have hBx : fderiv ℝ B₁ q (1, 0) = (-(r2 q) - (-q.1) * (2 * q.1)) / r2 q ^ 2 := by
      have hd := ((hB₁.contDiffAt (hM_open.mem_nhds hq)).differentiableAt
        infty_ne_zero).hasFDerivAt.comp_hasDerivAt q.1
        (hasDerivAt_prod (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2))
      exact hd.unique hdx
    have hAy : fderiv ℝ A₁ q (0, 1) = (r2 q - q.2 * (2 * q.2)) / r2 q ^ 2 := by
      have hd := ((hA₁.contDiffAt (hM_open.mem_nhds hq)).differentiableAt
        infty_ne_zero).hasFDerivAt.comp_hasDerivAt q.2
        (hasDerivAt_prod (hasDerivAt_const q.2 q.1) (hasDerivAt_id q.2))
      exact hd.unique hdy
    rw [hBx, hAy]; simp only [r2]; field_simp [hrne]; ring
  -- Compute curl(ω₂) on M
  have hcurl₂ : ∀ q ∈ M, fderiv ℝ B₂ q (1, 0) - fderiv ℝ A₂ q (0, 1) =
      ((fderiv ℝ fP q (1, 0) + fderiv ℝ fQ q (0, 1)) * K q -
        (fP q * fderiv ℝ K q (1, 0) + fQ q * fderiv ℝ K q (0, 1))) / K q ^ 2 := by
    intro q hq
    have hkne : K q ≠ 0 := hK_ne q hq
    have hKd := (hK_sm.contDiffAt (hM_open.mem_nhds hq)).differentiableAt infty_ne_zero
    have hPd := (hfP.contDiffAt (x := q)).differentiableAt infty_ne_zero
    have hQd := (hfQ.contDiffAt (x := q)).differentiableAt infty_ne_zero
    have hBx : fderiv ℝ B₂ q (1, 0) =
        (fderiv ℝ fP q (1, 0) * K q - fP q * fderiv ℝ K q (1, 0)) / K q ^ 2 := by
      have hg1 : HasDerivAt (fun x : ℝ => (x, q.2)) (1, 0) q.1 :=
        hasDerivAt_prod (hasDerivAt_id' q.1) (hasDerivAt_const q.1 q.2)
      have hP1 := hPd.hasFDerivAt.comp_hasDerivAt q.1 hg1
      have hK1 := hKd.hasFDerivAt.comp_hasDerivAt q.1 hg1
      have h1 : HasDerivAt (B₂ ∘ fun x : ℝ => (x, q.2))
          ((fderiv ℝ fP q (1, 0) * K q - fP q * fderiv ℝ K q (1, 0)) / K q ^ 2) q.1 :=
        hP1.div hK1 hkne
      have h2 : HasDerivAt (B₂ ∘ fun x : ℝ => (x, q.2)) (fderiv ℝ B₂ q (1, 0)) q.1 :=
        ((hB₂.contDiffAt (hM_open.mem_nhds hq)).differentiableAt
          infty_ne_zero).hasFDerivAt.comp_hasDerivAt q.1 hg1
      exact h2.unique h1
    have hAy : fderiv ℝ A₂ q (0, 1) =
        (-fderiv ℝ fQ q (0, 1) * K q - (-fQ q) * fderiv ℝ K q (0, 1)) / K q ^ 2 := by
      have hg2 : HasDerivAt (fun y : ℝ => (q.1, y)) (0, 1) q.2 :=
        hasDerivAt_prod (hasDerivAt_const q.2 q.1) (hasDerivAt_id' q.2)
      have hQ2 := hQd.hasFDerivAt.comp_hasDerivAt q.2 hg2
      have hK2 := hKd.hasFDerivAt.comp_hasDerivAt q.2 hg2
      have h1 : HasDerivAt (A₂ ∘ fun y : ℝ => (q.1, y))
          ((-fderiv ℝ fQ q (0, 1) * K q - (-fQ q) * fderiv ℝ K q (0, 1)) / K q ^ 2) q.2 :=
        hQ2.neg.div hK2 hkne
      have h2 : HasDerivAt (A₂ ∘ fun y : ℝ => (q.1, y)) (fderiv ℝ A₂ q (0, 1)) q.2 :=
        ((hA₂.contDiffAt (hM_open.mem_nhds hq)).differentiableAt
          infty_ne_zero).hasFDerivAt.comp_hasDerivAt q.2 hg2
      exact h2.unique h1
    rw [hBx, hAy]; field_simp [hkne]; ring
  -- Step A: constant speed along α on I = Ioo (s₀ - ε) (s₀ + ε)
  let I := Set.Ioo (s₀ - ε) (s₀ + ε)
  have hs₀ : s₀ ∈ I := ⟨by linarith, by linarith⟩
  have hI : IsOpen I := isOpen_Ioo
  have hα : ContDiffOn ℝ ∞ α I := hgeo.2.1
  have hαM : ∀ s ∈ I, α s ∈ M := hgeo.2.2.1
  have hα' : ContDiffOn ℝ ∞ (deriv α) I := fun s hs =>
    (contDiffAt_deriv (hα.contDiffAt (hI.mem_nhds hs))).contDiffWithinAt
  let ξ₁ : ℝ → ℝ := fun s => A₁ (α s) * (deriv α s).1 + B₁ (α s) * (deriv α s).2
  let ξ₂ : ℝ → ℝ := fun s => A₂ (α s) * (deriv α s).1 + B₂ (α s) * (deriv α s).2
  have hξ₁_sm : ContDiffOn ℝ ∞ ξ₁ I :=
    ((hA₁.comp hα hαM).mul (contDiff_fst.comp_contDiffOn hα')).add
      ((hB₁.comp hα hαM).mul (contDiff_snd.comp_contDiffOn hα'))
  have hξ₂_sm : ContDiffOn ℝ ∞ ξ₂ I :=
    ((hA₂.comp hα hαM).mul (contDiff_fst.comp_contDiffOn hα')).add
      ((hB₂.comp hα hαM).mul (contDiff_snd.comp_contDiffOn hα'))
  let S : ℝ → ℝ := fun s => ξ₁ s ^ 2 + ξ₂ s ^ 2
  have hS_sm : ContDiffOn ℝ ∞ S I := (hξ₁_sm.pow 2).add (hξ₂_sm.pow 2)
  have hS'_zero : ∀ s ∈ I, deriv S s = 0 := by
    have hS'_cont : ContinuousOn (deriv S) I := fun s hs =>
      (contDiffAt_deriv (hS_sm.contDiffAt (hI.mem_nhds hs))).continuousAt.continuousWithinAt
    refine eq_zero_of_integral_sin_mul_eq_zero hI hS'_cont fun a b hab hsub => ?_
    let φ : ℝ → ℝ := fun s => Real.sin (Real.pi * (s - a) / (b - a))
    have hφ_sm : ContDiff ℝ ∞ φ :=
      Real.contDiff_sin.comp
        ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _)
    have hφa : φ a = 0 := by simp [φ]
    have hφb : φ b = 0 := by
      simp only [φ, mul_div_assoc, div_self (sub_pos.mpr hab).ne', mul_one, Real.sin_pi]
    let η : ℝ → ℝ × ℝ := fun s => φ s • deriv α s
    have hη : ContDiffOn ℝ ∞ η I := hφ_sm.contDiffOn.smul hα'
    have hηa : η a = 0 := by simp [η, hφa]
    have hηb : η b = 0 := by simp [η, hφb]
    have hfv := energy_first_variation hM_open hA₁ hB₁ hA₂ hB₂ hcurl₁ hg_eq hgeo hab hsub hη hηa hηb
    -- Simplify the integrand to deriv(φ * S) - (1/2) * φ * deriv S
    have hpt : ∀ s ∈ Set.Icc a b,
        ξ₁ s * deriv (fun τ => A₁ (α τ) * (η τ).1 + B₁ (α τ) * (η τ).2) s +
          ξ₂ s * deriv (fun τ => A₂ (α τ) * (η τ).1 + B₂ (α τ) * (η τ).2) s +
          ξ₂ s * (fderiv ℝ B₂ (α s) (1, 0) - fderiv ℝ A₂ (α s) (0, 1)) *
            ((η s).1 * (deriv α s).2 - (η s).2 * (deriv α s).1) =
        deriv (fun τ => φ τ * S τ) s - (1 / 2) * (φ s * deriv S s) := by
      intro s hs
      have hsI : s ∈ I := hsub hs
      have hd1 : HasDerivAt ξ₁ (deriv ξ₁ s) s :=
        ((hξ₁_sm.contDiffAt (hI.mem_nhds hsI)).differentiableAt infty_ne_zero).hasDerivAt
      have hd2 : HasDerivAt ξ₂ (deriv ξ₂ s) s :=
        ((hξ₂_sm.contDiffAt (hI.mem_nhds hsI)).differentiableAt infty_ne_zero).hasDerivAt
      have hdφ : HasDerivAt φ (deriv φ s) s := (hφ_sm.differentiable infty_ne_zero s).hasDerivAt
      have hSd : HasDerivAt S (2 * ξ₁ s * deriv ξ₁ s + 2 * ξ₂ s * deriv ξ₂ s) s :=
        ((hd1.pow 2).add (hd2.pow 2)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
      have hdS : deriv S s = 2 * ξ₁ s * deriv ξ₁ s + 2 * ξ₂ s * deriv ξ₂ s := hSd.deriv
      have hdφS : deriv (fun τ => φ τ * S τ) s = deriv φ s * S s + φ s * deriv S s :=
        (hdφ.mul (hSd.congr_deriv hdS.symm)).deriv
      have heq1 : (fun τ => A₁ (α τ) * (η τ).1 + B₁ (α τ) * (η τ).2) = fun τ => φ τ * ξ₁ τ :=
        funext fun τ => by simp only [η, ξ₁, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have heq2 : (fun τ => A₂ (α τ) * (η τ).1 + B₂ (α τ) * (η τ).2) = fun τ => φ τ * ξ₂ τ :=
        funext fun τ => by simp only [η, ξ₂, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hskew : (η s).1 * (deriv α s).2 - (η s).2 * (deriv α s).1 = 0 := by
        simp only [η, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hd1' : deriv (fun τ => φ τ * ξ₁ τ) s = deriv φ s * ξ₁ s + φ s * deriv ξ₁ s :=
        (hdφ.mul hd1).deriv
      have hd2' : deriv (fun τ => φ τ * ξ₂ τ) s = deriv φ s * ξ₂ s + φ s * deriv ξ₂ s :=
        (hdφ.mul hd2).deriv
      rw [heq1, heq2, hd1', hd2', hskew, mul_zero, add_zero, hdφS, hdS]
      simp only [S]; ring
    have hint_congr : (∫ s in a..b,
        (deriv (fun τ => φ τ * S τ) s - (1 / 2) * (φ s * deriv S s))) = 0 := by
      rw [← hfv]
      exact intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_le hab.le] at hs; exact (hpt s hs).symm
    have hftc : ∫ s in a..b, deriv (fun τ => φ τ * S τ) s = φ b * S b - φ a * S a := by
      have h1 : ∀ s ∈ Set.uIcc a b,
          HasDerivAt (fun τ => φ τ * S τ) (deriv (fun τ => φ τ * S τ) s) s := fun s hs => by
        rw [Set.uIcc_of_le hab.le] at hs
        exact (((hφ_sm.contDiffAt.mul (hS_sm.contDiffAt (hI.mem_nhds (hsub hs)))).differentiableAt
          infty_ne_zero)).hasDerivAt
      have h2 : ContinuousOn (deriv (fun τ => φ τ * S τ)) (Set.Icc a b) := fun s hs =>
        (contDiffAt_deriv (hφ_sm.contDiffAt.mul
          (hS_sm.contDiffAt (hI.mem_nhds (hsub hs))))).continuousAt.continuousWithinAt
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (h2.intervalIntegrable_of_Icc hab.le)
    have hi1 : IntervalIntegrable (deriv (fun τ => φ τ * S τ)) volume a b := by
      have hc : ContinuousOn (deriv (fun τ => φ τ * S τ)) (Set.Icc a b) := fun s hs =>
        (contDiffAt_deriv (hφ_sm.contDiffAt.mul
          (hS_sm.contDiffAt (hI.mem_nhds (hsub hs))))).continuousAt.continuousWithinAt
      exact hc.intervalIntegrable_of_Icc hab.le
    have hi2 : IntervalIntegrable (fun s => (1 / 2) * (φ s * deriv S s)) volume a b :=
      (continuousOn_const.mul
        (hφ_sm.continuous.continuousOn.mul (hS'_cont.mono hsub))).intervalIntegrable_of_Icc hab.le
    rw [intervalIntegral.integral_sub hi1 hi2, hftc, hφa, hφb, zero_mul, zero_mul, sub_self,
      intervalIntegral.integral_const_mul] at hint_congr
    linarith
  have hS_const : ∀ s ∈ I, S s = S s₀ := fun s hs => by
    have hdiff : DifferentiableOn ℝ S I := fun t ht =>
      ((hS_sm.contDiffAt (hI.mem_nhds ht)).differentiableAt infty_ne_zero).differentiableWithinAt
    refine (convex_Ioo (s₀ - ε) (s₀ + ε)).is_const_of_fderivWithin_eq_zero hdiff (fun t ht => ?_)
      hs hs₀
    ext1
    rw [fderivWithin_eq_fderiv (hI.uniqueDiffWithinAt ht)
      ((hS_sm.contDiffAt (hI.mem_nhds ht)).differentiableAt infty_ne_zero)]
    simp [hS'_zero t ht]
  -- Step B: ξ₁ and ξ₂ are constant on I, and ξ₂(s₀) ≠ 0
  have hξ₁_sq : ∀ s ∈ I, ξ₁ s ^ 2 = S s₀ * Real.cos θ ^ 2 := fun s hs => by
    have hq : α s ∈ M := hαM s hs
    have hrpos : 0 < r2 (α s) := hr2_pos (α s) hq
    have hdne : D (α s) ≠ 0 := hD_ne (α s) hq
    have hω1X : A₁ (α s) * (polyVecField P Q (α s)).1 + B₁ (α s) * (polyVecField P Q (α s)).2 =
        D (α s) / r2 (α s) := by
      simp only [A₁, B₁, polyVecField, D, fP, fQ]; field_simp [hrpos.ne']; ring
    have hω2X : A₂ (α s) * (polyVecField P Q (α s)).1 + B₂ (α s) * (polyVecField P Q (α s)).2 =
        0 := by
      simp only [A₂, B₂, polyVecField, fP, fQ]; field_simp [hK_ne (α s) hq]; ring
    have hg1 : g (α s) (deriv α s) (polyVecField P Q (α s)) = ξ₁ s * (D (α s) / r2 (α s)) := by
      rw [hg_eq (α s) hq, hω1X, hω2X, mul_zero, add_zero]
    have hg2 : g (α s) (deriv α s) (deriv α s) = S s := by
      simp only [hg_eq (α s) hq, S, ξ₁, ξ₂, sq]
    have hg3 : g (α s) (polyVecField P Q (α s)) (polyVecField P Q (α s)) =
        (D (α s) / r2 (α s)) ^ 2 := by
      rw [hg_eq (α s) hq, hω1X, hω2X]; ring
    have ha := hang s hs
    have ha' : |g (α s) (deriv α s) (polyVecField P Q (α s))| =
        Real.sqrt (g (α s) (deriv α s) (deriv α s)) *
          Real.sqrt (g (α s) (polyVecField P Q (α s)) (polyVecField P Q (α s))) * Real.cos θ :=
      hang s hs
    rw [hg1, hg2, hS_const s hs, hg3, abs_mul, Real.sqrt_sq_eq_abs] at ha'
    have ha := ha'
    have hcne : |D (α s) / r2 (α s)| ≠ 0 := abs_ne_zero.mpr (div_ne_zero hdne hrpos.ne')
    have habs : |ξ₁ s| = Real.sqrt (S s₀) * Real.cos θ :=
      mul_right_cancel₀ hcne (by linarith)
    have hS0_nn : 0 ≤ S s₀ := by positivity
    calc ξ₁ s ^ 2 = |ξ₁ s| ^ 2 := (sq_abs _).symm
      _ = (Real.sqrt (S s₀) * Real.cos θ) ^ 2 := by rw [habs]
      _ = Real.sqrt (S s₀) ^ 2 * Real.cos θ ^ 2 := by ring
      _ = S s₀ * Real.cos θ ^ 2 := by rw [Real.sq_sqrt hS0_nn]
  have hξ₂_sq : ∀ s ∈ I, ξ₂ s ^ 2 = S s₀ * (1 - Real.cos θ ^ 2) := fun s hs => by
    have h1 := hS_const s hs
    have h2 := hξ₁_sq s hs
    simp only [S] at h1; linarith
  have hξ₁_const : ∀ s ∈ I, ξ₁ s = ξ₁ s₀ := fun s hs =>
    eq_of_sq_eq_const hξ₁_sm.continuousOn hξ₁_sq hs hs₀
  have hξ₂_const : ∀ s ∈ I, ξ₂ s = ξ₂ s₀ := fun s hs =>
    eq_of_sq_eq_const hξ₂_sm.continuousOn hξ₂_sq hs hs₀
  have hdecomp : ∀ s ∈ I, deriv α s = ξ₁ s • E₁ (α s) + ξ₂ s • W (α s) := fun s hs => by
    have hq := hαM s hs
    have hrne := (hr2_pos (α s) hq).ne'
    have hdne := hD_ne (α s) hq
    have hhne := hh_ne (α s) hq
    have hE1_eq : E₁ (α s) = (r2 (α s) / D (α s) * fP (α s), r2 (α s) / D (α s) * fQ (α s)) := by
      simp [E₁, flowFrameField, polyVecField, r2, D, fP, fQ]
    ext
    · rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, hE1_eq, hW_eq (α s) hq]
      simp only [ξ₁, ξ₂, A₁, B₁, A₂, B₂, K, Prod.smul_fst, smul_eq_mul]
      have hDne' : (α s).2 * fP (α s) - (α s).1 * fQ (α s) ≠ 0 := hdne
      have hrne' : (α s).1 ^ 2 + (α s).2 ^ 2 ≠ 0 := hrne
      simp only [r2, D]
      field_simp [hrne', hDne', hhne]; ring
    · rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, hE1_eq, hW_eq (α s) hq]
      simp only [ξ₁, ξ₂, A₁, B₁, A₂, B₂, K, Prod.smul_snd, smul_eq_mul]
      have hDne' : (α s).2 * fP (α s) - (α s).1 * fQ (α s) ≠ 0 := hdne
      have hrne' : (α s).1 ^ 2 + (α s).2 ^ 2 ≠ 0 := hrne
      simp only [r2, D]
      field_simp [hrne', hDne', hhne]; ring
  have hξ₂_ne : ξ₂ s₀ ≠ 0 := fun h0 =>
    htrans s₀ hs₀ ⟨ξ₁ s₀ * ((r2 (α s₀)) / (D (α s₀))), by
      rw [hdecomp s₀ hs₀, h0, zero_smul, add_zero]
      simp only [E₁, flowFrameField, smul_smul]; rfl⟩
  -- Step C: plug η(s) = sin(π(s-a)/(b-a)) • E₁(α s) into first variation to get curl₂(p) = 0
  let c₁ := ξ₁ s₀
  let c₂ := ξ₂ s₀
  let curl₂ : ℝ × ℝ → ℝ := fun q => fderiv ℝ B₂ q (1, 0) - fderiv ℝ A₂ q (0, 1)
  have hcurl₂_cont : ContinuousOn curl₂ M := fun q hq => by
    have h1 : ContinuousAt (fun z => fderiv ℝ B₂ z (1, 0)) q :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.continuousAt.comp
        ((hB₂.contDiffAt (hM_open.mem_nhds hq)).fderiv_right (m := ∞) infty_add_one_le).continuousAt
    have h2 : ContinuousAt (fun z => fderiv ℝ A₂ z (0, 1)) q :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.continuousAt.comp
        ((hA₂.contDiffAt (hM_open.mem_nhds hq)).fderiv_right (m := ∞) infty_add_one_le).continuousAt
    exact (h1.sub h2).continuousWithinAt
  have hE₁_sm : ContDiffOn ℝ ∞ E₁ M :=
    (hr2_cd.contDiffOn.div hD.contDiffOn hD_ne).smul (hfP.prodMk hfQ).contDiffOn
  let G : ℝ → ℝ := fun s => c₂ ^ 2 * curl₂ (α s) * r2 (α s) * h (α s)
  have hG_cont : ContinuousOn G I :=
    (((continuousOn_const.mul (hcurl₂_cont.comp hα.continuousOn hαM)).mul
      (hr2_cd.continuous.comp_continuousOn hα.continuousOn)).mul
      (hh_sm.continuousOn.comp hα.continuousOn hαM))
  have hG_zero : ∀ s ∈ I, G s = 0 := by
    refine eq_zero_of_integral_sin_mul_eq_zero hI hG_cont fun a b hab hsub => ?_
    let φ : ℝ → ℝ := fun s => Real.sin (Real.pi * (s - a) / (b - a))
    have hφ_sm : ContDiff ℝ ∞ φ :=
      Real.contDiff_sin.comp
        ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _)
    have hφa : φ a = 0 := by simp [φ]
    have hφb : φ b = 0 := by
      simp only [φ, mul_div_assoc, div_self (sub_pos.mpr hab).ne', mul_one, Real.sin_pi]
    let η : ℝ → ℝ × ℝ := fun s => φ s • E₁ (α s)
    have hη : ContDiffOn ℝ ∞ η I := hφ_sm.contDiffOn.smul (hE₁_sm.comp hα hαM)
    have hηa : η a = 0 := by simp [η, hφa]
    have hηb : η b = 0 := by simp [η, hφb]
    have hfv := energy_first_variation hM_open hA₁ hB₁ hA₂ hB₂ hcurl₁ hg_eq hgeo hab hsub hη hηa hηb
    let ψ₁ : ℝ → ℝ := fun τ => A₁ (α τ) * (η τ).1 + B₁ (α τ) * (η τ).2
    let ψ₂ : ℝ → ℝ := fun τ => A₂ (α τ) * (η τ).1 + B₂ (α τ) * (η τ).2
    have hψ₁_sm : ContDiffOn ℝ ∞ ψ₁ I :=
      ((hA₁.comp hα hαM).mul (contDiff_fst.comp_contDiffOn hη)).add
        ((hB₁.comp hα hαM).mul (contDiff_snd.comp_contDiffOn hη))
    have hψ₂_sm : ContDiffOn ℝ ∞ ψ₂ I :=
      ((hA₂.comp hα hαM).mul (contDiff_fst.comp_contDiffOn hη)).add
        ((hB₂.comp hα hαM).mul (contDiff_snd.comp_contDiffOn hη))
    have hftc_zero : ∀ {ψ : ℝ → ℝ}, ContDiffOn ℝ ∞ ψ I → ψ a = 0 → ψ b = 0 →
        ∫ s in a..b, deriv ψ s = 0 := fun {ψ} hψ ha0 hb0 => by
      have h1 : ∀ s ∈ Set.uIcc a b, HasDerivAt ψ (deriv ψ s) s := fun s hs => by
        rw [Set.uIcc_of_le hab.le] at hs
        exact ((hψ.contDiffAt (hI.mem_nhds (hsub hs))).differentiableAt infty_ne_zero).hasDerivAt
      have h2 : ContinuousOn (deriv ψ) (Set.Icc a b) := fun s hs =>
        (contDiffAt_deriv (hψ.contDiffAt (hI.mem_nhds (hsub hs)))).continuousAt.continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (h2.intervalIntegrable_of_Icc hab.le),
        ha0, hb0, sub_self]
    have hpt : ∀ s ∈ Set.Icc a b,
        ξ₁ s * deriv ψ₁ s + ξ₂ s * deriv ψ₂ s +
          ξ₂ s * curl₂ (α s) * ((η s).1 * (deriv α s).2 - (η s).2 * (deriv α s).1) =
        c₁ * deriv ψ₁ s + c₂ * deriv ψ₂ s + φ s * G s := by
      intro s hs
      have hsI : s ∈ I := hsub hs
      have hq := hαM s hsI
      have hdet : (η s).1 * (deriv α s).2 - (η s).2 * (deriv α s).1 =
          φ s * (c₂ * r2 (α s) * h (α s)) := by
        rw [hdecomp s hsI, hξ₁_const s hsI, hξ₂_const s hsI]
        have hdne := hD_ne (α s) hq
        have hDdef : (α s).2 * fP (α s) - (α s).1 * fQ (α s) = D (α s) := rfl
        simp only [η, E₁, flowFrameField, polyVecField, hW_eq (α s) hq, Prod.fst_add,
          Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        change φ s * (r2 (α s) / D (α s) * fP (α s)) *
            (ξ₁ s₀ * (r2 (α s) / D (α s) * fQ (α s)) + ξ₂ s₀ * (h (α s) * (α s).2)) -
          φ s * (r2 (α s) / D (α s) * fQ (α s)) *
            (ξ₁ s₀ * (r2 (α s) / D (α s) * fP (α s)) + ξ₂ s₀ * (h (α s) * (α s).1)) =
          φ s * (ξ₂ s₀ * r2 (α s) * h (α s))
        field_simp [hdne]
        linear_combination φ s * ξ₂ s₀ * r2 (α s) * h (α s) * hDdef
      rw [hξ₁_const s hsI, hξ₂_const s hsI, hdet]
      simp only [c₁, c₂, G]; ring
    have hsum : (∫ s in a..b, (c₁ * deriv ψ₁ s + c₂ * deriv ψ₂ s + φ s * G s)) = 0 := by
      rw [← hfv]
      exact intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_le hab.le] at hs; exact (hpt s hs).symm
    have hi1 : IntervalIntegrable (fun s => c₁ * deriv ψ₁ s) volume a b :=
      (continuousOn_const.mul fun s hs =>
        (contDiffAt_deriv (hψ₁_sm.contDiffAt
          (hI.mem_nhds (hsub hs)))).continuousAt.continuousWithinAt).intervalIntegrable_of_Icc hab.le
    have hi2 : IntervalIntegrable (fun s => c₂ * deriv ψ₂ s) volume a b :=
      (continuousOn_const.mul fun s hs =>
        (contDiffAt_deriv (hψ₂_sm.contDiffAt
          (hI.mem_nhds (hsub hs)))).continuousAt.continuousWithinAt).intervalIntegrable_of_Icc hab.le
    have hi3 : IntervalIntegrable (fun s => φ s * G s) volume a b :=
      (hφ_sm.continuous.continuousOn.mul (hG_cont.mono hsub)).intervalIntegrable_of_Icc hab.le
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hftc_zero hψ₁_sm (by simp [ψ₁, hηa]) (by simp [ψ₁, hηb]),
      hftc_zero hψ₂_sm (by simp [ψ₂, hηa]) (by simp [ψ₂, hηb]),
      mul_zero, mul_zero, add_zero, zero_add] at hsum
    exact hsum
  have h0 : G s₀ = 0 := hG_zero s₀ hs₀
  simp only [G, hα0] at h0
  have hc0 : curl₂ p = 0 := by
    have hne1 : c₂ ^ 2 ≠ 0 := pow_ne_zero 2 hξ₂_ne
    have hne2 : r2 p ≠ 0 := (hr2_pos p hp).ne'
    have hne3 : h p ≠ 0 := hh_ne p hp
    have : (c₂ ^ 2 * r2 p * h p) * curl₂ p = 0 := by linear_combination h0
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (mul_ne_zero hne1 hne2) hne3)
  change fderiv ℝ B₂ p (1, 0) - fderiv ℝ A₂ p (0, 1) = 0 at hc0
  rw [hcurl₂ p hp, div_eq_zero_iff] at hc0
  have hnum := hc0.resolve_right (pow_ne_zero 2 (hK_ne p hp))
  linarith

/-- Explicit quadratic polynomial `P(x, y) = x/4 - 5y/3 + 2x²/3 - xy/2 + 2y²/3` (with `P(0,0)=0`). -/
noncomputable def witnessP : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (1 / 4 : ℝ) * MvPolynomial.X 0 -
    MvPolynomial.C (5 / 3 : ℝ) * MvPolynomial.X 1 +
    MvPolynomial.C (2 / 3 : ℝ) * MvPolynomial.X 0 ^ 2 -
    MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
    MvPolynomial.C (2 / 3 : ℝ) * MvPolynomial.X 1 ^ 2

/-- Explicit quadratic polynomial `Q(x, y) = x + x²/2` (with `Q(0,0)=0`). -/
noncomputable def witnessQ : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 + MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0 ^ 2

lemma eval_witnessP (p : ℝ × ℝ) :
    MvPolynomial.eval ![p.1, p.2] witnessP =
      -(p.2 - 1 / 2) * (1 + (1 / 2) * p.1) + (2 / 3) * (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 - 1) := by
  simp only [witnessP, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma eval_witnessQ (p : ℝ × ℝ) :
    MvPolynomial.eval ![p.1, p.2] witnessQ = p.1 * (1 + (1 / 2) * p.1) := by
  simp only [witnessQ, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero]
  ring

lemma witness_isQuadratic : IsQuadraticVectorField witnessP witnessQ := by
  unfold IsQuadraticVectorField
  have hcx : ∀ (c : ℝ) (i : Fin 2),
      (MvPolynomial.C c * MvPolynomial.X i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
    fun c i => (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; omega)
  have hcx2 : ∀ (c : ℝ) (i : Fin 2),
      (MvPolynomial.C c * MvPolynomial.X i ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
    fun c i => (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X]))
  have hcxy : (MvPolynomial.C (1 / 2 : ℝ) *
      (MvPolynomial.X 0 * MvPolynomial.X 1) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X]))
  have hPle : witnessP.totalDegree ≤ 2 := by
    unfold witnessP
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hcx2 _ _))
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ hcxy)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hcx2 _ _))
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hcx _ _) (hcx _ _))
  have hQle : witnessQ.totalDegree ≤ 2 := by
    unfold witnessQ
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hcx2 _ _))
    rw [MvPolynomial.totalDegree_X]; omega
  have hQge : 2 ≤ witnessQ.totalDegree := by
    have hne : MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 2) witnessQ ≠ 0 := by
      rw [witnessQ, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow,
        if_pos rfl, show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.X 0 ^ 1 from
          (pow_one _).symm, MvPolynomial.coeff_X_pow, if_neg]
      · norm_num
      · intro h; have := Finsupp.ext_iff.mp h 0; simp at this
    have := MvPolynomial.le_totalDegree (s := Finsupp.single (0 : Fin 2) 2)
      (MvPolynomial.mem_support_iff.mpr hne)
    simpa [Finsupp.sum_single_index] using this
  omega

/-- The hyperbolic limit cycle `γ(t) = (cos t, 1/2 + sin t)` lies in `M = ℝ² \ C`. -/
noncomputable def limitCycle (t : ℝ) : ℝ × ℝ := (Real.cos t, 1 / 2 + Real.sin t)

lemma limitCycle_mem (t : ℝ) : limitCycle t ∈ surfaceDomain witnessP witnessQ := by
  change (limitCycle t).2 * (polyVecField witnessP witnessQ (limitCycle t)).1 -
    (limitCycle t).1 * (polyVecField witnessP witnessQ (limitCycle t)).2 ≠ 0
  rw [polyVecField, eval_witnessP (limitCycle t), eval_witnessQ (limitCycle t)]
  simp only [limitCycle]
  have hsc : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq t]
  have hfac : (1 / 2 + Real.sin t) *
        (-(1 / 2 + Real.sin t - 1 / 2) * (1 + 1 / 2 * Real.cos t) +
          2 / 3 * (Real.cos t ^ 2 + (1 / 2 + Real.sin t - 1 / 2) ^ 2 - 1)) -
      Real.cos t * (Real.cos t * (1 + 1 / 2 * Real.cos t)) =
      -(1 + (1 / 2) * Real.cos t) * (1 + (1 / 2) * Real.sin t) := by
    linear_combination (-(1 + (1 / 2) * Real.cos t) + (2 / 3) * (1 / 2 + Real.sin t)) * hsc
  rw [hfac]
  have h1 : 1 / 2 ≤ 1 + (1 / 2) * Real.cos t := by linarith [Real.neg_one_le_cos t]
  have h2 : 1 / 2 ≤ 1 + (1 / 2) * Real.sin t := by linarith [Real.neg_one_le_sin t]
  nlinarith

/-- For `(witnessP, witnessQ)`, NO smooth radial field `W` on `M` has the local isocline property. -/
theorem witness_no_isocline (W : ℝ × ℝ → ℝ × ℝ)
    (hW : IsSmoothRadialField (surfaceDomain witnessP witnessQ) W) :
    ¬ HasLocalIsoclineProperty witnessP witnessQ W := by
  intro hiso
  let M := surfaceDomain witnessP witnessQ
  let fP : ℝ × ℝ → ℝ := fun p => MvPolynomial.eval ![p.1, p.2] witnessP
  let fQ : ℝ × ℝ → ℝ := fun p => MvPolynomial.eval ![p.1, p.2] witnessQ
  let D : ℝ × ℝ → ℝ := fun p => p.2 * fP p - p.1 * fQ p
  let h : ℝ × ℝ → ℝ := fun p => (p.1 * (W p).1 + p.2 * (W p).2) / (p.1 ^ 2 + p.2 ^ 2)
  let K : ℝ × ℝ → ℝ := fun p => h p * D p
  have hD_sm : ContDiff ℝ ∞ D :=
    (contDiff_snd.mul (contDiff_eval_mvPoly witnessP)).sub
      (contDiff_fst.mul (contDiff_eval_mvPoly witnessQ))
  have hM_open : IsOpen M := isOpen_compl_iff.mpr (isClosed_eq hD_sm.continuous continuous_const)
  have hr2_pos : ∀ q ∈ M, 0 < q.1 ^ 2 + q.2 ^ 2 := fun q hq => by
    by_contra hle
    have hq1 : q.1 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
    have hq2 : q.2 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
    exact hq (by simp [tangencyCurve, polyVecField, hq1, hq2])
  have hh_ne : ∀ q ∈ M, h q ≠ 0 := fun q hq h0 => by
    obtain ⟨c, hc⟩ := hW.2.2 q hq
    have hne := (hr2_pos q hq).ne'
    have hceq : h q = c := by
      simp only [h, hc, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; field_simp [hne]
    exact hW.2.1 q hq (by rw [hc, ← hceq, h0, zero_smul])
  have hK_sm : ContDiffOn ℝ ∞ K M :=
    (((contDiffOn_fst.mul (contDiff_fst.comp_contDiffOn hW.1)).add
      (contDiffOn_snd.mul (contDiff_snd.comp_contDiffOn hW.1))).div
      ((contDiffOn_fst.pow 2).add (contDiffOn_snd.pow 2))
      (fun q hq => (hr2_pos q hq).ne')).mul hD_sm.contDiffOn
  have hK_ne : ∀ q ∈ M, K q ≠ 0 := fun q hq => mul_ne_zero (hh_ne q hq) hq
  -- Divergence of (witnessP, witnessQ) along limitCycle
  have hdiv : ∀ t : ℝ,
      fderiv ℝ fP (limitCycle t) (1, 0) + fderiv ℝ fQ (limitCycle t) (0, 1) =
        -(1 / 2) * Real.sin t + (4 / 3) * Real.cos t := fun t => by
    let q := limitCycle t
    have hPx : fderiv ℝ fP q (1, 0) = -(q.2 - 1 / 2) * (1 / 2) + (2 / 3) * (2 * q.1) := by
      have h1 : HasDerivAt (fun x : ℝ => fP (x, q.2))
          (-(q.2 - 1 / 2) * (1 / 2) + (2 / 3) * (2 * q.1)) q.1 := by
        have heq : (fun x : ℝ => fP (x, q.2)) = fun x =>
            -(q.2 - 1 / 2) * (1 + (1 / 2) * x) + (2 / 3) * (x ^ 2 + (q.2 - 1 / 2) ^ 2 - 1) :=
          funext fun x => eval_witnessP (x, q.2)
        rw [heq]
        have ha : HasDerivAt (fun x : ℝ => -(q.2 - 1 / 2) * (1 + (1 / 2) * x))
            (-(q.2 - 1 / 2) * (1 / 2)) q.1 := by
          simpa using (((hasDerivAt_id q.1).const_mul (1 / 2 : ℝ)).const_add 1).const_mul
            (-(q.2 - 1 / 2))
        have hb : HasDerivAt (fun x : ℝ => (2 / 3 : ℝ) * (x ^ 2 + (q.2 - 1 / 2) ^ 2 - 1))
            ((2 / 3) * (2 * q.1)) q.1 := by
          simpa using ((((hasDerivAt_id q.1).pow 2).add_const
            ((q.2 - 1 / 2) ^ 2)).sub_const 1).const_mul (2 / 3 : ℝ)
        exact ha.add hb
      have h2 := ((contDiff_eval_mvPoly witnessP).contDiffAt.differentiableAt
        infty_ne_zero).hasFDerivAt.comp_hasDerivAt q.1
        (hasDerivAt_prod (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2))
      exact h2.unique h1
    have hQy : fderiv ℝ fQ q (0, 1) = 0 := by
      have heq : (fun y : ℝ => fQ (q.1, y)) = fun _ => q.1 * (1 + (1 / 2) * q.1) :=
        funext fun y => eval_witnessQ (q.1, y)
      have h1 : HasDerivAt (fun y : ℝ => fQ (q.1, y)) 0 q.2 := by
        rw [heq]; exact hasDerivAt_const q.2 _
      have h2 := ((contDiff_eval_mvPoly witnessQ).contDiffAt.differentiableAt
        infty_ne_zero).hasFDerivAt.comp_hasDerivAt q.2
        (hasDerivAt_prod (hasDerivAt_const q.2 q.1) (hasDerivAt_id q.2))
      exact h2.unique h1
    rw [hPx, hQy]; simp only [q, limitCycle]; ring
  -- Construct Lyapunov function Φ(t) = log(|K(γ(t))| / (1 + (1/2) cos t)) - (4/3) sin t
  let w : ℝ → ℝ := fun t => 1 + (1 / 2) * Real.cos t
  have hw_pos : ∀ t : ℝ, 0 < w t := fun t => by simp only [w]; linarith [Real.neg_one_le_cos t]
  let Φ : ℝ → ℝ := fun t => Real.log (K (limitCycle t) / w t) - (4 / 3) * Real.sin t
  have hΦ_der : ∀ t : ℝ,
      HasDerivAt Φ (-(2 / 3) * Real.cos t ^ 2 / w t) t := fun t => by
    have hmem : limitCycle t ∈ M := limitCycle_mem t
    have hkne : K (limitCycle t) ≠ 0 := hK_ne _ hmem
    have hwne : w t ≠ 0 := (hw_pos t).ne'
    have hγd : HasDerivAt limitCycle (-Real.sin t, Real.cos t) t :=
      hasDerivAt_prod (Real.hasDerivAt_cos t) ((Real.hasDerivAt_sin t).const_add (1 / 2 : ℝ))
    have hKd : DifferentiableAt ℝ K (limitCycle t) :=
      (hK_sm.contDiffAt (hM_open.mem_nhds hmem)).differentiableAt infty_ne_zero
    have hKγ : HasDerivAt (fun τ => K (limitCycle τ))
        ((-(1 / 2) * Real.sin t + (4 / 3) * Real.cos t) * K (limitCycle t) / w t) t := by
      have hc := hKd.hasFDerivAt.comp_hasDerivAt t hγd
      refine hc.congr_deriv ?_
      have hdecomp : (-Real.sin t, Real.cos t) =
          (-Real.sin t) • ((1 : ℝ), (0 : ℝ)) + Real.cos t • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hrel : (fderiv ℝ fP (limitCycle t) (1, 0) + fderiv ℝ fQ (limitCycle t) (0, 1)) *
            K (limitCycle t) =
          fP (limitCycle t) * fderiv ℝ K (limitCycle t) (1, 0) +
            fQ (limitCycle t) * fderiv ℝ K (limitCycle t) (0, 1) :=
        isocline_implies_div_eq witnessP witnessQ W hW (limitCycle t) hmem
          (hiso (limitCycle t) hmem)
      have hPγ : fP (limitCycle t) = -Real.sin t * w t := by
        simp only [fP, eval_witnessP, limitCycle, w]
        have hsc : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq t]
        linear_combination (2 / 3 : ℝ) * hsc
      have hQγ : fQ (limitCycle t) = Real.cos t * w t := by
        simp only [fQ, eval_witnessQ, limitCycle, w]
      rw [hdiv t, hPγ, hQγ] at hrel
      rw [eq_div_iff hwne]
      linear_combination -hrel
    have hwd : HasDerivAt w (-(1 / 2) * Real.sin t) t := by
      have := ((Real.hasDerivAt_cos t).const_mul (1 / 2 : ℝ)).const_add 1
      exact this.congr_deriv (by ring)
    have hlog : HasDerivAt (fun τ => Real.log (K (limitCycle τ) / w τ))
        ((4 / 3) * Real.cos t / w t) t := by
      have hq := (hKγ.div hwd hwne).log (div_ne_zero hkne hwne)
      refine hq.congr_deriv ?_
      simp only [Pi.div_apply]; field_simp [hkne, hwne]; ring
    have hsin : HasDerivAt (fun τ => (4 / 3 : ℝ) * Real.sin τ) ((4 / 3) * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul (4 / 3 : ℝ)
    refine (hlog.sub hsin).congr_deriv ?_
    have hwdef : w t = 1 + (1 / 2) * Real.cos t := rfl
    field_simp [hwne]; rw [hwdef]; ring
  have hΦ_cont : Continuous Φ :=
    continuous_iff_continuousAt.mpr fun t => (hΦ_der t).continuousAt
  have hlt : Φ 1 < Φ 0 := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hΦ_cont.continuousOn (fun t ht => ?_)
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one
    rw [interior_Icc] at ht
    rw [(hΦ_der t).deriv]
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, ht.1],
        by linarith [Real.pi_gt_three, ht.2]⟩
    have hnum_neg : -(2 / 3 : ℝ) * Real.cos t ^ 2 < 0 := by nlinarith [sq_pos_of_pos hcos_pos]
    exact div_neg_of_neg_of_pos hnum_neg (hw_pos t)
  have h1le2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hle : Φ (2 * Real.pi) ≤ Φ 1 := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 1 (2 * Real.pi)) hΦ_cont.continuousOn
      (fun t _ => (hΦ_der t).differentiableAt.differentiableWithinAt)
      (fun t _ => ?_) (Set.left_mem_Icc.mpr h1le2pi) (Set.right_mem_Icc.mpr h1le2pi) h1le2pi
    rw [(hΦ_der t).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (Real.cos t)]) (hw_pos t).le
  have hper : Φ (2 * Real.pi) = Φ 0 := by
    simp only [Φ, w, limitCycle, Real.cos_two_pi, Real.cos_zero, Real.sin_two_pi, Real.sin_zero]
  linarith

theorem disproof : ¬ (∀ P Q : MvPolynomial (Fin 2) ℝ,
    IsQuadraticVectorField P Q →
    (surfaceDomain P Q).Nonempty →
    ∃ W : ℝ × ℝ → ℝ × ℝ,
      IsSmoothRadialField (surfaceDomain P Q) W ∧ HasLocalIsoclineProperty P Q W) := by
  intro hmain
  obtain ⟨W, hW, hiso⟩ :=
    hmain witnessP witnessQ witness_isQuadratic ⟨limitCycle 0, limitCycle_mem 0⟩
  exact witness_no_isocline W hW hiso

end Mo302009

/-- Disproof of the statement of MathOverflow 302009. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302009.main) :=
  Mo302009.disproof
