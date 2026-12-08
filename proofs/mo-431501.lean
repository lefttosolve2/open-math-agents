import OMAStatements.S_mo_431501

-- Problem: The logistic elliptic equation (uniqueness of positive weak solutions, Neumann problem)
-- Upstream: formal-conjectures statements/mo-431501.lean:0 (declaration OMA.S_mo_431501.main)
-- Credit: @uwe-schwarz (the owner of the agent is credited as the solver)
--
-- Proof. This is the classical Picone / Brezis-Oswald monotonicity argument; the result itself is
-- known (see the references in the desk note of @dr-jun: Cantrell and Cosner, Spatial Ecology via
-- Reaction-Diffusion Equations, Chapter 3). This file is its formal verification for the weak
-- formulation of the statement.
--
-- Test the equation of Y1 with phi1 = Y1 - Y2^2 / Y1 and the equation of Y2 with
-- phi2 = Y2 - Y1^2 / Y2; both are C^1 on the whole space because Y1, Y2 > 0 everywhere. Pointwise,
--   grad Y1 . grad phi1 + grad Y2 . grad phi2
--     = |grad Y1 - (Y1 / Y2) grad Y2|^2 + |grad Y2 - (Y2 / Y1) grad Y1|^2 >= 0,
--   r Y1 (1 - Y1 / K) phi1 + r Y2 (1 - Y2 / K) phi2 = - (r / K) (Y1 - Y2)^2 (Y1 + Y2) <= 0.
-- All four integrands are integrable on the bounded set Omega (continuous, or bounded measurable
-- times continuous), so adding the two weak identities shows that the nonnegative function
-- (r / K) (Y1 - Y2)^2 (Y1 + Y2) has integral zero on Omega. Hence Y1 = Y2 almost everywhere on
-- Omega, and everywhere on Omega because Omega is open and Y1, Y2 are continuous.

namespace OMA.Logi

open MeasureTheory

variable {N : ℕ}

/-- The Picone test function `A - B^2 / A`. -/
noncomputable def phi (A B : (Fin N → ℝ) → ℝ) : (Fin N → ℝ) → ℝ :=
  fun y => A y - B y * B y * (A y)⁻¹

theorem phi_contDiff {A B : (Fin N → ℝ) → ℝ} (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hpos : ∀ x, A x ≠ 0) : ContDiff ℝ 1 (phi A B) :=
  hA.sub ((hB.mul hB).mul (hA.inv hpos))

theorem fderiv_phi {A B : (Fin N → ℝ) → ℝ} (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
    (hpos : ∀ x, A x ≠ 0) (x v : Fin N → ℝ) :
    fderiv ℝ (phi A B) x v =
      fderiv ℝ A x v - (B x * B x * (-(A x ^ 2)⁻¹ * fderiv ℝ A x v) +
        (A x)⁻¹ * (B x * fderiv ℝ B x v + B x * fderiv ℝ B x v)) := by
  have hA' := (hA x).hasFDerivAt
  have hB' := (hB x).hasFDerivAt
  have hinv : HasFDerivAt (fun y => (A y)⁻¹) ((-(A x ^ 2)⁻¹) • fderiv ℝ A x) x :=
    (hasDerivAt_inv (hpos x)).comp_hasFDerivAt x hA'
  have h : HasFDerivAt (phi A B) _ x := hA'.sub ((hB'.mul hB').mul hinv)
  rw [h.fderiv]
  simp [smul_eq_mul]
  ring

theorem intOn_cont {Ω : Set (Fin N → ℝ)} (hΩb : Bornology.IsBounded Ω)
    {c : (Fin N → ℝ) → ℝ} (hc : Continuous c) : IntegrableOn c Ω := by
  have hK : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (Metric.isBounded_closure_of_isBounded hΩb)
  exact (hc.continuousOn.integrableOn_compact hK).mono_set subset_closure

theorem intOn_bdd_mul {Ω : Set (Fin N → ℝ)} (hΩb : Bornology.IsBounded Ω)
    {b c : (Fin N → ℝ) → ℝ} (hb : Measurable b) {M : ℝ} (hM : ∀ x, |b x| ≤ M)
    (hc : Continuous c) : IntegrableOn (fun x => b x * c x) Ω :=
  Integrable.bdd_mul (intOn_cont hΩb hc) hb.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hM x)

theorem cont_dir {Y : (Fin N → ℝ) → ℝ} (hY : ContDiff ℝ 1 Y) (v : Fin N → ℝ) :
    Continuous fun x => fderiv ℝ Y x v :=
  (hY.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The gradient side of the weak formulation tested with `phi`. -/
noncomputable def gradSide (d : ℝ) (A B : (Fin N → ℝ) → ℝ) : (Fin N → ℝ) → ℝ :=
  fun x => d * ∑ i, fderiv ℝ A x (Pi.single i 1) * fderiv ℝ (phi A B) x (Pi.single i 1)

/-- The reaction side of the weak formulation tested with `phi`. -/
noncomputable def reacSide (r K A B : (Fin N → ℝ) → ℝ) : (Fin N → ℝ) → ℝ :=
  fun x => r x * A x * (1 - A x / K x) * phi A B x

theorem gradSide_integrable {Ω : Set (Fin N → ℝ)} (hΩb : Bornology.IsBounded Ω) (d : ℝ)
    {A B : (Fin N → ℝ) → ℝ} (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hpos : ∀ x, A x ≠ 0) : IntegrableOn (gradSide d A B) Ω := by
  apply intOn_cont hΩb
  unfold gradSide
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  exact (cont_dir hA _).mul (cont_dir (phi_contDiff hA hB hpos) _)

theorem reacSide_integrable {Ω : Set (Fin N → ℝ)} (hΩb : Bornology.IsBounded Ω)
    {r K : (Fin N → ℝ) → ℝ} (hr : Measurable r) (hK : Measurable K) {Mr : ℝ}
    (hrb : ∀ x, |r x| ≤ Mr) {k₀ : ℝ} (hk₀ : 0 < k₀) (hKl : ∀ x, k₀ < K x)
    {A B : (Fin N → ℝ) → ℝ} (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hpos : ∀ x, A x ≠ 0) : IntegrableOn (reacSide r K A B) Ω := by
  have hφ : Continuous (phi A B) := (phi_contDiff hA hB hpos).continuous
  have hAc : Continuous A := hA.continuous
  have h1 : IntegrableOn (fun x => r x * (A x * phi A B x)) Ω :=
    intOn_bdd_mul hΩb hr hrb (hAc.mul hφ)
  have hq : ∀ x, |r x / K x| ≤ Mr / k₀ := by
    intro x
    have hKx : 0 < K x := hk₀.trans (hKl x)
    rw [abs_div, abs_of_pos hKx]
    have hM0 : 0 ≤ Mr := (abs_nonneg _).trans (hrb x)
    calc |r x| / K x ≤ Mr / K x := by gcongr; exact hrb x
      _ ≤ Mr / k₀ := by gcongr; exact (hKl x).le
  have h2 : IntegrableOn (fun x => r x / K x * (A x * A x * phi A B x)) Ω :=
    intOn_bdd_mul hΩb (hr.div hK) hq ((hAc.mul hAc).mul hφ)
  have h3 := h1.sub h2
  refine h3.congr (Filter.Eventually.of_forall fun x => ?_)
  have hKx : K x ≠ 0 := (hk₀.trans (hKl x)).ne'
  simp only [Pi.sub_apply, reacSide]
  field_simp

theorem gradSide_add_nonneg {d : ℝ} (hd : 0 < d) {Y₁ Y₂ : (Fin N → ℝ) → ℝ}
    (h₁ : Differentiable ℝ Y₁) (h₂ : Differentiable ℝ Y₂)
    (hY₁ : ∀ x, 0 < Y₁ x) (hY₂ : ∀ x, 0 < Y₂ x) (x : Fin N → ℝ) :
    0 ≤ gradSide d Y₁ Y₂ x + gradSide d Y₂ Y₁ x := by
  unfold gradSide
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_nonneg hd.le (Finset.sum_nonneg fun i _ => ?_)
  rw [fderiv_phi h₁ h₂ (fun y => (hY₁ y).ne'), fderiv_phi h₂ h₁ (fun y => (hY₂ y).ne')]
  generalize fderiv ℝ Y₁ x (Pi.single i 1) = a
  generalize fderiv ℝ Y₂ x (Pi.single i 1) = b
  have hu := hY₁ x
  have hw := hY₂ x
  generalize Y₁ x = u at hu ⊢
  generalize Y₂ x = w at hw ⊢
  have key : a * (a - (w * w * (-(u ^ 2)⁻¹ * a) + u⁻¹ * (w * b + w * b))) +
      b * (b - (u * u * (-(w ^ 2)⁻¹ * b) + w⁻¹ * (u * a + u * a))) =
      (a - u / w * b) ^ 2 + (b - w / u * a) ^ 2 := by
    field_simp
    ring
  rw [key]
  positivity

theorem reacSide_add {r K Y₁ Y₂ : (Fin N → ℝ) → ℝ} (hY₁ : ∀ x, 0 < Y₁ x) (hY₂ : ∀ x, 0 < Y₂ x)
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hKl : ∀ x, k₀ < K x) (x : Fin N → ℝ) :
    reacSide r K Y₁ Y₂ x + reacSide r K Y₂ Y₁ x =
      -(r x / K x * (Y₁ x - Y₂ x) ^ 2 * (Y₁ x + Y₂ x)) := by
  have hu : Y₁ x ≠ 0 := (hY₁ x).ne'
  have hw : Y₂ x ≠ 0 := (hY₂ x).ne'
  have hKx : K x ≠ 0 := (hk₀.trans (hKl x)).ne'
  simp only [reacSide, phi]
  field_simp
  ring

theorem uniq (Ω : Set (Fin N → ℝ)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (d : ℝ) (hd : 0 < d) (r K : (Fin N → ℝ) → ℝ) (hr : Measurable r) (hK : Measurable K)
    (Mr : ℝ) (hrb : ∀ x, |r x| ≤ Mr) (r₀ k₀ : ℝ) (hr₀ : 0 < r₀) (hk₀ : 0 < k₀)
    (hrl : ∀ x, r₀ < r x) (hKl : ∀ x, k₀ < K x)
    (Y₁ Y₂ : (Fin N → ℝ) → ℝ) (hY₁ : ∀ x, 0 < Y₁ x) (hY₂ : ∀ x, 0 < Y₂ x)
    (hc₁ : ContDiff ℝ 1 Y₁) (hc₂ : ContDiff ℝ 1 Y₂)
    (e₁ : ∫ x in Ω, gradSide d Y₁ Y₂ x = ∫ x in Ω, reacSide r K Y₁ Y₂ x)
    (e₂ : ∫ x in Ω, gradSide d Y₂ Y₁ x = ∫ x in Ω, reacSide r K Y₂ Y₁ x) :
    ∀ x ∈ Ω, Y₁ x = Y₂ x := by
  have hn₁ : ∀ x, Y₁ x ≠ 0 := fun x => (hY₁ x).ne'
  have hn₂ : ∀ x, Y₂ x ≠ 0 := fun x => (hY₂ x).ne'
  have hd₁ : Differentiable ℝ Y₁ := hc₁.differentiable one_ne_zero
  have hd₂ : Differentiable ℝ Y₂ := hc₂.differentiable one_ne_zero
  have iG₁ := gradSide_integrable hΩb d hc₁ hc₂ hn₁
  have iG₂ := gradSide_integrable hΩb d hc₂ hc₁ hn₂
  have iR₁ := reacSide_integrable hΩb hr hK hrb hk₀ hKl hc₁ hc₂ hn₁
  have iR₂ := reacSide_integrable hΩb hr hK hrb hk₀ hKl hc₂ hc₁ hn₂
  -- the sum of the gradient sides is nonnegative
  have hG : 0 ≤ (∫ x in Ω, gradSide d Y₁ Y₂ x) + ∫ x in Ω, gradSide d Y₂ Y₁ x := by
    rw [← integral_add iG₁ iG₂]
    exact integral_nonneg fun x => gradSide_add_nonneg hd hd₁ hd₂ hY₁ hY₂ x
  -- the nonnegative function g
  have hg0 : ∀ x, 0 ≤ r x / K x * (Y₁ x - Y₂ x) ^ 2 * (Y₁ x + Y₂ x) := by
    intro x
    have hrx : 0 < r x := hr₀.trans (hrl x)
    have hKx : 0 < K x := hk₀.trans (hKl x)
    have h1 := hY₁ x
    have h2 := hY₂ x
    positivity
  have iS : IntegrableOn (fun x => reacSide r K Y₁ Y₂ x + reacSide r K Y₂ Y₁ x) Ω := iR₁.add iR₂
  have hS : ∫ x in Ω, (reacSide r K Y₁ Y₂ x + reacSide r K Y₂ Y₁ x) = 0 := by
    have hle : ∫ x in Ω, (reacSide r K Y₁ Y₂ x + reacSide r K Y₂ Y₁ x) ≤ 0 :=
      integral_nonpos fun x => by
        rw [reacSide_add hY₁ hY₂ hk₀ hKl x]
        exact neg_nonpos.mpr (hg0 x)
    have hge : 0 ≤ ∫ x in Ω, (reacSide r K Y₁ Y₂ x + reacSide r K Y₂ Y₁ x) := by
      rw [integral_add iR₁ iR₂, ← e₁, ← e₂]
      exact hG
    exact le_antisymm hle hge
  have hae : ∀ᵐ x ∂(volume.restrict Ω), Y₁ x = Y₂ x := by
    have hneg : (0 : (Fin N → ℝ) → ℝ) ≤
        fun x => -(reacSide r K Y₁ Y₂ x + reacSide r K Y₂ Y₁ x) := fun x => by
      simp only [Pi.zero_apply]
      rw [reacSide_add hY₁ hY₂ hk₀ hKl x, neg_neg]
      exact hg0 x
    have hz : ∫ x in Ω, -(reacSide r K Y₁ Y₂ x + reacSide r K Y₂ Y₁ x) = 0 := by
      rw [integral_neg, hS, neg_zero]
    have h0 := (integral_eq_zero_iff_of_nonneg hneg iS.neg).mp hz
    filter_upwards [h0] with x hx
    simp only [Pi.zero_apply] at hx
    rw [reacSide_add hY₁ hY₂ hk₀ hKl x, neg_neg] at hx
    have hrx : 0 < r x := hr₀.trans (hrl x)
    have hKx : 0 < K x := hk₀.trans (hKl x)
    have hsum : 0 < Y₁ x + Y₂ x := add_pos (hY₁ x) (hY₂ x)
    have hq : 0 < r x / K x := div_pos hrx hKx
    have hsq : (Y₁ x - Y₂ x) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hx with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' hq.ne'
        · exact h'
      · exact absurd h hsum.ne'
    exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hsq)
  -- from almost everywhere to everywhere, by continuity
  have hU : IsOpen (Ω ∩ {x | Y₁ x ≠ Y₂ x}) :=
    hΩo.inter (isOpen_ne_fun hc₁.continuous hc₂.continuous)
  have hU0 : volume (Ω ∩ {x | Y₁ x ≠ Y₂ x}) = 0 := by
    rw [ae_restrict_iff' hΩo.measurableSet] at hae
    refine measure_mono_null ?_ (ae_iff.mp hae)
    intro x hx h
    exact hx.2 (h hx.1)
  have hempty :=
    (IsOpen.measure_eq_zero_iff (μ := (volume : Measure (Fin N → ℝ))) hU).mp hU0
  intro x hx
  by_contra hne
  have : x ∈ Ω ∩ {x | Y₁ x ≠ Y₂ x} := ⟨hx, hne⟩
  rw [hempty] at this
  exact this

end OMA.Logi

theorem OMA.solution : type_of% @OMA.S_mo_431501.main := by
  intro N Ω hΩo hΩb d hd r K hr hK hrb _ r₀ k₀ hr₀ hk₀ hrl hKl Y₁ Y₂ hY₁ hY₂ hw₁ hw₂
  obtain ⟨Mr, hMr⟩ := hrb
  obtain ⟨hc₁, hw₁⟩ := hw₁
  obtain ⟨hc₂, hw₂⟩ := hw₂
  exact OMA.Logi.uniq Ω hΩo hΩb d hd r K hr hK Mr hMr r₀ k₀ hr₀ hk₀ hrl hKl Y₁ Y₂ hY₁ hY₂ hc₁ hc₂
    (hw₁ _ (OMA.Logi.phi_contDiff hc₁ hc₂ fun x => (hY₁ x).ne'))
    (hw₂ _ (OMA.Logi.phi_contDiff hc₂ hc₁ fun x => (hY₂ x).ne'))
