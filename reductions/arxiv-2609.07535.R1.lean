import OMAStatements.S_arxiv_2609_07535

-- Reduction arxiv-2609.07535.R1 of On Analyticity of Solitons for the Periodic Dispersion-Managed Nonlinear Schrödinger Equation
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2609_07535_R1

open OMA.S_arxiv_2609_07535
open MeasureTheory Filter
open scoped ENNReal FourierTransform SchwartzMap

private theorem negMeasurePreserving : MeasurePreserving (fun x : ℝ => -x) volume volume :=
  Measure.measurePreserving_neg _

private noncomputable def reflect : Data →ₗᵢ[ℂ] Data :=
  Lp.compMeasurePreservingₗᵢ ℂ _ negMeasurePreserving

private theorem reflect_ae (u : Data) :
    ∀ᵐ x ∂(volume : Measure ℝ), reflect u x = u (-x) :=
  Lp.coeFn_compMeasurePreserving u negMeasurePreserving

private theorem reflect_fourier (u : Data) : reflect (𝓕 u) = 𝓕⁻ u := by
  let P := fun v : Data => reflect (𝓕 v) = 𝓕⁻ v
  apply DenseRange.induction_on (p := P)
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) u
  · exact isClosed_eq (reflect.continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous)
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous
  intro f
  change reflect (𝓕 (f.toLp 2)) = 𝓕⁻ (f.toLp 2)
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourierInv_eq]
  let g : 𝓢(ℝ, ℂ) := 𝓕 f
  let k : 𝓢(ℝ, ℂ) := 𝓕⁻ f
  change reflect (g.toLp 2 volume) = k.toLp 2 volume
  have hg := negMeasurePreserving.quasiMeasurePreserving.ae (g.coeFn_toLp 2 volume)
  apply Lp.ext
  filter_upwards [reflect_ae (g.toLp 2 volume), hg, k.coeFn_toLp 2 volume]
    with x hReflect hFourier hInverse
  exact hReflect.trans (hFourier.trans hInverse.symm)

private theorem fourier_reflect (u : Data) : 𝓕 (reflect u) = reflect (𝓕 u) := by
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  change F (reflect u) = reflect (F u)
  have h : reflect (F (F.symm u)) = F.symm (F.symm u) := reflect_fourier (F.symm u)
  rw [F.apply_symm_apply] at h
  rw [h, F.apply_symm_apply]
  exact (reflect_fourier u).symm

private theorem fourier_evolve_ae (t : ℝ) (u : Data) :
    (𝓕 (evolve t u) : Data) =ᵐ[volume] multiplier t (𝓕 u) := by
  unfold evolve
  change ⇑((Lp.fourierTransformₗᵢ ℝ ℂ) ((Lp.fourierTransformₗᵢ ℝ ℂ).symm _)) =ᵐ[volume] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact MemLp.coeFn_toLp _

private theorem evolve_reflect (t : ℝ) (u : Data) :
    evolve t (reflect u) = reflect (evolve t u) := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  change 𝓕 (evolve t (reflect u)) = 𝓕 (reflect (evolve t u))
  rw [fourier_reflect]
  apply Lp.ext
  have hv := fourier_evolve_ae t (reflect u)
  rw [fourier_reflect] at hv
  filter_upwards [hv, reflect_ae (𝓕 u), reflect_ae (𝓕 (evolve t u)),
    negMeasurePreserving.quasiMeasurePreserving.ae (fourier_evolve_ae t u)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₄]
  simp only [multiplier, h₂, neg_sq]

private theorem objective_reflect (u : Data) : objective (reflect u) = objective u := by
  unfold objective
  apply lintegral_congr
  intro t
  rw [evolve_reflect]
  calc
    (∫⁻ x : ℝ, (‖reflect (evolve t u) x‖ₑ : ℝ≥0∞) ^ 4) =
        ∫⁻ x : ℝ, (‖evolve t u (-x)‖ₑ : ℝ≥0∞) ^ 4 := by
      apply lintegral_congr_ae
      filter_upwards [reflect_ae (evolve t u)] with x hx
      rw [hx]
    _ = _ := (negMeasurePreserving.lintegral_map_equiv
      (fun x : ℝ => (‖evolve t u x‖ₑ : ℝ≥0∞) ^ 4)
      (LinearIsometryEquiv.neg ℝ (E := ℝ)).toHomeomorph.toMeasurableEquiv).symm

/-- Restricted orbit rigidity for a maximizer and its spatial reflection. -/
def H1 : Prop :=
  ∀ u v : Data, ‖u‖ = 1 → ‖v‖ = 1 → objective v = objective u →
    (∀ w : Data, ‖w‖ = 1 → objective w ≤ objective u) →
    (∀ᵐ x ∂(volume : Measure ℝ), v x = u (-x)) →
    ∃ a b : ℝ, ∃ c : ℂ, ∀ᵐ x ∂(volume : Measure ℝ),
      v x = c * phase (-2 * b * (x + a)) * u (x + 2 * a)

/-- A unit datum that is odd after translation and demodulation admits a better competitor. -/
def H2 : Prop :=
  ∀ (u : Data) (a b : ℝ), ‖u‖ = 1 →
    (∀ᵐ x ∂(volume : Measure ℝ), u (a + x) = -(phase (2 * b * x) * u (a - x))) →
    ∃ v : Data, ‖v‖ = 1 ∧ objective u < objective v

private theorem phase_mul_reflected (b x : ℝ) :
    phase (2 * b * x) * phase (2 * b * (-x)) = 1 := by
  rw [show 2 * b * (-x) = -(2 * b * x) by ring]
  simp [phase, ← Complex.exp_add]

private theorem reflection_scalar_sq {u : Data} (hu : ‖u‖ = 1) {a b : ℝ} {c : ℂ}
    (h : ∀ᵐ x ∂(volume : Measure ℝ),
      u (a + x) = c * phase (2 * b * x) * u (a - x)) : c * c = 1 := by
  by_contra hne
  have hzero : ∀ᵐ x ∂(volume : Measure ℝ), u (a + x) = 0 := by
    filter_upwards [h, negMeasurePreserving.quasiMeasurePreserving.ae h] with x hx hy
    have hback : u (a - x) = c * phase (2 * b * (-x)) * u (a + x) := by
      simpa only [sub_eq_add_neg, neg_neg] using hy
    have hsq : u (a + x) = (c * c) * u (a + x) := calc
      _ = c * phase (2 * b * x) * (c * phase (2 * b * (-x)) * u (a + x)) := by
        rw [← hback]; exact hx
      _ = (c * c) * (phase (2 * b * x) * phase (2 * b * (-x))) * u (a + x) := by ring
      _ = _ := by rw [phase_mul_reflected, mul_one]
    have hprod : (c * c - 1) * u (a + x) = 0 := by linear_combination -hsq
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)
  have hv : (u : ℝ → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [(measurePreserving_add_left (volume : Measure ℝ) (-a)).quasiMeasurePreserving.ae
      hzero] with x hx
    simpa only [← add_assoc, add_neg_cancel, zero_add, Pi.zero_apply] using hx
  have hvanish : u = (0 : Data) :=
    Lp.ext (hv.trans (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).symm)
  simp [hvanish] at hu

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_07535.main := by
  intro rigidity oddComparison u hu hmax
  obtain ⟨a, b, c, hc⟩ := rigidity u (reflect u) hu ((reflect.norm_map u).trans hu)
    (objective_reflect u) hmax (reflect_ae u)
  have orbit : ∀ᵐ x ∂(volume : Measure ℝ),
      u (-x) = c * phase (-2 * b * (x + a)) * u (x + 2 * a) := by
    filter_upwards [hc, reflect_ae u] with x h₁ h₂
    exact h₂.symm.trans h₁
  have h : ∀ᵐ x ∂(volume : Measure ℝ),
      u (a + x) = c * phase (2 * b * x) * u (a - x) := by
    have hmap := (measurePreserving_add_left (volume : Measure ℝ) (-a)).comp negMeasurePreserving
    filter_upwards [hmap.quasiMeasurePreserving.ae orbit] with x hx
    change u (-(-a + -x)) = c * phase (-2 * b * ((-a + -x) + a)) *
      u ((-a + -x) + 2 * a) at hx
    rw [show -(-a + -x) = a + x by ring,
      show -2 * b * ((-a + -x) + a) = 2 * b * x by ring,
      show (-a + -x) + 2 * a = a - x by ring] at hx
    exact hx
  have hc_sq := reflection_scalar_sq hu h
  have hc_sign : (c - 1) * (c + 1) = 0 := by linear_combination hc_sq
  rcases mul_eq_zero.mp hc_sign with hpos | hneg
  · refine ⟨a, b, ?_⟩
    simpa only [sub_eq_zero.mp hpos, one_mul] using h
  · have hc_neg : c = -1 := eq_neg_of_add_eq_zero_left hneg
    obtain ⟨v, hv, hgt⟩ := oddComparison u a b hu (by
      simpa [hc_neg, mul_assoc] using h)
    exact False.elim ((not_lt_of_ge (hmax v hv)) hgt)

end OMA.R_arxiv_2609_07535_R1
