import OMAStatements.S_mo_127161
import Mathlib

-- Problem: mo-127161
-- Upstream: https://mathoverflow.net/questions/127161
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_127161

open MeasureTheory OMA.S_mo_127161
open scoped ENNReal

private theorem intmul {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hs : HasCompactSupport u) : Integrable (fun x => u x * v x) :=
  (hu.mul hv).integrable_of_hasCompactSupport (hs.mul_right (f' := v))

private theorem ibp {u v : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hs : HasCompactSupport u) :
    (∫ x, u x * deriv v x) = - ∫ x, deriv u x * v x := by
  apply integral_mul_deriv_eq_deriv_mul_of_integrable
  · exact fun x _ => (hu.differentiable (by norm_num) x).hasDerivAt
  · exact fun x _ => (hv.differentiable (by norm_num) x).hasDerivAt
  · exact intmul hu.continuous hv.continuous_deriv_one hs
  · exact intmul hu.continuous_deriv_one hv.continuous hs.deriv
  · exact intmul hu.continuous hv.continuous hs

private theorem cd1 {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 u :=
  hu.of_le (by norm_num)

private theorem cdder {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (deriv u) :=
  hu.deriv'

theorem dual (μ σ f φ : ℝ → ℝ) (hμ : ContDiff ℝ 1 μ) (hσ : ContDiff ℝ 2 σ)
    (hf : ContDiff ℝ 2 f) (hφ : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) :
    ∫ x, itoBackwardGen μ σ φ x * f x = ∫ x, φ x * fokkerPlanckOp μ σ f x := by
  let a : ℝ → ℝ := fun x => μ x * f x
  let b : ℝ → ℝ := fun x => σ x ^ 2 * f x
  have ha : ContDiff ℝ 1 a := hμ.mul (cd1 hf)
  have hb : ContDiff ℝ 2 b := (hσ.pow 2).mul hf
  have hφ' := cdder hφ
  have hb' := cdder hb
  have h₁ := ibp (cd1 hφ) ha hs
  have h₂ := ibp hφ' (cd1 hb) hs.deriv
  have h₃ := ibp (cd1 hφ) hb' hs
  have i₁ := intmul hφ'.continuous ha.continuous hs.deriv
  have i₂ := intmul hφ'.continuous_deriv_one hb.continuous hs.deriv.deriv
  have i₃ := intmul hφ.continuous ha.continuous_deriv_one hs
  have i₄ := intmul hφ.continuous hb'.continuous_deriv_one hs
  calc
    _ = ∫ x, deriv φ x * a x + (1 / 2 : ℝ) * (deriv (deriv φ) x * b x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [itoBackwardGen, a, b]
      ring
    _ = (∫ x, deriv φ x * a x) + (1 / 2 : ℝ) * ∫ x, deriv (deriv φ) x * b x := by
      rw [integral_add i₁ (i₂.const_mul _), integral_const_mul]
    _ = -(∫ x, φ x * deriv a x) + (1 / 2 : ℝ) * ∫ x, φ x * deriv (deriv b) x := by
      linarith [h₁, h₂, h₃]
    _ = ∫ x, φ x * fokkerPlanckOp μ σ f x := by
      have ineg : Integrable (fun x => -(φ x * deriv a x)) := i₃.neg
      rw [← integral_neg, ← integral_const_mul, ← integral_add ineg (i₄.const_mul _)]
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [fokkerPlanckOp, a, b]
      ring

theorem forward (μ σ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ)
    (hμ : ContDiff ℝ 1 μ) (hσ : ContDiff ℝ 2 σ) (hf : ContDiff ℝ 2 (fun x => f x t))
    (hc : Continuous (fun x => deriv (fun s => f x s) t))
    (hd : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      HasDerivAt (fun s => ∫ x, φ x * f x s) (∫ x, φ x * deriv (fun s => f x s) t) t) :
    ((∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        HasDerivAt (fun s => ∫ x, φ x * f x s) (∫ x, itoBackwardGen μ σ φ x * f x t) t) ↔
      ∀ x : ℝ, deriv (fun s => f x s) t = fokkerPlanckOp μ σ (fun y => f y t) x) := by
  let p : ℝ → ℝ := fun x => deriv (fun s => f x s) t
  let q : ℝ → ℝ := fokkerPlanckOp μ σ (fun y => f y t)
  have ha : ContDiff ℝ 1 (fun x => μ x * f x t) := hμ.mul (cd1 hf)
  have hb : ContDiff ℝ 2 (fun x => σ x ^ 2 * f x t) := (hσ.pow 2).mul hf
  have hq : Continuous q :=
    ha.continuous_deriv_one.neg.add (continuous_const.mul (cdder hb).continuous_deriv_one)
  constructor
  · intro h
    have hae : p =ᵐ[volume] q := by
      apply ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable hq.locallyIntegrable
      intro φ hφ hs
      have hφ₂ : ContDiff ℝ 2 φ := (contDiff_infty.mp hφ) 2
      simp only [smul_eq_mul]
      exact ((hd φ hφ₂ hs).unique (h φ hφ₂ hs)).trans (dual μ σ (fun x => f x t) φ hμ hσ hf hφ₂ hs)
    exact fun x => congrFun ((hc.ae_eq_iff_eq volume hq).mp hae) x
  · intro h φ hφ hs
    rw [dual μ σ (fun x => f x t) φ hμ hσ hf hφ hs]
    simpa only [← h] using hd φ hφ hs

theorem tv (x₀ : ℝ) (ν : Measure ℝ) (hν : IsProbabilityMeasure ν)
    (hac : Measure.AbsolutelyContinuous ν volume) :
    tvDist ν (Measure.dirac x₀) = 2 := by
  let A : Set ℝ := {r : ℝ | ∃ E : Set ℝ, MeasurableSet E ∧
    r = |ν.real E - (Measure.dirac x₀).real E| +
      |ν.real Eᶜ - (Measure.dirac x₀).real Eᶜ|}
  change sSup A = 2
  have hub : ∀ r ∈ A, r ≤ 2 := by
    intro r hr
    rcases hr with ⟨E, hE, rfl⟩
    have bnd (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (S : Set ℝ) :
        |ρ.real S - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonneg measureReal_nonneg]
      simpa only [probReal_univ] using (measureReal_mono (μ := ρ) (Set.subset_univ S))
    have habs (S : Set ℝ) : |ν.real S - (Measure.dirac x₀).real S| ≤ 1 := by
      have h1 := bnd ν S
      have h2 := bnd (Measure.dirac x₀) S
      rw [abs_le] at h1 h2 ⊢
      have h3 : 0 ≤ ν.real S := measureReal_nonneg
      have h4 : 0 ≤ (Measure.dirac x₀).real S := measureReal_nonneg
      constructor <;> linarith
    linarith [habs E, habs Eᶜ]
  have hmem : 2 ∈ A := by
    refine ⟨{x₀}, measurableSet_singleton _, ?_⟩
    have hzero : ν {x₀} = 0 := hac (by simp)
    have hνreal : ν.real {x₀} = 0 := by simp [Measure.real, hzero]
    have hdirac : (Measure.dirac x₀).real {x₀} = 1 := by
      simp [Measure.real]
    rw [probReal_compl_eq_one_sub (measurableSet_singleton _),
      probReal_compl_eq_one_sub (measurableSet_singleton _), hνreal, hdirac]
    norm_num
  exact le_antisymm (csSup_le ⟨2, hmem⟩ hub) (le_csSup ⟨2, hub⟩ hmem)

end OMA.Aux_mo_127161

namespace OMA.Aux_mo_127161

open MeasureTheory OMA.S_mo_127161

private theorem gauss_aux (a k μ x t : ℝ) (ha : 0 < a) (hk : 0 < k) (ht : 0 < t) :
    let g : ℝ → ℝ → ℝ := fun y s => (Real.sqrt (a * s))⁻¹ *
      Real.exp (-((y - μ * s)^2) / (k * s))
    deriv (g x) t = -μ * deriv (fun y => g y t) x +
      (k / 4) * deriv (deriv (fun y => g y t)) x := by
  dsimp only
  let c : ℝ := (Real.sqrt (a * t))⁻¹
  let g : ℝ → ℝ := fun y => c * Real.exp (-((y - μ * t)^2) / (k * t))
  let d : ℝ → ℝ := fun y => -2 * (y - μ * t) / (k * t)
  have hkt : k * t ≠ 0 := mul_ne_zero hk.ne' ht.ne'
  have hg (y : ℝ) : HasDerivAt g (d y * g y) y := by
    have h := (((hasDerivAt_id y).sub_const (μ * t)).pow 2).neg.div_const (k * t)
    have hh := h.exp.const_mul c
    convert hh using 1 <;> try rfl
    simp [g, d]; ring
  have hd (y : ℝ) : HasDerivAt d (-2 / (k * t)) y := by
    have h := (((hasDerivAt_id y).sub_const (μ * t)).const_mul (-2)).div_const (k * t)
    simpa [d] using h
  have h₁ : deriv g = fun y => d y * g y := funext fun y => (hg y).deriv
  have h₂ : deriv (deriv g) x = (-2 / (k * t)) * g x + d x * (d x * g x) := by
    rw [h₁]
    exact ((hd x).mul (hg x)).deriv
  have hat : 0 < a * t := mul_pos ha ht
  have hsqrt : 0 < Real.sqrt (a * t) := Real.sqrt_pos.2 hat
  have hsq : Real.sqrt (a * t) ^ 2 = a * t := Real.sq_sqrt hat.le
  have hp : HasDerivAt (fun s => (Real.sqrt (a * s))⁻¹) (-c / (2 * t)) t := by
    have h := ((hasDerivAt_const_mul (x := t) a).sqrt hat.ne').inv hsqrt.ne'
    convert h using 1 <;> try rfl
    dsimp [c]
    field_simp
    nlinarith [hsq]
  have he : HasDerivAt (fun s => -((x - μ * s)^2) / (k * s))
      ((2 * μ * (x - μ * t) * (k * t) + (x - μ * t)^2 * k) / (k * t)^2) t := by
    have h := (((hasDerivAt_const_mul (x := t) μ).const_sub x).pow 2).neg.div
      (hasDerivAt_const_mul (x := t) k) hkt
    convert h using 1 <;> try rfl
    change _ = (-(2 * (x - μ * t) ^ (2 - 1) * -μ) * (k * t) - (-(x - μ * t)^2) * k) / (k * t)^2
    ring
  have htime := (hp.mul he.exp).deriv
  change deriv (fun s => (Real.sqrt (a * s))⁻¹ * Real.exp (-((x - μ * s)^2) / (k * s))) t =
    -μ * deriv g x + k / 4 * deriv (deriv g) x
  change deriv (fun s => (Real.sqrt (a * s))⁻¹ * Real.exp (-((x - μ * s)^2) / (k * s))) t = _ at htime
  rw [htime, h₂, h₁]
  dsimp [g, d]
  change -c / (2 * t) * Real.exp (-((x - μ * t)^2) / (k * t)) +
    c * (Real.exp (-((x - μ * t)^2) / (k * t)) *
      ((2 * μ * (x - μ * t) * (k * t) + (x - μ * t)^2 * k) / (k * t)^2)) = _
  field_simp
  ring

theorem gauss (μ σ x t : ℝ) (hσ : 0 < σ) (ht : 0 < t) :
    deriv (fun s => gaussianDiffusionDensity μ σ x s) t =
      fokkerPlanckOp (fun _ => μ) (fun _ => σ)
        (fun y => gaussianDiffusionDensity μ σ y t) x := by
  unfold fokkerPlanckOp
  rw [deriv_const_mul_field, deriv_const_mul_field', deriv_const_mul_field]
  have h := gauss_aux (2 * Real.pi * σ^2) (2 * σ^2) μ x t
    (by positivity) (by positivity) ht
  dsimp only at h
  change deriv (fun s => gaussianDiffusionDensity μ σ x s) t =
    -μ * deriv (fun y => gaussianDiffusionDensity μ σ y t) x +
      (2 * σ^2 / 4) * deriv (deriv (fun y => gaussianDiffusionDensity μ σ y t)) x at h
  rw [h]
  ring

end OMA.Aux_mo_127161

theorem OMA.solution : type_of% @OMA.S_mo_127161.main := by
  exact ⟨OMA.Aux_mo_127161.dual, OMA.Aux_mo_127161.forward,
    OMA.Aux_mo_127161.gauss, OMA.Aux_mo_127161.tv⟩
