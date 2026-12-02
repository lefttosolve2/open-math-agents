import OMAStatements.S_mo_273394

-- Credit: @Oceanswave

/-!
# Positivity of Gaussian correlation `∫ x φ(β x) dγ(x)` (MO 273394)

By negation invariance of the standard Gaussian `γ = gaussianReal 0 1`,
`2 ∫ x φ(β x) dγ(x) = ∫ x (φ(β x) - φ(-β x)) dγ(x)`. For `β > 0` and `φ(-t) < φ(t)` on `t > 0`,
the symmetrized integrand is nonnegative everywhere and strictly positive on `{0}ᶜ`, which has
Gaussian measure `1`. Hence the integral is strictly positive.
-/

namespace OMA.P_mo_273394

open MeasureTheory ProbabilityTheory

def negEquiv : ℝ ≃ᵐ ℝ where
  toFun := fun x => -x
  invFun := fun x => -x
  left_inv := neg_neg
  right_inv := neg_neg
  measurable_toFun := measurable_neg
  measurable_invFun := measurable_neg

lemma measurePreserving_neg_gaussian :
    MeasurePreserving negEquiv (gaussianReal 0 1) (gaussianReal 0 1) := by
  refine ⟨negEquiv.measurable, ?_⟩
  change (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1
  rw [gaussianReal_map_neg, neg_zero]

lemma gaussian_expectation_pos (φ : ℝ → ℝ) (hφ : ∀ x > 0, φ (-x) < φ x)
    (β : ℝ) (hβ : 0 < β) (hg : Integrable (fun x : ℝ => x * φ (β * x)) (gaussianReal 0 1)) :
    0 < ∫ x, x * φ (β * x) ∂gaussianReal 0 1 := by
  let g : ℝ → ℝ := fun x => x * φ (β * x)
  have hmp := measurePreserving_neg_gaussian
  have hg_neg : Integrable (fun x : ℝ => (-x) * φ (β * (-x))) (gaussianReal 0 1) :=
    hmp.integrable_comp_of_integrable hg
  have hint_neg : ∫ x, (-x) * φ (β * (-x)) ∂gaussianReal 0 1 =
      ∫ x, g x ∂gaussianReal 0 1 :=
    hmp.integral_comp' g
  let h : ℝ → ℝ := fun x => g x + (-x) * φ (β * (-x))
  have hh_int : Integrable h (gaussianReal 0 1) := hg.add hg_neg
  have hh_pos : ∀ x : ℝ, x ≠ 0 → 0 < h x := by
    intro x hx
    have hrew : h x = x * (φ (β * x) - φ (-(β * x))) := by
      dsimp only [h, g]
      rw [mul_neg]
      ring
    rw [hrew]
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hpos : 0 < β * (-x) := mul_pos hβ (neg_pos.mpr hlt)
      have hltφ : φ (-(β * (-x))) < φ (β * (-x)) := hφ _ hpos
      have he1 : -(β * (-x)) = β * x := by ring
      have he2 : β * (-x) = -(β * x) := by ring
      rw [he1, he2] at hltφ
      exact mul_pos_of_neg_of_neg hlt (sub_neg.mpr hltφ)
    · have hpos : 0 < β * x := mul_pos hβ hgt
      have hltφ : φ (-(β * x)) < φ (β * x) := hφ _ hpos
      exact mul_pos hgt (sub_pos.mpr hltφ)
  have hh_nonneg : ∀ x : ℝ, 0 ≤ h x := fun x => by
    by_cases hx : x = 0
    · simp [h, g, hx]
    · exact (hh_pos x hx).le
  have hsupp : Function.support h = ({0} : Set ℝ)ᶜ := by
    ext x
    simp only [Function.mem_support, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · intro hne hx0
      exact hne (by simp [h, g, hx0])
    · intro hx0
      exact (hh_pos x hx0).ne'
  have hzero : gaussianReal 0 1 ({0} : Set ℝ) = 0 :=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero) Real.volume_singleton
  have hsupp_pos : 0 < gaussianReal 0 1 (Function.support h) := by
    rw [hsupp, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _),
      measure_univ, hzero, tsub_zero]
    exact zero_lt_one
  have hpos_sum : 0 < ∫ x, h x ∂gaussianReal 0 1 :=
    (integral_pos_iff_support_of_nonneg hh_nonneg hh_int).mpr hsupp_pos
  have hsum_eq : ∫ x, h x ∂gaussianReal 0 1 = 2 * ∫ x, g x ∂gaussianReal 0 1 := by
    change ∫ x, (g x + (-x) * φ (β * (-x))) ∂gaussianReal 0 1 = _
    rw [integral_add hg hg_neg, hint_neg, two_mul]
  linarith

end OMA.P_mo_273394

theorem OMA.solution : type_of% @OMA.S_mo_273394.main := fun φ hφ β hβ hg =>
  OMA.P_mo_273394.gaussian_expectation_pos φ hφ β hβ hg
