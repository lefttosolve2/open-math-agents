import OMAStatements.S_mo_104802

-- Problem: mo-104802 (statement written in this run, statements/mo-104802.lean)
-- Credit: @julianibarz

open MeasureTheory

namespace OMA.Mo104802

theorem intervalIdentity {a b : ℝ} {g v : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hv : ContDiff ℝ 2 v)
    (hva : v a = 0) (hvb : v b = 0) (hv'a : deriv v a = 0) (hv'b : deriv v b = 0) :
    (∫ x in a..b, g x * (v x - deriv (deriv v) x)) =
      ∫ x in a..b, (g x - deriv (deriv g) x) * v x := by
  have hg' : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have hv' : ContDiff ℝ 1 (deriv v) := hv.deriv'
  have hg'' := hg'.continuous_deriv_one
  have hv'' := hv'.continuous_deriv_one
  have hdg := hg.differentiable (by norm_num)
  have hdv := hv.differentiable (by norm_num)
  have h₁ : (∫ x in a..b, g x * deriv (deriv v) x) =
      -(∫ x in a..b, deriv g x * deriv v x) := by
    simpa only [hv'a, hv'b, mul_zero, sub_zero, zero_sub] using
      intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun x _ => (hdg x).hasDerivAt)
        (fun x _ => (hv.differentiable_deriv_two x).hasDerivAt)
        (hg'.continuous.intervalIntegrable a b) (hv''.intervalIntegrable a b)
  have h₂ : (∫ x in a..b, deriv g x * deriv v x) =
      -(∫ x in a..b, deriv (deriv g) x * v x) := by
    simpa only [hva, hvb, mul_zero, sub_zero, zero_sub] using
      intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun x _ => (hg.differentiable_deriv_two x).hasDerivAt)
        (fun x _ => (hdv x).hasDerivAt)
        (hg''.intervalIntegrable a b) (hv'.continuous.intervalIntegrable a b)
  simp only [mul_sub, sub_mul]
  have hgv : IntervalIntegrable (fun x => g x * v x) volume a b :=
    (hg.continuous.mul hv.continuous).intervalIntegrable a b
  have hgv'' : IntervalIntegrable (fun x => g x * deriv (deriv v) x) volume a b :=
    (hg.continuous.mul hv'').intervalIntegrable a b
  have hg''v : IntervalIntegrable (fun x => deriv (deriv g) x * v x) volume a b :=
    (hg''.mul hv.continuous).intervalIntegrable a b
  rw [intervalIntegral.integral_sub hgv hgv'',
    intervalIntegral.integral_sub hgv hg''v, h₁, h₂, neg_neg]

theorem integrable_mul_of_compact_right {f w : ℝ → ℝ}
    (hf : Continuous f) (hw : Continuous w) (hs : HasCompactSupport w) :
    Integrable (fun x => f x * w x) :=
  (hf.mul hw).integrable_of_hasCompactSupport (hs.mul_left (f := f))

theorem lineIdentity {g v : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hv : ContDiff ℝ 2 v) (hs : HasCompactSupport v) :
    (∫ x : ℝ, g x * (v x - deriv (deriv v) x)) =
      ∫ x : ℝ, (g x - deriv (deriv g) x) * v x := by
  have hg' : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have hv' : ContDiff ℝ 1 (deriv v) := hv.deriv'
  have hg'' := hg'.continuous_deriv_one
  have hv'' := hv'.continuous_deriv_one
  have hdg := hg.differentiable (by norm_num)
  have hdv := hv.differentiable (by norm_num)
  have hgv := integrable_mul_of_compact_right hg.continuous hv.continuous hs
  have hgv'' := integrable_mul_of_compact_right hg.continuous hv'' hs.deriv.deriv
  have hg'v' := integrable_mul_of_compact_right hg'.continuous hv'.continuous hs.deriv
  have hg''v := integrable_mul_of_compact_right hg'' hv.continuous hs
  have h₁ : (∫ x : ℝ, g x * deriv (deriv v) x) =
      -(∫ x : ℝ, deriv g x * deriv v x) :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => (hdg x).hasDerivAt)
      (fun x _ => (hv.differentiable_deriv_two x).hasDerivAt)
      hgv'' hg'v' (integrable_mul_of_compact_right hg.continuous hv'.continuous hs.deriv)
  have h₂ : (∫ x : ℝ, deriv g x * deriv v x) =
      -(∫ x : ℝ, deriv (deriv g) x * v x) :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => (hg.differentiable_deriv_two x).hasDerivAt)
      (fun x _ => (hdv x).hasDerivAt)
      hg'v' hg''v (integrable_mul_of_compact_right hg'.continuous hv.continuous hs)
  simp only [mul_sub, sub_mul]
  rw [integral_sub hgv hgv'', integral_sub hgv hg''v, h₁, h₂, neg_neg]

theorem continuousVariation {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) :
    Continuous (fun x => v x - deriv (deriv v) x) := by
  have hv' : ContDiff ℝ 1 (deriv v) := hv.deriv'
  exact hv.continuous.sub hv'.continuous_deriv_one

theorem compactVariation {v : ℝ → ℝ} (hs : HasCompactSupport v) :
    HasCompactSupport (fun x => v x - deriv (deriv v) x) :=
  hs.sub hs.deriv.deriv

theorem variationPath {u v : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (t : ℝ) :
    (fun x => (u x + t * v x) - deriv (deriv (fun y => u y + t * v y)) x) =
      fun x => (u x - deriv (deriv u) x) + t * (v x - deriv (deriv v) x) := by
  have h₁ : deriv (fun y => u y + t * v y) = fun y => deriv u y + t * deriv v y := by
    funext y
    exact (((hu.differentiable (by norm_num) y).hasDerivAt).add
      (((hv.differentiable (by norm_num) y).hasDerivAt).const_mul t)).deriv
  funext x
  have h₂ : deriv (fun y => deriv u y + t * deriv v y) x =
      deriv (deriv u) x + t * deriv (deriv v) x :=
    ((hu.differentiable_deriv_two x).hasDerivAt.add
      ((hv.differentiable_deriv_two x).hasDerivAt.const_mul t)).deriv
  rw [h₁, h₂]
  ring

end OMA.Mo104802

open OMA.Mo104802

theorem OMA.solution : type_of% @OMA.S_mo_104802.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b _ g v hg hv hva hvb hv'a hv'b
    exact intervalIdentity hg hv hva hvb hv'a hv'b
  · intro a b _ F u g v hu hg hv hva hvb hv'a hv'b hF
    rw [← intervalIdentity hg hv hva hvb hv'a hv'b]
    simpa only [variationPath hu hv] using hF _ (continuousVariation hv)
  · intro g v hg hv hs
    exact lineIdentity hg hv hs
  · intro F u g v hu hg hv hs hF
    rw [← lineIdentity hg hv hs]
    simpa only [variationPath hu hv] using hF _ (continuousVariation hv) (compactVariation hs)
