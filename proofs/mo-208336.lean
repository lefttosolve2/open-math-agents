import OMAStatements.S_mo_208336
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Comp

open Bundle
open scoped Manifold

noncomputable section

namespace MixedHessian

open OMA.S_mo_208336

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

private theorem cov_agrees_at_zero
    (c c' : CovariantDerivative I E (fun q : M ↦ TangentSpace I q))
    {p : M} {X : (q : M) → TangentSpace I q}
    (hX : MDiffAt (T% X) p) (hp : X p = 0) :
    c X p = c' X p := by
  have h := IsCovariantDerivativeOn.difference_apply
    c.isCovariantDerivativeOnUniv c'.isCovariantDerivativeOnUniv
    (hx := Set.mem_univ p) hX
  have h' : 0 = c X p - c' X p := by simpa [hp] using h
  exact sub_eq_zero.mp h'.symm

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
private theorem inner_eq_all (g : RiemannianMetric (fun q : M ↦ TangentSpace I q)) {p : M}
    (v w : TangentSpace I p) (hvw : ∀ y, g.inner p v y = g.inner p w y) : v = w := by
  by_contra hn
  have hp := g.pos p (v - w) (sub_ne_zero.mpr hn)
  have hz : g.inner p (v - w) (v - w) = 0 := by
    calc
      _ = g.inner p v (v - w) - g.inner p w (v - w) := by
        have hmap := map_sub (g.inner p) v w
        rw [hmap]
        rfl
      _ = 0 := sub_eq_zero.mpr (hvw (v - w))
  exact (ne_of_gt hp) hz

/-- At a critical point, raising an index of the mixed form with the first metric uniquely
recovers an endomorphism. Pairing it using the gradient metric gives the Hessian and hence
the same negative dimensions. The second variation is independent of the extension used. -/
theorem mixed_recovers_hessian
    (g g' : RiemannianMetric (fun q : M ↦ TangentSpace I q))
    (c c' : CovariantDerivative I E (fun q : M ↦ TangentSpace I q))
    (hc' : PreservesMetric g' c') (f : M → ℝ)
    (X : (q : M) → TangentSpace I q) (hgrad : IsMetricGradient g' f X)
    (p : M) (hp : mvfderiv I f p = 0)
    (hX : MDiffAt (T% X) p) :
    ∃! L : TangentSpace I p →L[ℝ] TangentSpace I p,
      (∀ y z, g.inner p (L z) y = mixedForm g c X p y z) ∧
      (∀ (Y : (q : M) → TangentSpace I q) (z : TangentSpace I p), MDiffAt (T% Y) p →
        g'.inner p (L z) (Y p) = secondVariation f p Y z) ∧
      (fun y z ↦ g'.inner p (L z) y) = hessian (I := I) f p ∧
      negativeDimensions (fun y z ↦ g'.inner p (L z) y) =
        negativeDimensions (hessian (I := I) f p) := by
  have hzero : X p = 0 := by
    by_contra hn
    have hpos := g'.pos p (X p) hn
    have hz : g'.inner p (X p) (X p) = 0 := by simpa [hp] using hgrad p (X p)
    exact (ne_of_gt hpos) hz
  refine ⟨c X p, ?_, ?_⟩
  · have hderiv (Y : (q : M) → TangentSpace I q) (z : TangentSpace I p)
        (hY : MDiffAt (T% Y) p) : g'.inner p (c X p z) (Y p) = secondVariation f p Y z := by
      have hfun : (fun q ↦ g'.inner q (X q) (Y q)) =
          (fun q ↦ mvfderiv I f q (Y q)) := funext (fun q ↦ hgrad q (Y q))
      rw [secondVariation, cov_agrees_at_zero c c' hX hzero, ← hfun]
      simpa [hzero] using (hc' p X Y z hX hY).symm
    have hH : (fun y z ↦ g'.inner p (c X p z) y) = hessian (I := I) f p := by
      funext y z
      simpa [hessian] using hderiv (FiberBundle.extend E y) z
        (FiberBundle.mdifferentiableAt_extend I E y)
    exact ⟨fun _ _ ↦ rfl, hderiv, hH, congrArg negativeDimensions hH⟩
  · intro L hL
    ext z
    exact inner_eq_all g (L z) (c X p z) (fun y ↦ hL.1 y z)

end MixedHessian

open Bundle
open scoped Manifold ContDiff

noncomputable section
namespace MixedHessianExample

abbrev Plane := ℝ × ℝ
abbrev Model := 𝓘(ℝ, Plane)
abbrev Fiber (x : Plane) := TangentSpace Model x

def coordinateForm (s a : ℝ) : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (x - s • y) (x - s • y) +
    a • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp y y

lemma coordinateForm_apply (s a : ℝ) (u v : Plane) :
    coordinateForm s a u v = (u.1 - s * u.2) * (v.1 - s * v.2) + a * u.2 * v.2 := by
  simp [coordinateForm, mul_assoc]
  ring

private lemma coordinateForm_pos (s a : ℝ) (ha : 1 ≤ a) (v : Plane) (hv : v ≠ 0) :
    0 < coordinateForm s a v v := by
  rw [coordinateForm_apply]
  have ha' : 0 < a := by linarith
  by_cases hy : v.2 = 0
  · have hx : v.1 ≠ 0 := fun hx ↦ hv (Prod.ext hx hy)
    simp [hy, mul_self_pos.mpr hx]
  · have hp := mul_self_pos.mpr hy
    nlinarith [mul_pos ha' hp, sq_nonneg (v.1 - s * v.2)]

private lemma coordinateForm_symm (s a : ℝ) (u v : Plane) :
    coordinateForm s a u v = coordinateForm s a v u := by
  simp only [coordinateForm_apply]
  ring

def constantMetric (s a : ℝ) (hs : |s| ≤ 1) (ha : 1 ≤ a) :
    ContMDiffRiemannianMetric Model 1 Plane Fiber where
  inner _ := coordinateForm s a
  symm _ u v := coordinateForm_symm s a u v
  pos _ v hv := coordinateForm_pos s a ha v hv
  isVonNBounded _ := by
    change Bornology.IsVonNBounded ℝ {v : Plane | coordinateForm s a v v < 1}
    refine Bornology.IsVonNBounded.subset ?_ (NormedSpace.isVonNBounded_ball ℝ Plane 3)
    intro v hv
    change coordinateForm s a v v < 1 at hv
    rw [coordinateForm_apply] at hv
    have hs1 : (v.1 - s * v.2)^2 < 1 := by
      nlinarith [mul_nonneg (show 0 ≤ a by linarith) (sq_nonneg v.2)]
    have hs2 : v.2^2 < 1 := by
      nlinarith [sq_nonneg (v.1 - s * v.2), mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg v.2)]
    have h1 : |v.1 - s * v.2| < 1 := by simpa using (sq_lt_sq (a := v.1 - s * v.2) (b := 1)).mp (by simpa using hs1)
    have h2 : |v.2| < 1 := by simpa using (sq_lt_sq (a := v.2) (b := 1)).mp (by simpa using hs2)
    have h3 : |s * v.2| ≤ |v.2| := by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_right hs (abs_nonneg v.2)
    have h4 : |v.1| ≤ |v.1 - s * v.2| + |s * v.2| := by
      simpa only [sub_add_cancel] using abs_add_le (v.1 - s * v.2) (s * v.2)
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]
    constructor <;> linarith
  contMDiff := by
    intro x
    let g (b : Plane) : Fiber b →L[ℝ] Fiber b →L[ℝ] ℝ := coordinateForm s a
    refine (contMDiffAt_section (IB := Model) (F := Plane →L[ℝ] Plane →L[ℝ] ℝ)
      (s := g) (n := 1) x).2 ?_
    convert! contMDiffAt_const (c := coordinateForm s a)
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rename_i y
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, TangentBundle.symmL_model_space]
    have hy : y ∈ (trivializationAt (Plane →L[ℝ] ℝ) (fun q ↦ Fiber q →L[ℝ] ℝ) x).baseSet := by
      rw [hom_trivializationAt_baseSet]
      constructor
      · simp [chartAt_self_eq]
      · exact Set.mem_univ y
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hy]
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, TangentBundle.symmL_model_space]
    have hyReal : y ∈ (trivializationAt ℝ (fun _ : Plane ↦ ℝ) x).baseSet := Set.mem_univ y
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hyReal]
    rfl

end MixedHessianExample

open Bundle
open scoped Manifold ContDiff

noncomputable section
namespace MixedHessianExample


lemma section_differentiable {X : (x : Plane) → TangentSpace 𝓘(ℝ, Plane) x} {p : Plane}
    (hx : MDifferentiableAt Model Model.tangent
      (fun x : Plane ↦ (⟨x, X x⟩ : TangentBundle Model Plane)) p) :
    DifferentiableAt ℝ (fun x : Plane ↦ (X x : Plane)) p := by
  have h := (contMDiff_snd_tangentBundle_modelSpace (n := 1) Plane Model).mdifferentiableAt
    (x := (⟨p, X p⟩ : TangentBundle Model Plane)) (show (1 : ℕ∞ω) ≠ 0 by decide)
  have H := h.comp (f := fun x : Plane ↦ (⟨x, X x⟩ : TangentBundle Model Plane)) p hx
  exact mdifferentiableAt_iff_differentiableAt.mp H

def flat : CovariantDerivative Model Plane Fiber where
  toFun X p := fderiv ℝ (fun x : Plane ↦ (X x : Plane)) p
  isCovariantDerivativeOnUniv := by
    constructor
    · intro X Y p hX hY _
      exact fderiv_add (section_differentiable hX) (section_differentiable hY)
    · intro X a p hX ha _
      have hd : DifferentiableAt ℝ a p := mdifferentiableAt_iff_differentiableAt.mp ha
      simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
      exact fderiv_smul hd (section_differentiable hX)

theorem flat_torsion_free : flat.torsion = 0 := by
  rw [CovariantDerivative.torsion_eq_zero_iff]
  intro X Y p _ _
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  let U : Plane → Plane := fun x ↦ X x
  let V : Plane → Plane := fun x ↦ Y x
  have h : VectorField.lieBracketWithin ℝ U V Set.univ = VectorField.lieBracket ℝ U V :=
    VectorField.lieBracketWithin_univ
  exact (congrFun h p).symm

end MixedHessianExample

namespace MixedHessianExample

noncomputable section


def metric (u v : Plane) : ℝ :=
  (u.1 - u.2) * (v.1 - v.2) + 2 * u.2 * v.2

def euclidean (u v : Plane) : ℝ := u.1 * v.1 + u.2 * v.2

def f (x : Plane) : ℝ := (x.1 + x.2)^2 + x.2^2 / 2

def field (x : Plane) : Plane := (2 * (x.1 + x.2), 2 * x.1 + 3 * x.2)

def line (p v : Plane) (t : ℝ) : Plane := (p.1 + t * v.1, p.2 + t * v.2)

lemma metric_positive (v : Plane) (hv : v ≠ 0) : 0 < metric v v := by
  have he : metric v v = (v.1 - v.2)^2 + 2 * v.2^2 := by
    unfold metric
    ring
  rw [he]
  by_cases hy : v.2 = 0
  · have hx : v.1 ≠ 0 := fun hx ↦ hv (Prod.ext hx hy)
    rw [hy, sub_zero]
    positivity
  · have hs : 0 < v.2^2 := sq_pos_of_ne_zero hy
    positivity

lemma df_along (p v : Plane) :
    HasDerivAt (fun t : ℝ ↦ f (line p v t)) (euclidean (field p) v) 0 := by
  have lin (a b : ℝ) : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
    simpa using HasDerivAt.const_add a (HasDerivAt.mul_const (hasDerivAt_id' (0 : ℝ)) b)
  have h1 := HasDerivAt.pow (HasDerivAt.add (lin p.1 v.1) (lin p.2 v.2)) 2
  have h2 := HasDerivAt.div_const (HasDerivAt.pow (lin p.2 v.2) 2) 2
  convert HasDerivAt.add h1 h2 using 1 <;> (try simp [f, line, euclidean, field]) <;> (first | rfl | ring)

lemma dfield_along (p v : Plane) :
    HasDerivAt (fun t : ℝ ↦ field (line p v t)) (field v) 0 := by
  have lin (a b : ℝ) : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
    simpa using HasDerivAt.const_add a (HasDerivAt.mul_const (hasDerivAt_id' (0 : ℝ)) b)
  exact HasDerivAt.prodMk
    (HasDerivAt.const_mul 2 (HasDerivAt.add (lin p.1 v.1) (lin p.2 v.2)))
    (HasDerivAt.add (HasDerivAt.const_mul 2 (lin p.1 v.1))
      (HasDerivAt.const_mul 3 (lin p.2 v.2)))

lemma only_critical {p : Plane} (hp : field p = 0) : p = 0 := by
  have h1 : 2 * (p.1 + p.2) = 0 := congrArg Prod.fst hp
  have h2 : 2 * p.1 + 3 * p.2 = 0 := congrArg Prod.snd hp
  exact Prod.ext (by change p.1 = 0; linarith) (by change p.2 = 0; linarith)

lemma hessian_positive (v : Plane) (hv : v ≠ 0) : 0 < euclidean (field v) v := by
  have he : euclidean (field v) v = 2 * (v.1 + v.2)^2 + v.2^2 := by
    simp only [euclidean, field]
    ring
  rw [he]
  by_cases hy : v.2 = 0
  · have hx : v.1 ≠ 0 := fun hx ↦ hv (Prod.ext hx hy)
    rw [hy, add_zero]
    positivity
  · have hs : 0 < v.2^2 := sq_pos_of_ne_zero hy
    positivity

lemma mixed_negative :
    metric (field (-3, 1)) (-3, 1) = -2 := by
  norm_num [metric, field]

lemma mixed_positive :
    metric (field (0, 1)) (0, 1) = 7 := by
  norm_num [metric, field]

end
end MixedHessianExample

namespace MixedHessianExample
open MixedHessian
open OMA.S_mo_208336
open ContinuousLinearMap

private lemma flat_preserves (s a : ℝ) (hs : |s| ≤ 1) (ha : 1 ≤ a) :
    PreservesMetric (constantMetric s a hs ha).toRiemannianMetric flat := by
  intro p U V z hU hV
  let B := coordinateForm s a
  let U0 : Plane → Plane := fun x ↦ U x
  let V0 : Plane → Plane := fun x ↦ V x
  have h1 : DifferentiableAt ℝ U0 p := section_differentiable hU
  have h2 : DifferentiableAt ℝ V0 p := section_differentiable hV
  have hB : HasFDerivAt (fun x ↦ B (U0 x)) (B.comp (fderiv ℝ U0 p)) p :=
    B.hasFDerivAt.comp p h1.hasFDerivAt
  have hD := hB.clm_apply h2.hasFDerivAt
  have hD' := congrArg (fun D : Plane →L[ℝ] ℝ ↦ D z) hD.fderiv
  change mvfderiv Model (fun x : Plane ↦ B (U0 x) (V0 x)) p z = _
  simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
  calc
    _ = B (U0 p) ((fderiv ℝ V0 p) z) + B ((fderiv ℝ U0 p) z) (V0 p) := hD'
    _ = _ := add_comm _ _

private lemma line_derivative (p v : Plane) : HasDerivAt (line p v) v 0 := by
  have lin (a b : ℝ) : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
    simpa using HasDerivAt.const_add a (HasDerivAt.mul_const (hasDerivAt_id' (0 : ℝ)) b)
  have h := HasDerivAt.prodMk (lin p.1 v.1) (lin p.2 v.2)
  exact h

private lemma differentiable_f (p : Plane) : DifferentiableAt ℝ f p := by
  unfold f
  fun_prop

private lemma differentiable_field (p : Plane) : DifferentiableAt ℝ field p := by
  unfold field
  fun_prop

private lemma gradient_model (p v : Plane) :
    mvfderiv Model f p v = euclidean (field p) v := by
  have hd := (differentiable_f p).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_derivative p v)
    (show p = line p v 0 by simp [line])
  have hu := (df_along p v).unique hd
  simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
  exact hu.symm

private lemma flat_field_model (p v : Plane) : flat field p v = field v := by
  have hd := (differentiable_field p).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_derivative p v)
    (show p = line p v 0 by simp [line])
  exact hd.unique (dfield_along p v)


def exampleG : ContMDiffRiemannianMetric Model 1 Plane Fiber :=
  constantMetric 1 2 (by norm_num) (by norm_num)

def exampleGPrime : ContMDiffRiemannianMetric Model 1 Plane Fiber :=
  constantMetric 0 1 (by norm_num) (by norm_num)

lemma exampleG_apply (p : Plane) (u v : Plane) :
    exampleG.toRiemannianMetric.inner p u v = metric u v := by
  change coordinateForm 1 2 u v = metric u v
  simp [coordinateForm_apply, metric, mul_assoc]

lemma exampleGPrime_apply (p : Plane) (u v : Plane) :
    exampleGPrime.toRiemannianMetric.inner p u v = euclidean u v := by
  change coordinateForm 0 1 u v = euclidean u v
  simp [coordinateForm_apply, euclidean]

lemma example_gradient : IsMetricGradient exampleGPrime.toRiemannianMetric f field := by
  intro p v
  exact (exampleGPrime_apply p (field p) v).trans (gradient_model p v).symm

lemma example_critical : mvfderiv Model f (0 : Plane) = 0 := by
  ext v
  have h := gradient_model (0 : Plane) (show Plane from v)
  exact h.trans (by norm_num [euclidean, field])

lemma example_field_smooth :
    ContMDiff Model Model.tangent 1 (fun p : Plane ↦ (⟨p, field p⟩ : TangentBundle Model Plane)) := by
  intro p
  apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
  unfold field
  fun_prop

lemma true_hessian_eq (u v : Plane) :
    hessian (I := Model) f (0 : Plane) u v = euclidean (field v) u := by
  have hX : MDifferentiableAt Model Model.tangent
      (fun p : Plane ↦ (⟨p, field p⟩ : TangentBundle Model Plane)) (0 : Plane) :=
    (example_field_smooth (0 : Plane)).mdifferentiableAt (by decide)
  obtain ⟨L, hL, _⟩ := mixed_recovers_hessian
    exampleG.toRiemannianMetric exampleGPrime.toRiemannianMetric flat flat
    (flat_preserves 0 1 (by norm_num) (by norm_num)) f field example_gradient 0 example_critical hX
  have h : L v = flat field 0 v :=
    inner_eq_all exampleG.toRiemannianMetric (L v) (flat field 0 v) (fun y ↦ hL.1 y v)
  have hH := congrFun (congrFun hL.2.2.1 u) v
  rw [← hH, h]
  exact (exampleGPrime_apply 0 (flat field 0 v) u).trans
    (congrArg (fun w : Plane ↦ euclidean w u) (flat_field_model 0 v))

/-- The mixed quadratic form has a negative direction at a genuine Morse minimum. -/
theorem example_mixed_has_negative_direction :
    ContDiff ℝ 2 f ∧
    flat.torsion = 0 ∧
    PreservesMetric exampleG.toRiemannianMetric flat ∧
    PreservesMetric exampleGPrime.toRiemannianMetric flat ∧
    IsMetricGradient exampleGPrime.toRiemannianMetric f field ∧
    mvfderiv Model f (0 : Plane) = 0 ∧
    (∀ v : Plane, v ≠ 0 → 0 < hessian (I := Model) f (0 : Plane) v v) ∧
    mixedForm exampleG.toRiemannianMetric flat field (0 : Plane) ((-3, 1) : Plane) ((-3, 1) : Plane) < 0 := by
  refine ⟨by unfold f; fun_prop, flat_torsion_free, flat_preserves 1 2 (by norm_num) (by norm_num),
    flat_preserves 0 1 (by norm_num) (by norm_num), example_gradient, example_critical, ?_, ?_⟩
  · intro v hv
    rw [true_hessian_eq]
    exact hessian_positive v hv
  · change exampleG.toRiemannianMetric.inner 0 (flat field 0 (-3, 1)) (-3, 1) < 0
    have h : exampleG.toRiemannianMetric.inner 0 (flat field 0 (-3, 1)) (-3, 1) = -2 :=
      (exampleG_apply 0 (flat field 0 (-3, 1)) (-3, 1)).trans
        ((congrArg (fun w : Plane ↦ metric w (-3, 1)) (flat_field_model 0 (-3, 1))).trans mixed_negative)
    exact h.trans_lt (by norm_num)


theorem witnessed_counterexample : Counterexample := by
  obtain ⟨hs, ht, hG, hG', hGrad, hCrit, hPos, hNeg⟩ := example_mixed_has_negative_direction
  refine ⟨exampleG, exampleGPrime, flat, f, field, 0, ((-3, 1) : Plane),
    hs, ht, hG, hG', hGrad, hCrit, ?_, ?_, hPos, hNeg⟩
  · intro q hq
    have hf0 : f 0 = 0 := by norm_num [f]
    rw [hf0]
    unfold f
    by_cases hq₂ : q.2 = 0
    · have hq₁ : q.1 ≠ 0 := fun hq₁ ↦ hq (Prod.ext hq₁ hq₂)
      have hp : 0 < q.1^2 := sq_pos_of_ne_zero hq₁
      simpa [hq₂] using hp
    · have hp : 0 < q.2^2 := sq_pos_of_ne_zero hq₂
      positivity
  · intro q hq
    apply only_critical
    have h0 (v : Plane) : euclidean (field q) v = 0 := by rw [← gradient_model, hq]; rfl
    exact Prod.ext (by simpa [euclidean] using h0 (1, 0))
      (by simpa [euclidean] using h0 (0, 1))

end MixedHessianExample


theorem OMA.solution : type_of% @OMA.S_mo_208336.main := by
  constructor
  · intro E _ _ _ H _ I M _ _ _ g g' c c' hc' f X hgrad p hp hX
    exact MixedHessian.mixed_recovers_hessian g g' c c' hc' f X hgrad p hp hX
  · exact MixedHessianExample.witnessed_counterexample
