import OMAStatements.S_mo_179469
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Riemannian.Basic

open Manifold Bundle Filter Set MeasureTheory
open scoped Bundle ContDiff ENNReal Topology

/-!
# Disproof of MathOverflow 179469 (Focal points for the exponential map and Jacobi fields)

We construct Hamilton's cigar soliton `(M, g) = (ℝ², (dx² + dy²) / (1 + x² + y²))` as a smooth,
connected, second-countable, complete Riemannian `2`-manifold with its Levi-Civita connection `∇`.

1. **Metric completeness**: Along any `C¹` curve, `|d/dt ((1/2) log(1 + r²))| ≤ |γ'|_g`, so
   `|(1/2) log(1 + ‖y‖²) - (1/2) log(1 + ‖x‖²)| ≤ d_g(x, y)`. Thus every `d_g`-Cauchy sequence is
   Euclidean-bounded, hence Euclidean-Cauchy, hence convergent in `d_g` (as `d_g ≤ d_eucl`).
2. **Explicit focal point (and conjugate point)**: The curves `σ(u) = (0, sinh u)` and
   `γ(t) = (sinh t, 0)` are unit-speed geodesics meeting orthogonally at `(0, 0)`. Along `γ`, the
   vector field `E(t) = (0, cosh t)` is parallel, the Gauss curvature is `K(γ(t)) = 2 / cosh² t`,
   and the Pöschl–Teller field `J(t) = (1 - t tanh t) E(t)` satisfies `D²J/dt² + R(J, γ')γ' = 0`,
   `J(0) = σ'(0) ≠ 0`, `(DJ)(0) = 0`, and `J(t₀) = 0` at the root `t₀ ∈ (0, 2)` of
   `t₀ tanh t₀ = 1` (likewise `γ(t₀)` is conjugate to `γ(-t₀)` along `γ`).
3. **No closed geodesics**: Along every non-constant geodesic `γ`, the squared Euclidean radius
   `h(t) = ‖γ(t)‖²` satisfies `h''(t) = 2 (‖γ'‖² + 2 ⟪γ, γ'⟫²) / (1 + ‖γ‖²) > 0`, contradicting
   the second-derivative test at a global maximum of `h` over a period.
-/

noncomputable section

namespace P179469

open OMA.S_mo_179469

abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Euclidean coordinates and dot product on `E2 = ℝ²`. -/
def vec2 (a b : ℝ) : E2 := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![a, b]

lemma vec2_zero (a b : ℝ) : (vec2 a b) 0 = a := rfl
lemma vec2_one (a b : ℝ) : (vec2 a b) 1 = b := rfl

lemma e2_ext {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i; exact h0; exact h1

/-- Standard Euclidean dot product `u₀ v₀ + u₁ v₁` on `E2`. -/
def edot (u v : E2) : ℝ := u 0 * v 0 + u 1 * v 1

/-- Standard Euclidean squared norm `u₀² + u₁²` on `E2`. -/
def esq (u : E2) : ℝ := u 0 ^ 2 + u 1 ^ 2

lemma edot_eq_inner (u v : E2) : edot u v = @inner ℝ E2 _ u v := by
  simp [edot, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]

lemma esq_eq_norm_sq (u : E2) : esq u = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [esq, Fin.sum_univ_two]

lemma esq_nonneg (u : E2) : 0 ≤ esq u := add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma one_add_esq_pos (u : E2) : 0 < 1 + esq u := by linarith [esq_nonneg u]

lemma one_add_esq_ne_zero (u : E2) : 1 + esq u ≠ 0 := (one_add_esq_pos u).ne'

/-- Conformal weight `w(x) = (1 + x₀² + x₁²)⁻¹` of Hamilton's cigar soliton. -/
def cWeight (x : E2) : ℝ := (1 + esq x)⁻¹

lemma cWeight_pos (x : E2) : 0 < cWeight x := inv_pos.mpr (one_add_esq_pos x)

lemma smooth_coord (i : Fin 2) : ContDiff ℝ ∞ (fun x : E2 => x.ofLp i) :=
  (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).contDiff

lemma smooth_edot {f g : E2 → E2} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => edot (f x) (g x)) :=
  ((smooth_coord 0).comp hf).mul ((smooth_coord 0).comp hg) |>.add
    (((smooth_coord 1).comp hf).mul ((smooth_coord 1).comp hg))

lemma smooth_esq : ContDiff ℝ ∞ esq :=
  ((smooth_coord 0).pow 2).add ((smooth_coord 1).pow 2)

lemma smooth_cWeight : ContDiff ℝ ∞ cWeight :=
  (contDiff_const.add smooth_esq).inv fun x => one_add_esq_ne_zero x

lemma hasFDerivAt_edot {f g : E2 → E2} {f' g' : E2 →L[ℝ] E2} {x : E2}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => edot (f y) (g y))
      ((innerSL ℝ (f x)).comp g' + (innerSL ℝ (g x)).comp f') x := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h0 := (p0.hasFDerivAt.comp x hf).mul (p0.hasFDerivAt.comp x hg)
  have h1 := (p1.hasFDerivAt.comp x hf).mul (p1.hasFDerivAt.comp x hg)
  refine (h0.add h1).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  change (f x).ofLp 0 * (g' v).ofLp 0 + (g x).ofLp 0 * (f' v).ofLp 0 +
      ((f x).ofLp 1 * (g' v).ofLp 1 + (g x).ofLp 1 * (f' v).ofLp 1) =
    @inner ℝ E2 _ (f x) (g' v) + @inner ℝ E2 _ (g x) (f' v)
  rw [← edot_eq_inner, ← edot_eq_inner]
  dsimp [edot]; ring

lemma hasFDerivAt_esq (x : E2) :
    HasFDerivAt esq ((2 : ℝ) • (innerSL ℝ x : E2 →L[ℝ] ℝ)) x := by
  have heq : esq = fun y : E2 => edot y y := by funext y; dsimp [esq, edot]; ring
  rw [heq]
  refine (hasFDerivAt_edot (hasFDerivAt_id x) (hasFDerivAt_id x)).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  change @inner ℝ E2 _ x v + @inner ℝ E2 _ x v = 2 * @inner ℝ E2 _ x v
  ring

lemma hasFDerivAt_cWeight (x : E2) :
    HasFDerivAt cWeight ((-(2 * (cWeight x) ^ 2)) • (innerSL ℝ x : E2 →L[ℝ] ℝ)) x := by
  have h1 : HasFDerivAt (fun y : E2 => 1 + esq y)
      ((0 : E2 →L[ℝ] ℝ) + (2 : ℝ) • (innerSL ℝ x : E2 →L[ℝ] ℝ)) x :=
    (hasFDerivAt_const (1 : ℝ) x).add (hasFDerivAt_esq x)
  have h2 := (hasDerivAt_inv (one_add_esq_ne_zero x)).comp_hasFDerivAt x h1
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [cWeight, smul_apply, innerSL_apply_apply, smul_eq_mul, zero_add]
  field_simp [one_add_esq_ne_zero x]

/-! ### Section 1: Cigar manifold structure, Riemannian metric, and completeness -/

/-- Underlying type of Hamilton's cigar soliton (distinct from `E2` to carry the cigar metric). -/
def Cigar : Type := E2

def toCigar (x : E2) : Cigar := x
def ofCigar (x : Cigar) : E2 := x

instance : TopologicalSpace Cigar := inferInstanceAs (TopologicalSpace E2)
instance : T3Space Cigar := inferInstanceAs (T3Space E2)
instance : ConnectedSpace Cigar := inferInstanceAs (ConnectedSpace E2)
instance : SecondCountableTopology Cigar := inferInstanceAs (SecondCountableTopology E2)
instance : ChartedSpace E2 Cigar := inferInstanceAs (ChartedSpace E2 E2)
instance : IsManifold (𝓡 2) ∞ Cigar := inferInstanceAs (IsManifold (𝓡 2) ∞ E2)

lemma contMDiff_cigar_iff {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
    [ChartedSpace HM M] {f : M → Cigar} {k : ℕ∞ω} :
    ContMDiff IM (𝓡 2) k f ↔ ContMDiff IM 𝓘(ℝ, E2) k (ofCigar ∘ f) := Iff.rfl

lemma contMDiff_from_cigar_iff {f : Cigar → ℝ} :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f ↔ ContDiff ℝ ∞ (f ∘ toCigar) :=
  contMDiff_iff_contDiff

def ofTang {x : Cigar} (v : TangentSpace (𝓡 2) x) : E2 := v
def toTang (x : Cigar) (v : E2) : TangentSpace (𝓡 2) x := v

lemma cigar_tangent_triv (x y : Cigar) (v : TangentSpace (𝓡 2) y) :
    (trivializationAt E2 (TangentSpace (𝓡 2)) x ⟨y, v⟩).2 = ofTang v := by
  change (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) (ofCigar x) ⟨ofCigar y, ofTang v⟩).2 =
    ofTang v
  simp

/-- Smooth Riemannian metric `g_x(u, v) = (1 + ‖x‖²)⁻¹ ⟪u, v⟫` on `Cigar`. -/
def cigarMetricData :
    ContMDiffRiemannianMetric (𝓡 2) ∞ E2 (fun x : Cigar => TangentSpace (𝓡 2) x) where
  inner x := cWeight (ofCigar x) • (innerSL ℝ (E := E2) : E2 →L[ℝ] E2 →L[ℝ] ℝ)
  symm x v w := by
    let v' : E2 := v; let w' : E2 := w
    change cWeight (ofCigar x) * inner ℝ v' w' = cWeight (ofCigar x) * inner ℝ w' v'
    rw [real_inner_comm]
  pos x v hv := by
    let v' : E2 := v
    have hv' : v' ≠ 0 := hv
    change 0 < cWeight (ofCigar x) * inner ℝ v' v'
    exact mul_pos (cWeight_pos (ofCigar x)) (real_inner_self_pos.mpr hv')
  isVonNBounded x := by
    let r : ℝ := √(1 + esq (ofCigar x))
    have hset : {v : E2 | cWeight (ofCigar x) * inner ℝ v v < 1} =
        Metric.ball (0 : E2) r := by
      ext v
      simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right, real_inner_self_eq_norm_sq,
        cWeight]
      rw [inv_mul_lt_iff₀ (one_add_esq_pos (ofCigar x)), mul_one]
      constructor
      · intro h
        rw [← Real.sqrt_sq (norm_nonneg v)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) h
      · intro h
        have h' := mul_self_lt_mul_self (norm_nonneg v) h
        rwa [← sq, ← sq, Real.sq_sqrt (one_add_esq_pos (ofCigar x)).le] at h'
    change Bornology.IsVonNBounded ℝ {v : E2 | cWeight (ofCigar x) * @inner ℝ E2 _ v v < 1}
    rw [hset]
    exact NormedSpace.isVonNBounded_ball ℝ E2 r
  contMDiff := by
    intro x
    have h0 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2 →L[ℝ] ℝ) ∞
        (fun z : E2 => (trivializationAt (E2 →L[ℝ] E2 →L[ℝ] ℝ)
          (fun y : E2 => TangentSpace 𝓘(ℝ, E2) y →L[ℝ] TangentSpace 𝓘(ℝ, E2) y →L[ℝ] ℝ)
          (ofCigar x) ⟨z, (riemannianMetricVectorSpace E2).inner z⟩).2) (ofCigar x) :=
      (contMDiffAt_totalSpace.mp (((riemannianMetricVectorSpace E2).contMDiff.of_le le_top)
        (ofCigar x))).2
    have hcw : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ cWeight (ofCigar x) :=
      smooth_cWeight.contMDiff.contMDiffAt
    have hmul : ContMDiffAt (𝓡 2) 𝓘(ℝ, E2 →L[ℝ] E2 →L[ℝ] ℝ) ∞ _ x := hcw.smul h0
    refine contMDiffAt_totalSpace.mpr ⟨contMDiffAt_id, ?_⟩
    refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun z =>
      ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_)
    change ((trivializationAt (E2 →L[ℝ] E2 →L[ℝ] ℝ)
        (fun y : E2 => TangentSpace 𝓘(ℝ, E2) y →L[ℝ] TangentSpace 𝓘(ℝ, E2) y →L[ℝ] ℝ)
        (ofCigar x) ⟨ofCigar z,
          cWeight (ofCigar z) • (riemannianMetricVectorSpace E2).inner (ofCigar z)⟩).2 u) v =
      cWeight (ofCigar z) * ((trivializationAt (E2 →L[ℝ] E2 →L[ℝ] ℝ)
        (fun y : E2 => TangentSpace 𝓘(ℝ, E2) y →L[ℝ] TangentSpace 𝓘(ℝ, E2) y →L[ℝ] ℝ)
        (ofCigar x) ⟨ofCigar z, (riemannianMetricVectorSpace E2).inner (ofCigar z)⟩).2 u) v
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_eq_mul]

instance instCigarRiemannianBundle :
    RiemannianBundle (fun x : Cigar => TangentSpace (𝓡 2) x) :=
  ⟨cigarMetricData.toRiemannianMetric⟩

instance instCigarSmoothRiemannianBundle :
    IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : Cigar => TangentSpace (𝓡 2) x) :=
  ⟨cigarMetricData.inner, cigarMetricData.contMDiff, fun _ _ _ => rfl⟩

instance instCigarContRiemannianBundle :
    IsContinuousRiemannianBundle E2 (fun x : Cigar => TangentSpace (𝓡 2) x) :=
  ⟨cigarMetricData.inner, cigarMetricData.contMDiff.continuous, fun _ _ _ => rfl⟩

lemma cigar_inner (x : Cigar) (u v : TangentSpace (𝓡 2) x) :
    inner ℝ u v = cWeight (ofCigar x) * edot (ofTang u) (ofTang v) := by
  change cWeight (ofCigar x) * inner ℝ (ofTang u) (ofTang v) = _
  rw [edot_eq_inner]

lemma cigar_norm_eq (x : Cigar) (v : TangentSpace (𝓡 2) x) :
    ‖v‖ = ‖ofTang v‖ / √(1 + esq (ofCigar x)) := by
  have h1 : ‖v‖ = √(inner ℝ v v) := norm_eq_sqrt_real_inner v
  rw [h1, cigar_inner, edot_eq_inner, real_inner_self_eq_norm_sq, cWeight, inv_mul_eq_div,
      Real.sqrt_div' _ (one_add_esq_pos _).le, Real.sqrt_sq (norm_nonneg (ofTang v))]

lemma cigar_norm_le_euclid (x : Cigar) (v : TangentSpace (𝓡 2) x) :
    ‖v‖ ≤ ‖ofTang v‖ := by
  rw [cigar_norm_eq]
  refine div_le_self (norm_nonneg _) ?_
  exact Real.one_le_sqrt.mpr (by linarith [esq_nonneg (ofCigar x)])

/-- Straight-line path gives `riemannianEDist (𝓡 2) x y ≤ edist (ofCigar x) (ofCigar y)`. -/
lemma curveVelocity_cigar_aux (γ : ℝ → Cigar) (t : ℝ) :
    ofTang (mfderiv 𝓘(ℝ) (𝓡 2) γ t (1 : ℝ)) = deriv (ofCigar ∘ γ) t := by
  have h : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (ofCigar ∘ γ) t : ℝ →L[ℝ] E2) =
      fderiv ℝ (ofCigar ∘ γ) t := mfderiv_eq_fderiv
  exact congrArg (fun L : ℝ →L[ℝ] E2 => L 1) h

lemma uniqueMDiffWithinAt_Icc_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
  uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc zero_lt_one t ht)

lemma cigar_edist_le_euclid (x y : Cigar) :
    riemannianEDist (𝓡 2) x y ≤ ENNReal.ofReal ‖ofCigar y - ofCigar x‖ := by
  let γ : ℝ → Cigar := fun t => toCigar ((1 - t) • ofCigar x + t • ofCigar y)
  have hγ_diff : ContDiff ℝ ∞ (ofCigar ∘ γ) :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  have hγ0 : γ 0 = x := by
    change (1 - (0 : ℝ)) • ofCigar x + (0 : ℝ) • ofCigar y = ofCigar x; simp
  have hγ1 : γ 1 = y := by
    change (1 - (1 : ℝ)) • ofCigar x + (1 : ℝ) • ofCigar y = ofCigar y; simp
  have hγsm : ContMDiff 𝓘(ℝ) (𝓡 2) 1 γ :=
    contMDiff_iff_contDiff.mpr (hγ_diff.of_le (by simp))
  have hle : riemannianEDist (𝓡 2) x y ≤ pathELength (𝓡 2) γ 0 1 :=
    riemannianEDist_le_pathELength hγsm.contMDiffOn hγ0 hγ1 zero_le_one
  refine hle.trans ?_
  have hbound : ∀ t : ℝ,
      ‖(mfderiv 𝓘(ℝ) (𝓡 2) γ t 1 : TangentSpace (𝓡 2) (γ t))‖ₑ ≤
        ENNReal.ofReal ‖ofCigar y - ofCigar x‖ := fun t => by
    have hd : HasDerivAt (ofCigar ∘ γ) (ofCigar y - ofCigar x) t :=
      ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const (ofCigar x)).add
        ((hasDerivAt_id t).smul_const (ofCigar y))).congr_deriv (by
          simp only [zero_sub, neg_smul, one_smul]; abel)
    have hmf : ofTang (mfderiv 𝓘(ℝ) (𝓡 2) γ t 1) = ofCigar y - ofCigar x := by
      rw [← hd.deriv]; exact curveVelocity_cigar_aux γ t
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      ((cigar_norm_le_euclid (γ t) _).trans (le_of_eq (congrArg norm hmf)))
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  rw [← restrict_Ioo_eq_restrict_Icc]
  refine le_trans (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_) (by
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one])
  have hmd : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ := contMDiff_iff_contDiff.mpr hγ_diff
  have heq : mfderivWithin 𝓘(ℝ) (𝓡 2) γ (Icc 0 1) t = mfderiv 𝓘(ℝ) (𝓡 2) γ t :=
    mfderivWithin_eq_mfderiv (uniqueMDiffWithinAt_Icc_of_mem ⟨ht.1.le, ht.2.le⟩)
      (hmd.mdifferentiableAt (by simp))
  rw [heq]; exact hbound t

lemma cigar_edist_ne_top (x y : Cigar) : riemannianEDist (𝓡 2) x y ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cigar_edist_le_euclid x y)

/-- The canonical Riemannian `EMetricSpace` promoted to `MetricSpace` on `Cigar`. -/
instance instCigarMetricSpace : MetricSpace Cigar :=
  (EMetricSpace.ofRiemannianMetric (𝓡 2) Cigar).toMetricSpace cigar_edist_ne_top

lemma cigar_edist_eq (x y : Cigar) : edist x y = riemannianEDist (𝓡 2) x y := rfl

instance instCigarIsRiemannian : IsRiemannianManifold (𝓡 2) Cigar :=
  ⟨cigar_edist_eq⟩

/-- Logarithmic radial function `ρ(x) = (1/2) log(1 + ‖x‖²)` is `1`-Lipschitz for `d_g`. -/
def logRad (x : E2) : ℝ := (1 / 2 : ℝ) * Real.log (1 + esq x)

lemma logRad_sub_le_edist (x y : Cigar) :
    ENNReal.ofReal (logRad (ofCigar y) - logRad (ofCigar x)) ≤ edist x y := by
  rw [cigar_edist_eq]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  obtain ⟨γ, hγ0, hγ1, hγc1, hlen⟩ := exists_lt_of_riemannianEDist_lt hr
  refine le_trans ?_ hlen.le
  have hγdiff : ContDiffOn ℝ 1 (ofCigar ∘ γ) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp hγc1
  let φ : ℝ → ℝ := logRad ∘ ofCigar ∘ γ
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt φ (cWeight (ofCigar (γ t)) *
        @inner ℝ E2 _ (ofCigar (γ t)) (deriv (ofCigar ∘ γ) t)) t := by
    intro t ht
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hda : DifferentiableAt ℝ (ofCigar ∘ γ) t :=
      (hγdiff.differentiableOn one_ne_zero).differentiableAt hnhds
    have hg : HasDerivAt (ofCigar ∘ γ) (deriv (ofCigar ∘ γ) t) t := hda.hasDerivAt
    have h1 : HasDerivAt (fun s => 1 + esq (ofCigar (γ s)))
        (2 * @inner ℝ E2 _ (ofCigar (γ t)) (deriv (ofCigar ∘ γ) t)) t := by
      have hf : HasDerivAt (fun s => esq (ofCigar (γ s)))
          (2 * @inner ℝ E2 _ (ofCigar (γ t)) (deriv (ofCigar ∘ γ) t)) t :=
        ((hasFDerivAt_esq (ofCigar (γ t))).comp_hasDerivAt t hg).congr_deriv rfl
      exact ((hasDerivAt_const t (1 : ℝ)).add hf).congr_deriv (zero_add _)
    exact ((h1.log (one_add_esq_ne_zero _)).const_mul (1 / 2 : ℝ)).congr_deriv (by
      simp only [cWeight]; field_simp [one_add_esq_ne_zero (ofCigar (γ t))])
  have hφcont : ContinuousOn φ (Icc 0 1) :=
    ((contDiff_const.mul ((contDiff_const.add smooth_esq).log
      fun z => one_add_esq_ne_zero z)).continuous).comp_continuousOn hγdiff.continuousOn
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1,
      cWeight (ofCigar (γ t)) * @inner ℝ E2 _ (ofCigar (γ t)) (deriv (ofCigar ∘ γ) t) ≤
        ‖(mfderivWithin 𝓘(ℝ) (𝓡 2) γ (Icc 0 1) t 1 :
          TangentSpace (𝓡 2) (γ t))‖ := by
    intro t ht
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hda : DifferentiableAt ℝ (ofCigar ∘ γ) t :=
      (hγdiff.differentiableOn one_ne_zero).differentiableAt hnhds
    have hmda : MDifferentiableAt 𝓘(ℝ) (𝓡 2) γ t := hda.mdifferentiableAt
    have hmf : ofTang (mfderivWithin 𝓘(ℝ) (𝓡 2) γ (Icc 0 1) t 1) = deriv (ofCigar ∘ γ) t := by
      rw [mfderivWithin_eq_mfderiv
        (uniqueMDiffWithinAt_Icc_of_mem ⟨ht.1.le, ht.2.le⟩) hmda]
      exact curveVelocity_cigar_aux γ t
    rw [cigar_norm_eq, hmf]
    have hcs : @inner ℝ E2 _ (ofCigar (γ t)) (deriv (ofCigar ∘ γ) t) ≤
        ‖ofCigar (γ t)‖ * ‖deriv (ofCigar ∘ γ) t‖ := real_inner_le_norm _ _
    have hpos : 0 < 1 + esq (ofCigar (γ t)) := one_add_esq_pos _
    have hrle : ‖ofCigar (γ t)‖ ≤ √(1 + esq (ofCigar (γ t))) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← esq_eq_norm_sq]
      exact Real.sqrt_le_sqrt (by linarith [esq_nonneg (ofCigar (γ t))])
    calc cWeight (ofCigar (γ t)) * @inner ℝ E2 _ (ofCigar (γ t)) (deriv (ofCigar ∘ γ) t)
        ≤ (1 + esq (ofCigar (γ t)))⁻¹ * (‖ofCigar (γ t)‖ * ‖deriv (ofCigar ∘ γ) t‖) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hpos.le)
      _ ≤ (1 + esq (ofCigar (γ t)))⁻¹ *
          (√(1 + esq (ofCigar (γ t))) * ‖deriv (ofCigar ∘ γ) t‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hrle (norm_nonneg _)) (inv_nonneg.mpr hpos.le)
      _ = ‖deriv (ofCigar ∘ γ) t‖ / √(1 + esq (ofCigar (γ t))) := by
          have hsq : √(1 + esq (ofCigar (γ t))) ^ 2 = 1 + esq (ofCigar (γ t)) :=
            Real.sq_sqrt hpos.le
          have hsp : 0 < √(1 + esq (ofCigar (γ t))) := Real.sqrt_pos.mpr hpos
          field_simp [hpos.ne', hsp.ne']
          rw [hsq]
  have hcont_norm : ContinuousOn
      (fun t => ‖(mfderivWithin 𝓘(ℝ) (𝓡 2) γ (Icc 0 1) t 1 : TangentSpace (𝓡 2) (γ t))‖)
      (Icc 0 1) := by
    have hcd : ContinuousOn (fun t => derivWithin (ofCigar ∘ γ) (Icc 0 1) t) (Icc 0 1) := by
      have hfd := hγdiff.continuousOn_fderivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
      exact (ContinuousLinearMap.apply ℝ E2 (1 : ℝ)).continuous.comp_continuousOn hfd
    have heq : EqOn
        (fun t => ‖(mfderivWithin 𝓘(ℝ) (𝓡 2) γ (Icc 0 1) t 1 : TangentSpace (𝓡 2) (γ t))‖)
        (fun t => ‖derivWithin (ofCigar ∘ γ) (Icc 0 1) t‖ / √(1 + esq (ofCigar (γ t))))
        (Icc 0 1) := fun t ht => by
      dsimp only; rw [cigar_norm_eq]
      have hm : (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (ofCigar ∘ γ) (Icc 0 1) t : ℝ →L[ℝ] E2) =
          fderivWithin ℝ (ofCigar ∘ γ) (Icc 0 1) t :=
        mfderivWithin_eq_fderivWithin
      rw [show ofTang (mfderivWithin 𝓘(ℝ) (𝓡 2) γ (Icc 0 1) t 1) =
        derivWithin (ofCigar ∘ γ) (Icc 0 1) t from congrArg (fun L : ℝ →L[ℝ] E2 => L 1) hm]
    refine ContinuousOn.congr ?_ heq
    exact hcd.norm.div
      ((Real.continuous_sqrt.comp (continuous_const.add smooth_esq.continuous)).comp_continuousOn
        hγdiff.continuousOn)
      fun t _ => (Real.sqrt_pos.mpr (one_add_esq_pos _)).ne'
  have hint_fn : IntervalIntegrable
      (fun t => ‖(mfderivWithin 𝓘(ℝ) (𝓡 2) γ (Icc 0 1) t 1 : TangentSpace (𝓡 2) (γ t))‖)
      volume 0 1 :=
    hcont_norm.intervalIntegrable_of_Icc zero_le_one
  have hint_d : IntervalIntegrable
      (fun t => cWeight (ofCigar (γ t)) *
        @inner ℝ E2 _ (ofCigar (γ t)) (deriv (ofCigar ∘ γ) t)) volume 0 1 := by
    have hcd : ContinuousOn (fun t => cWeight (ofCigar (γ t)) *
        @inner ℝ E2 _ (ofCigar (γ t)) (derivWithin (ofCigar ∘ γ) (Icc 0 1) t)) (Icc 0 1) := by
      have hfd := hγdiff.continuousOn_fderivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
      have hdw := (ContinuousLinearMap.apply ℝ E2 (1 : ℝ)).continuous.comp_continuousOn hfd
      exact (smooth_cWeight.continuous.comp_continuousOn hγdiff.continuousOn).mul
        (continuous_inner.comp_continuousOn (hγdiff.continuousOn.prodMk hdw))
    refine (intervalIntegrable_congr_ae ?_).mp
      (hcd.intervalIntegrable_of_Icc zero_le_one)
    have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton _)
    filter_upwards [ae_restrict_of_ae hne1, self_mem_ae_restrict measurableSet_uIoc] with t h1 ht
    rw [uIoc_of_le zero_le_one] at ht
    have hioo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 h1⟩
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hioo.1 hioo.2)]
  have hftc : ∫ t in (0 : ℝ)..1,
      cWeight (ofCigar (γ t)) * @inner ℝ E2 _ (ofCigar (γ t)) (deriv (ofCigar ∘ γ) t) =
      φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hφcont hderiv hint_d
  have hmono : φ 1 - φ 0 ≤
      ∫ t in (0 : ℝ)..1,
        ‖(mfderivWithin 𝓘(ℝ) (𝓡 2) γ (Icc 0 1) t 1 :
          TangentSpace (𝓡 2) (γ t))‖ := by
    rw [← hftc]
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one hint_d hint_fn ?_
    have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 :=
      compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (0 : ℝ))
    have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 :=
      compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (1 : ℝ))
    have hne01 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 ∧ t ≠ 1 := hne0.and hne1
    filter_upwards [ae_restrict_of_ae hne01, self_mem_ae_restrict measurableSet_Icc] with t hne ht
    exact hbound t ⟨lt_of_le_of_ne ht.1 hne.1.symm, lt_of_le_of_ne ht.2 hne.2⟩
  have hlint : ENNReal.ofReal
      (∫ t in (0 : ℝ)..1,
        ‖(mfderivWithin 𝓘(ℝ) (𝓡 2) γ (Icc 0 1) t 1 : TangentSpace (𝓡 2) (γ t))‖) =
      pathELength (𝓡 2) γ 0 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal
          (hint_fn.1.mono_set Ioo_subset_Ioc_self)
          (Eventually.of_forall fun _ => norm_nonneg _),
        pathELength_eq_lintegral_mfderivWithin_Icc, ← restrict_Ioo_eq_restrict_Icc]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t _ => by rw [ofReal_norm]
  have hφ01 : φ 1 - φ 0 = logRad (ofCigar y) - logRad (ofCigar x) := by
    change logRad (ofCigar (γ 1)) - logRad (ofCigar (γ 0)) = _; rw [hγ0, hγ1]
  rw [← hlint, ← hφ01]
  exact ENNReal.ofReal_le_ofReal hmono

/-- Lower bound on `d_g` on a Euclidean ball `{z | ‖z‖ ≤ R}`. -/
lemma euclid_le_cigar_dist_of_bound {x y : Cigar} {R : ℝ} (_hR : 0 ≤ R)
    (hx : ‖ofCigar x‖ ≤ R) (_hy : ‖ofCigar y‖ ≤ R) :
    min (‖ofCigar y - ofCigar x‖) 1 / √(1 + (R + 1) ^ 2) ≤ dist x y := by
  let S : ℝ := √(1 + (R + 1) ^ 2)
  have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
  rw [dist_edist]
  have hle : ENNReal.ofReal (min (‖ofCigar y - ofCigar x‖) 1 / S) ≤
      riemannianEDist (𝓡 2) x y := by
    refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
    obtain ⟨γ, hγ0, hγ1, hγc1, hlen⟩ := exists_lt_of_riemannianEDist_lt hr
    refine le_trans ?_ hlen.le
    have hγdiff : ContDiffOn ℝ 1 (ofCigar ∘ γ) (Icc 0 1) :=
      contMDiffOn_iff_contDiffOn.mp hγc1
    -- Either `γ` stays inside `‖z‖ ≤ R + 1`, or it first hits `‖z‖ = R + 1`.
    let g : ℝ → E2 := ofCigar ∘ γ
    have hcont : ContinuousOn g (Icc 0 1) := hγdiff.continuousOn
    have hsub : ∃ t₁ ∈ Icc (0 : ℝ) 1,
        min ‖ofCigar y - ofCigar x‖ 1 ≤ ‖g t₁ - g 0‖ ∧
        ∀ t ∈ Icc 0 t₁, ‖g t‖ ≤ R + 1 := by
      by_cases hall : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t‖ ≤ R + 1
      · refine ⟨1, right_mem_Icc.mpr zero_le_one, ?_, hall⟩
        have hg01 : g 1 - g 0 = ofCigar y - ofCigar x := by
          change ofCigar (γ 1) - ofCigar (γ 0) = _; rw [hγ0, hγ1]
        rw [hg01]; exact min_le_left _ _
      · push Not at hall
        let A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | R + 1 ≤ ‖g t‖}
        obtain ⟨t₀, ht₀I, ht₀gt⟩ := hall
        have hAne : A.Nonempty := ⟨t₀, ht₀I, ht₀gt.le⟩
        have hAbdd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
        have hAclosed : IsClosed A := by
          refine isSeqClosed_iff_isClosed.mp fun seq lim hseq hlim => ?_
          have hI : lim ∈ Icc (0 : ℝ) 1 :=
            isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun k => (hseq k).1)
          have htg : Tendsto (fun k => ‖g (seq k)‖) atTop (𝓝 ‖g lim‖) :=
            ((hcont lim hI).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hlim
                (Eventually.of_forall fun k => (hseq k).1))).norm
          exact ⟨hI, ge_of_tendsto htg (Eventually.of_forall fun k => (hseq k).2)⟩
        let t₁ := sInf A
        have ht₁A : t₁ ∈ A := hAclosed.csInf_mem hAne hAbdd
        have hg0 : ‖g 0‖ ≤ R := by change ‖ofCigar (γ 0)‖ ≤ R; rwa [hγ0]
        refine ⟨t₁, ht₁A.1, ?_, ?_⟩
        · have htri : ‖g t₁‖ ≤ ‖g t₁ - g 0‖ + ‖g 0‖ := by simpa using norm_add_le (g t₁ - g 0) (g 0)
          exact (min_le_right _ _).trans (by linarith [ht₁A.2])
        · intro t ht
          by_contra hgt
          have hlt : R + 1 < ‖g t‖ := lt_of_not_ge hgt
          have htA : t ∈ A := ⟨⟨ht.1, ht.2.trans ht₁A.1.2⟩, hlt.le⟩
          have heq : t = t₁ := le_antisymm ht.2 (csInf_le hAbdd htA)
          have hivt : R + 1 ∈ (fun s => ‖g s‖) '' Icc 0 t :=
            intermediate_value_Icc ht.1 (hcont.mono (Icc_subset_Icc_right htA.1.2)).norm
              ⟨by linarith, hlt.le⟩
          rcases hivt with ⟨s, hsI, hseq⟩
          have hst : s < t := lt_of_le_of_ne hsI.2 fun hs => by rw [hs] at hseq; linarith
          have hge : t₁ ≤ s := csInf_le hAbdd ⟨⟨hsI.1, hsI.2.trans htA.1.2⟩, hseq.ge⟩
          linarith
    rcases hsub with ⟨t₁, ht₁I, hdist1, hball⟩
    by_cases ht₁0 : t₁ = 0
    · subst ht₁0
      rw [sub_self, norm_zero] at hdist1
      have hm0 : min ‖ofCigar y - ofCigar x‖ 1 ≤ 0 := hdist1
      rw [ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hm0 hS.le)]
      exact bot_le
    · have heucl : ENNReal.ofReal ‖g t₁ - g 0‖ ≤
          ∫⁻ t in Ioo 0 t₁, ‖deriv g t‖ₑ := by
        have hcd : ContinuousOn (fun t => derivWithin g (Icc 0 1) t) (Icc 0 1) :=
          (ContinuousLinearMap.apply ℝ E2 (1 : ℝ)).continuous.comp_continuousOn
            (hγdiff.continuousOn_fderivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
        have hint : IntervalIntegrable (deriv g) volume 0 t₁ := by
          refine (intervalIntegrable_congr_ae ?_).mp
            ((hcd.mono (Icc_subset_Icc_right ht₁I.2)).intervalIntegrable_of_Icc ht₁I.1)
          have hne : ∀ᵐ t : ℝ ∂volume, t ≠ t₁ :=
            compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton _)
          filter_upwards [ae_restrict_of_ae hne,
            self_mem_ae_restrict measurableSet_uIoc] with t hne' ht
          rw [uIoc_of_le ht₁I.1] at ht
          exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1
            (lt_of_lt_of_le (lt_of_le_of_ne ht.2 hne') ht₁I.2))
        have hftc : ∫ t in (0 : ℝ)..t₁, deriv g t = g t₁ - g 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁I.1
            (hcont.mono (Icc_subset_Icc_right ht₁I.2))
            (fun t ht => ((hγdiff.differentiableOn one_ne_zero).differentiableAt
              (Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 ht₁I.2))).hasDerivAt)
            hint
        have hnm : ‖g t₁ - g 0‖ ≤ ∫ t in (0 : ℝ)..t₁, ‖deriv g t‖ := by
          rw [← hftc]; exact intervalIntegral.norm_integral_le_integral_norm ht₁I.1
        refine (ENNReal.ofReal_le_ofReal hnm).trans (le_of_eq ?_)
        rw [intervalIntegral.integral_of_le ht₁I.1, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ofReal_integral_eq_lintegral_ofReal (hint.norm.1.mono_set Ioo_subset_Ioc_self)
              (Eventually.of_forall fun _ => norm_nonneg _)]
        exact setLIntegral_congr_fun measurableSet_Ioo fun t _ => by rw [ofReal_norm]
      have hpt : ∫⁻ t in Ioo 0 t₁, ‖deriv g t‖ₑ ≤
          ENNReal.ofReal S * pathELength (𝓡 2) γ 0 1 := by
        rw [pathELength_eq_lintegral_mfderivWithin_Icc,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine le_trans (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_)
          (lintegral_mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht₁I.2)))
        have hda : DifferentiableAt ℝ g t :=
          (hγdiff.differentiableOn one_ne_zero).differentiableAt
            (Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 ht₁I.2))
        have hmda : MDifferentiableAt 𝓘(ℝ) (𝓡 2) γ t := hda.mdifferentiableAt
        have hmf : ofTang (mfderivWithin 𝓘(ℝ) (𝓡 2) γ (Icc 0 1) t 1) = deriv g t := by
          rw [mfderivWithin_eq_mfderiv
            (uniqueMDiffWithinAt_Icc_of_mem ⟨ht.1.le, (ht.2.trans_le ht₁I.2).le⟩) hmda]
          exact curveVelocity_cigar_aux γ t
        have hSge : √(1 + esq (g t)) ≤ S := by
          refine Real.sqrt_le_sqrt ?_
          rw [esq_eq_norm_sq]
          nlinarith [hball t ⟨ht.1.le, ht.2.le⟩, norm_nonneg (g t)]
        have hreal : ‖deriv g t‖ ≤
            S * ‖(mfderivWithin 𝓘(ℝ) (𝓡 2) γ (Icc 0 1) t 1 : TangentSpace (𝓡 2) (γ t))‖ := by
          rw [cigar_norm_eq, hmf, mul_div_assoc']
          have hsp : 0 < √(1 + esq (ofCigar (γ t))) := Real.sqrt_pos.mpr (one_add_esq_pos _)
          rw [mul_comm S]
          exact (le_div_iff₀ hsp).mpr (mul_le_mul_of_nonneg_left hSge (norm_nonneg _))
        calc ‖deriv g t‖ₑ = ENNReal.ofReal ‖deriv g t‖ := (by rw [ofReal_norm])
          _ ≤ ENNReal.ofReal (S * ‖(mfderivWithin 𝓘(ℝ) (𝓡 2) γ (Icc 0 1) t 1 :
                TangentSpace (𝓡 2) (γ t))‖) := ENNReal.ofReal_le_ofReal hreal
          _ = ENNReal.ofReal S * ‖(mfderivWithin 𝓘(ℝ) (𝓡 2) γ (Icc 0 1) t 1 :
                TangentSpace (𝓡 2) (γ t))‖ₑ := by rw [ENNReal.ofReal_mul hS.le, ofReal_norm]
      have hcomb : ENNReal.ofReal (min ‖ofCigar y - ofCigar x‖ 1) ≤
          ENNReal.ofReal S * pathELength (𝓡 2) γ 0 1 :=
        (ENNReal.ofReal_le_ofReal hdist1).trans (heucl.trans hpt)
      rw [ENNReal.ofReal_div_of_pos hS, ENNReal.div_le_iff_le_mul
        (Or.inl (ENNReal.ofReal_pos.mpr hS).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hcomb
  rw [← cigar_edist_eq] at hle
  have hfin := ENNReal.toReal_mono (edist_ne_top x y) hle
  rwa [ENNReal.toReal_ofReal (div_nonneg (le_min (norm_nonneg _) zero_le_one) hS.le)] at hfin

instance instCigarComplete : CompleteSpace Cigar := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  rcases cauchySeq_bdd hu with ⟨C, hC⟩
  have hlog : ∀ n, logRad (ofCigar (u n)) ≤ logRad (ofCigar (u 0)) + max C 0 := fun n => by
    have h1 := logRad_sub_le_edist (u 0) (u n)
    have h2 : dist (u 0) (u n) ≤ max C 0 := (hC.2 0 n).le.trans (le_max_left _ _)
    by_cases hsub : 0 ≤ logRad (ofCigar (u n)) - logRad (ofCigar (u 0))
    · have h3 : logRad (ofCigar (u n)) - logRad (ofCigar (u 0)) ≤ dist (u 0) (u n) := by
        rw [dist_edist]
        simpa [ENNReal.toReal_ofReal hsub] using ENNReal.toReal_mono (edist_ne_top _ _) h1
      linarith
    · have : logRad (ofCigar (u n)) ≤ logRad (ofCigar (u 0)) := by linarith
      linarith [le_max_right C 0]
  let M : ℝ := logRad (ofCigar (u 0)) + max C 0
  let R : ℝ := √(Real.exp (2 * M))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hbdd : ∀ n, ‖ofCigar (u n)‖ ≤ R := fun n => by
    have hl : Real.log (1 + esq (ofCigar (u n))) ≤ 2 * M := by
      have := hlog n; dsimp [M, logRad] at this ⊢; linarith
    have he : 1 + esq (ofCigar (u n)) ≤ Real.exp (2 * M) := by
      rw [← Real.exp_log (one_add_esq_pos (ofCigar (u n)))]
      exact Real.exp_le_exp.mpr hl
    rw [← Real.sqrt_sq (norm_nonneg _), ← esq_eq_norm_sq]
    have h01 : esq (ofCigar (u n)) ≤ 1 + esq (ofCigar (u n)) := by linarith
    exact Real.sqrt_le_sqrt (h01.trans he)
  let S : ℝ := √(1 + (R + 1) ^ 2)
  have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have heucl_cauchy : CauchySeq (fun n => ofCigar (u n)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    let δ : ℝ := min ε 1 / (2 * S)
    have hδ : 0 < δ := div_pos (lt_min hε zero_lt_one) (by positivity)
    obtain ⟨N, hN⟩ := hu δ hδ
    refine ⟨N, fun m hm n hn => ?_⟩
    have hlb := euclid_le_cigar_dist_of_bound hR (hbdd n) (hbdd m)
    have hub : dist (u n) (u m) < δ := hN n hn m hm
    have hlt : min ‖ofCigar (u m) - ofCigar (u n)‖ 1 < min ε 1 := by
      have h1 : min ‖ofCigar (u m) - ofCigar (u n)‖ 1 / S < min ε 1 / (2 * S) :=
        lt_of_le_of_lt hlb hub
      rw [div_lt_iff₀ hS] at h1
      have h2 : min ε 1 / (2 * S) * S = min ε 1 / 2 := by field_simp [hS.ne']
      rw [h2] at h1
      linarith [lt_min hε zero_lt_one]
    have hnot1 : ‖ofCigar (u m) - ofCigar (u n)‖ < 1 := by
      by_contra hge
      rw [min_eq_right (not_lt.mp hge)] at hlt
      exact not_lt_of_ge (min_le_right ε 1) hlt
    rw [min_eq_left hnot1.le] at hlt
    rw [dist_eq_norm]
    exact lt_of_lt_of_le hlt (min_le_left ε 1)
  obtain ⟨z, hz⟩ := CompleteSpace.complete heucl_cauchy
  refine ⟨toCigar z, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hz) ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hle : dist (u n) (toCigar z) ≤ ‖z - ofCigar (u n)‖ := by
    rw [dist_edist, cigar_edist_eq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (cigar_edist_le_euclid (u n) (toCigar z))).trans
      (le_of_eq (ENNReal.toReal_ofReal (norm_nonneg (z - ofCigar (u n)))))
  have hlt : ‖ofCigar (u n) - z‖ < ε := by simpa [dist_eq_norm] using hN n hn
  rw [norm_sub_rev] at hle
  exact lt_of_le_of_lt hle hlt

/-! ### Section 2: Levi-Civita connection and covariant derivative along curves -/

/-- Christoffel bilinear term `Γ_x(u, v) = -(1 + ‖x‖²)⁻¹ (⟪x, u⟫ v + ⟪x, v⟫ u - ⟪u, v⟫ x)` for
`g = e^{2φ}(dx² + dy²)` with `φ(x) = -(1/2) log(1 + ‖x‖²)`. -/
def gammaTerm (x u v : E2) : E2 :=
  (-cWeight x) • (edot x u • v + edot x v • u - edot u v • x)

lemma smooth_edot_gen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : F → E2} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => edot (f x) (g x)) :=
  ((smooth_coord 0).comp hf).mul ((smooth_coord 0).comp hg) |>.add
    (((smooth_coord 1).comp hf).mul ((smooth_coord 1).comp hg))

lemma smooth_gammaTerm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f u v : F → E2} (hf : ContDiff ℝ ∞ f)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x => gammaTerm (f x) (u x) (v x)) :=
  (smooth_cWeight.comp hf).neg.smul
    ((((smooth_edot_gen hf hu).smul hv).add ((smooth_edot_gen hf hv).smul hu)).sub
      ((smooth_edot_gen hu hv).smul hf))

lemma gammaTerm_symm (x u v : E2) : gammaTerm x u v = gammaTerm x v u := by
  dsimp [gammaTerm]
  have h : edot u v = edot v u := by dsimp [edot]; ring
  rw [h, add_comm (edot x u • v)]

lemma gammaTerm_add_left (x u₁ u₂ v : E2) :
    gammaTerm x (u₁ + u₂) v = gammaTerm x u₁ v + gammaTerm x u₂ v := by
  apply e2_ext <;> simp [gammaTerm, edot] <;> ring

lemma gammaTerm_add_right (x u v₁ v₂ : E2) :
    gammaTerm x u (v₁ + v₂) = gammaTerm x u v₁ + gammaTerm x u v₂ := by
  apply e2_ext <;> simp [gammaTerm, edot] <;> ring

lemma gammaTerm_smul_left (x : E2) (a : ℝ) (u v : E2) :
    gammaTerm x (a • u) v = a • gammaTerm x u v := by
  apply e2_ext <;> simp [gammaTerm, edot] <;> ring

lemma gammaTerm_smul_right (x : E2) (a : ℝ) (u v : E2) :
    gammaTerm x u (a • v) = a • gammaTerm x u v := by
  apply e2_ext <;> simp [gammaTerm, edot] <;> ring

lemma gammaTerm_coord (x u v : E2) (i : Fin 2) :
    (gammaTerm x u v).ofLp i =
      -cWeight x * (edot x u * v.ofLp i + edot x v * u.ofLp i - edot u v * x.ofLp i) := by
  simp [gammaTerm]

lemma gammaTerm_metric (x u v z : E2) :
    cWeight x * (edot (gammaTerm x u v) z + edot v (gammaTerm x u z)) =
      -(2 * (cWeight x) ^ 2 * edot x u) * edot v z := by
  simp only [edot, gammaTerm_coord]
  ring

/-- Helper translating `IsSmoothVectorField 2 X` on `Cigar` to `ContDiff ℝ ∞`. -/
lemma isSmoothVF_iff (X : (x : Cigar) → TangentSpace (𝓡 2) x) :
    IsSmoothVectorField 2 X ↔ ContDiff ℝ ∞ (fun x : E2 => ofTang (X (toCigar x))) := by
  constructor
  · intro h
    have h2 : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun x : Cigar => toCigar (ofTang (X x))) := fun x =>
      ((contMDiffAt_totalSpace.mp (h x)).2).congr_of_eventuallyEq
        (Eventually.of_forall fun y => (cigar_tangent_triv x y (X y)).symm)
    exact contMDiff_iff_contDiff.mp h2
  · intro h x
    have h2 : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun y : Cigar => toCigar (ofTang (X y))) :=
      contMDiff_iff_contDiff.mpr h
    exact contMDiffAt_totalSpace.mpr ⟨contMDiffAt_id,
      h2.contMDiffAt.congr_of_eventuallyEq
        (Eventually.of_forall fun y => cigar_tangent_triv x y (X y))⟩

lemma dirDeriv_cigar (X : (x : Cigar) → TangentSpace (𝓡 2) x) (f : Cigar → ℝ)
    (_hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f) (x : Cigar) :
    dirDeriv 2 X f x = fderiv ℝ (f ∘ toCigar) (ofCigar x) (ofTang (X x)) := by
  have h : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (f ∘ toCigar) (ofCigar x) : E2 →L[ℝ] ℝ) =
      fderiv ℝ (f ∘ toCigar) (ofCigar x) := mfderiv_eq_fderiv
  exact congrArg (fun L : E2 →L[ℝ] ℝ => L (ofTang (X x))) h

/-- The Levi-Civita connection of Hamilton's cigar soliton. -/
def cigarConn (X Y : (x : Cigar) → TangentSpace (𝓡 2) x) (x : Cigar) :
    TangentSpace (𝓡 2) x :=
  toTang x (fderiv ℝ (fun y : E2 => ofTang (Y (toCigar y))) (ofCigar x) (ofTang (X x)) +
    gammaTerm (ofCigar x) (ofTang (X x)) (ofTang (Y x)))

lemma cigarConn_isLeviCivita : IsLeviCivitaConnection 2 cigarConn := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y hX hY
    rw [isSmoothVF_iff] at hX hY ⊢
    have hfd : ContDiff ℝ ∞ (fun x : E2 =>
        fderiv ℝ (fun y : E2 => (Y (toCigar y) : E2)) x (X (toCigar x) : E2)) :=
      (hY.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply hX
    exact hfd.add (smooth_gammaTerm contDiff_id hX hY)
  · intro X₁ X₂ Y _ _ _
    funext x
    let yF : E2 → E2 := fun y => ofTang (Y (toCigar y))
    change toTang x (fderiv ℝ yF (ofCigar x) (ofTang (X₁ x) + ofTang (X₂ x)) +
      gammaTerm (ofCigar x) (ofTang (X₁ x) + ofTang (X₂ x)) (ofTang (Y x))) = _
    rw [map_add, gammaTerm_add_left, add_add_add_comm]; rfl
  · intro f X Y _ _ _
    funext x
    let yF : E2 → E2 := fun y => ofTang (Y (toCigar y))
    change toTang x (fderiv ℝ yF (ofCigar x) (f x • ofTang (X x)) +
      gammaTerm (ofCigar x) (f x • ofTang (X x)) (ofTang (Y x))) = _
    rw [map_smul, gammaTerm_smul_left, ← smul_add]; rfl
  · intro X Y₁ Y₂ _ hY₁ hY₂
    rw [isSmoothVF_iff] at hY₁ hY₂
    let yF₁ : E2 → E2 := fun y => ofTang (Y₁ (toCigar y))
    let yF₂ : E2 → E2 := fun y => ofTang (Y₂ (toCigar y))
    funext x
    have hd1 : DifferentiableAt ℝ yF₁ (ofCigar x) := hY₁.differentiable (by simp) _
    have hd2 : DifferentiableAt ℝ yF₂ (ofCigar x) := hY₂.differentiable (by simp) _
    change toTang x (fderiv ℝ (yF₁ + yF₂) (ofCigar x) (ofTang (X x)) +
      gammaTerm (ofCigar x) (ofTang (X x)) (ofTang (Y₁ x) + ofTang (Y₂ x))) = _
    rw [fderiv_add hd1 hd2, add_apply, gammaTerm_add_right, add_add_add_comm]
    rfl
  · intro f X Y hf _ hY
    have hf' : ContDiff ℝ ∞ (f ∘ toCigar) := contMDiff_from_cigar_iff.mp hf
    rw [isSmoothVF_iff] at hY
    let yF : E2 → E2 := fun y => ofTang (Y (toCigar y))
    funext x
    have hdf : DifferentiableAt ℝ (f ∘ toCigar) (ofCigar x) := hf'.differentiable (by simp) _
    have hdY : DifferentiableAt ℝ yF (ofCigar x) := hY.differentiable (by simp) _
    have hsm : HasFDerivAt (fun y : E2 => f (toCigar y) • yF y)
        (f x • fderiv ℝ yF (ofCigar x) +
          (fderiv ℝ (f ∘ toCigar) (ofCigar x)).smulRight (yF (ofCigar x))) (ofCigar x) :=
      hdf.hasFDerivAt.smul hdY.hasFDerivAt
    rw [dirDeriv_cigar X f hf x]
    change toTang x (fderiv ℝ (fun y : E2 => f (toCigar y) • yF y) (ofCigar x) (ofTang (X x)) +
      gammaTerm (ofCigar x) (ofTang (X x)) (f x • yF (ofCigar x))) =
      toTang x (fderiv ℝ (f ∘ toCigar) (ofCigar x) (ofTang (X x)) • yF (ofCigar x) +
        f x • (fderiv ℝ yF (ofCigar x) (ofTang (X x)) +
          gammaTerm (ofCigar x) (ofTang (X x)) (yF (ofCigar x))))
    rw [hsm.fderiv, gammaTerm_smul_right, smul_add]
    exact congrArg (toTang x) (by
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]; abel)
  · intro X Y Z _ hY hZ x
    rw [isSmoothVF_iff] at hY hZ
    let u : E2 := ofTang (X x)
    let yF : E2 → E2 := fun y => ofTang (Y (toCigar y))
    let zF : E2 → E2 := fun y => ofTang (Z (toCigar y))
    have hY' : HasFDerivAt yF (fderiv ℝ yF (ofCigar x)) (ofCigar x) :=
      (hY.differentiable (by simp) _).hasFDerivAt
    have hZ' : HasFDerivAt zF (fderiv ℝ zF (ofCigar x)) (ofCigar x) :=
      (hZ.differentiable (by simp) _).hasFDerivAt
    have hin : HasFDerivAt (fun y : E2 => edot (yF y) (zF y))
        ((innerSL ℝ (yF (ofCigar x))).comp (fderiv ℝ zF (ofCigar x)) +
          (innerSL ℝ (zF (ofCigar x))).comp (fderiv ℝ yF (ofCigar x))) (ofCigar x) :=
      hasFDerivAt_edot hY' hZ'
    have hprod := (hasFDerivAt_cWeight (ofCigar x)).mul hin
    have hfun : ((fun y : Cigar => inner ℝ (Y y) (Z y)) ∘ toCigar) =
        fun y : E2 => cWeight y * edot (yF y) (zF y) :=
      funext fun y => cigar_inner (toCigar y) (Y (toCigar y)) (Z (toCigar y))
    have hfsm : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun y : Cigar => inner ℝ (Y y) (Z y)) := by
      rw [contMDiff_from_cigar_iff, hfun]
      exact smooth_cWeight.mul (smooth_edot hY hZ)
    have hpf : fderiv ℝ (fun y : E2 => cWeight y * edot (yF y) (zF y)) (ofCigar x) u = _ :=
      congrArg (fun L : E2 →L[ℝ] ℝ => L u) hprod.fderiv
    rw [dirDeriv_cigar X _ hfsm x, hfun, hpf]
    simp only [cigar_inner, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, ← edot_eq_inner]
    have hgm := gammaTerm_metric (ofCigar x) u (yF (ofCigar x)) (zF (ofCigar x))
    have hed1 : edot (fderiv ℝ yF (ofCigar x) u + gammaTerm (ofCigar x) u (yF (ofCigar x)))
        (zF (ofCigar x)) =
        edot (fderiv ℝ yF (ofCigar x) u) (zF (ofCigar x)) +
          edot (gammaTerm (ofCigar x) u (yF (ofCigar x))) (zF (ofCigar x)) := by
      dsimp [edot]; ring
    have hed2 : edot (yF (ofCigar x))
        (fderiv ℝ zF (ofCigar x) u + gammaTerm (ofCigar x) u (zF (ofCigar x))) =
        edot (yF (ofCigar x)) (fderiv ℝ zF (ofCigar x) u) +
          edot (yF (ofCigar x)) (gammaTerm (ofCigar x) u (zF (ofCigar x))) := by
      dsimp [edot]; ring
    have hsym : edot (zF (ofCigar x)) (fderiv ℝ yF (ofCigar x) u) =
        edot (fderiv ℝ yF (ofCigar x) u) (zF (ofCigar x)) := by dsimp [edot]; ring
    change cWeight (ofCigar x) * (edot (yF (ofCigar x)) (fderiv ℝ zF (ofCigar x) u) +
          edot (zF (ofCigar x)) (fderiv ℝ yF (ofCigar x) u)) +
        edot (yF (ofCigar x)) (zF (ofCigar x)) *
          (-(2 * cWeight (ofCigar x) ^ 2) * edot (ofCigar x) u) =
      cWeight (ofCigar x) *
        edot (fderiv ℝ yF (ofCigar x) u + gammaTerm (ofCigar x) u (yF (ofCigar x)))
          (zF (ofCigar x)) +
      cWeight (ofCigar x) *
        edot (yF (ofCigar x))
          (fderiv ℝ zF (ofCigar x) u + gammaTerm (ofCigar x) u (zF (ofCigar x)))
    rw [hsym, hed1, hed2]
    linarith [hgm]
  · intro X Y hX hY
    rw [isSmoothVF_iff] at hX hY
    let xF : E2 → E2 := fun y => ofTang (X (toCigar y))
    let yF : E2 → E2 := fun y => ofTang (Y (toCigar y))
    have hdiff : ∀ x : Cigar, ofTang ((cigarConn X Y - cigarConn Y X) x) =
        fderiv ℝ yF (ofCigar x) (xF (ofCigar x)) -
          fderiv ℝ xF (ofCigar x) (yF (ofCigar x)) := fun x => by
      change (fderiv ℝ yF (ofCigar x) (xF (ofCigar x)) +
          gammaTerm (ofCigar x) (xF (ofCigar x)) (yF (ofCigar x))) -
        (fderiv ℝ xF (ofCigar x) (yF (ofCigar x)) +
          gammaTerm (ofCigar x) (yF (ofCigar x)) (xF (ofCigar x))) = _
      rw [gammaTerm_symm (ofCigar x) (xF (ofCigar x)) (yF (ofCigar x))]
      abel
    refine ⟨(isSmoothVF_iff _).mpr ?_, fun f hf x => ?_⟩
    · have heq : (fun y : E2 => ofTang ((cigarConn X Y - cigarConn Y X) (toCigar y))) =
          fun y => fderiv ℝ yF y (xF y) - fderiv ℝ xF y (yF y) := funext fun y => hdiff (toCigar y)
      rw [heq]
      exact ((hY.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply hX).sub
        ((hX.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply hY)
    · have hf' : ContDiff ℝ ∞ (f ∘ toCigar) := contMDiff_from_cigar_iff.mp hf
      let g : E2 → ℝ := f ∘ toCigar
      have hg_f : ContDiff ℝ ∞ (fderiv ℝ g) := hf'.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)
      have hg1 : ∀ z, HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) z := fun z =>
        (hg_f.differentiable (by simp) z).hasFDerivAt
      have hXY : HasFDerivAt (fun z => fderiv ℝ g z (yF z))
          ((fderiv ℝ g (ofCigar x)).comp (fderiv ℝ yF (ofCigar x)) +
            (fderiv ℝ (fderiv ℝ g) (ofCigar x)).flip (yF (ofCigar x))) (ofCigar x) :=
        (hg1 (ofCigar x)).clm_apply (hY.differentiable (by simp) _).hasFDerivAt
      have hYX : HasFDerivAt (fun z => fderiv ℝ g z (xF z))
          ((fderiv ℝ g (ofCigar x)).comp (fderiv ℝ xF (ofCigar x)) +
            (fderiv ℝ (fderiv ℝ g) (ofCigar x)).flip (xF (ofCigar x))) (ofCigar x) :=
        (hg1 (ofCigar x)).clm_apply (hX.differentiable (by simp) _).hasFDerivAt
      have hsym : fderiv ℝ (fderiv ℝ g) (ofCigar x) (xF (ofCigar x)) (yF (ofCigar x)) =
          fderiv ℝ (fderiv ℝ g) (ofCigar x) (yF (ofCigar x)) (xF (ofCigar x)) :=
        (hf'.contDiffAt.of_le (show ((2 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) from
          WithTop.coe_le_coe.mpr le_top)).isSymmSndFDerivAt
          (by simp [minSmoothness_of_isRCLikeNormedField]) _ _
      have hdYf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (dirDeriv 2 Y f) := by
        rw [contMDiff_from_cigar_iff]
        have he : dirDeriv 2 Y f ∘ toCigar = fun z => fderiv ℝ g z (yF z) :=
          funext fun z => dirDeriv_cigar Y f hf (toCigar z)
        rw [he]; exact hg_f.clm_apply hY
      have hdXf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (dirDeriv 2 X f) := by
        rw [contMDiff_from_cigar_iff]
        have he : dirDeriv 2 X f ∘ toCigar = fun z => fderiv ℝ g z (xF z) :=
          funext fun z => dirDeriv_cigar X f hf (toCigar z)
        rw [he]; exact hg_f.clm_apply hX
      have heY : dirDeriv 2 Y f ∘ toCigar = fun z => fderiv ℝ g z (yF z) :=
        funext fun z => dirDeriv_cigar Y f hf (toCigar z)
      have heX : dirDeriv 2 X f ∘ toCigar = fun z => fderiv ℝ g z (xF z) :=
        funext fun z => dirDeriv_cigar X f hf (toCigar z)
      rw [dirDeriv_cigar _ f hf x, dirDeriv_cigar X _ hdYf x, dirDeriv_cigar Y _ hdXf x,
          heY, heX]
      change fderiv ℝ g (ofCigar x) (ofTang ((cigarConn X Y - cigarConn Y X) x)) = _
      rw [show ofTang ((cigarConn X Y - cigarConn Y X) x) = _ from hdiff x]
      change fderiv ℝ g (ofCigar x)
          (fderiv ℝ yF (ofCigar x) (xF (ofCigar x)) -
            fderiv ℝ xF (ofCigar x) (yF (ofCigar x))) =
        fderiv ℝ (fun z => fderiv ℝ g z (yF z)) (ofCigar x) (xF (ofCigar x)) -
          fderiv ℝ (fun z => fderiv ℝ g z (xF z)) (ofCigar x) (yF (ofCigar x))
      rw [hXY.fderiv, hYX.fderiv, map_sub]
      simp only [add_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.comp_apply]
      linarith [hsym]

/-- Covariant derivative operator `D/dt` along a curve `γ : ℝ → Cigar`. -/
def cigarCovDeriv (γ : ℝ → Cigar)
    (V : (t : ℝ) → TangentSpace (𝓡 2) (γ t)) (t : ℝ) : TangentSpace (𝓡 2) (γ t) :=
  toTang (γ t) (deriv (fun s : ℝ => ofTang (V s)) t +
    gammaTerm (ofCigar (γ t)) (deriv (ofCigar ∘ γ) t) (ofTang (V t)))

lemma contDiff_deriv_of_top {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) :=
  contDiff_infty.mpr fun k =>
    (hg.of_le (show ((k + 1 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) from
      WithTop.coe_le_coe.mpr le_top)).deriv'

lemma isSmoothAlong_iff {γ : ℝ → Cigar} (hγ : ContDiff ℝ ∞ (ofCigar ∘ γ))
    (V : (t : ℝ) → TangentSpace (𝓡 2) (γ t)) :
    IsSmoothAlong 2 V ↔ ContDiff ℝ ∞ (fun s : ℝ => ofTang (V s)) := by
  constructor
  · intro h
    have h2 : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (fun s : ℝ => toCigar (ofTang (V s))) := fun t =>
      ((contMDiffAt_totalSpace.mp (h t)).2).congr_of_eventuallyEq
        (Eventually.of_forall fun s => (cigar_tangent_triv (γ t) (γ s) (V s)).symm)
    exact contMDiff_iff_contDiff.mp h2
  · intro h t
    have h1 : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ := contMDiff_iff_contDiff.mpr hγ
    have h2 : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (fun s : ℝ => toCigar (ofTang (V s))) :=
      contMDiff_iff_contDiff.mpr h
    exact contMDiffAt_totalSpace.mpr ⟨h1.contMDiffAt,
      h2.contMDiffAt.congr_of_eventuallyEq
        (Eventually.of_forall fun s => cigar_tangent_triv (γ t) (γ s) (V s))⟩

lemma curveVelocity_cigar (γ : ℝ → Cigar) (t : ℝ) :
    ofTang (curveVelocity 2 γ t) = deriv (ofCigar ∘ γ) t :=
  curveVelocity_cigar_aux γ t

lemma cigarCovDeriv_isCovDeriv {γ : ℝ → Cigar} (hγ : ContDiff ℝ ∞ (ofCigar ∘ γ)) :
    IsCovDerivAlong 2 cigarConn γ (cigarCovDeriv γ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V hV
    rw [isSmoothAlong_iff hγ] at hV ⊢
    exact (contDiff_deriv_of_top hV).add (smooth_gammaTerm hγ (contDiff_deriv_of_top hγ) hV)
  · intro V₁ V₂ hV₁ hV₂ t
    rw [isSmoothAlong_iff hγ] at hV₁ hV₂
    let f₁ : ℝ → E2 := fun s => ofTang (V₁ s)
    let f₂ : ℝ → E2 := fun s => ofTang (V₂ s)
    change toTang (γ t) (deriv (f₁ + f₂) t +
        gammaTerm (ofCigar (γ t)) (deriv (ofCigar ∘ γ) t) (f₁ t + f₂ t)) = _
    rw [deriv_add (hV₁.differentiable (by simp) t) (hV₂.differentiable (by simp) t),
        gammaTerm_add_right, add_add_add_comm]
    rfl
  · intro f V hf hV t
    rw [isSmoothAlong_iff hγ] at hV
    let vF : ℝ → E2 := fun s => ofTang (V s)
    have hdv : deriv (fun s => f s • vF s) t = f t • deriv vF t + deriv f t • vF t :=
      ((hf.differentiable (by simp) t).hasDerivAt.smul
        (hV.differentiable (by simp) t).hasDerivAt).deriv
    change toTang (γ t) (deriv (fun s => f s • vF s) t +
        gammaTerm (ofCigar (γ t)) (deriv (ofCigar ∘ γ) t) (f t • vF t)) =
      toTang (γ t) (deriv f t • vF t + f t • (deriv vF t +
        gammaTerm (ofCigar (γ t)) (deriv (ofCigar ∘ γ) t) (vF t)))
    rw [hdv, gammaTerm_smul_right, smul_add]
    exact congrArg (toTang (γ t)) (by abel)
  · intro X Y _ hY t hXt
    rw [isSmoothVF_iff] at hY
    let yF : E2 → E2 := fun y => ofTang (Y (toCigar y))
    have hcomp : HasDerivAt (fun s => yF (ofCigar (γ s)))
        (fderiv ℝ yF (ofCigar (γ t)) (deriv (ofCigar ∘ γ) t)) t :=
      ((hY.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
        (hγ.differentiable (by simp) t).hasDerivAt
    have hXt' : ofTang (X (γ t)) = deriv (ofCigar ∘ γ) t := by
      rw [← curveVelocity_cigar]; exact congrArg ofTang hXt
    change toTang (γ t) (deriv (fun s => yF (ofCigar (γ s))) t +
        gammaTerm (ofCigar (γ t)) (deriv (ofCigar ∘ γ) t) (yF (ofCigar (γ t)))) =
      toTang (γ t) (fderiv ℝ yF (ofCigar (γ t)) (ofTang (X (γ t))) +
        gammaTerm (ofCigar (γ t)) (ofTang (X (γ t))) (yF (ofCigar (γ t))))
    rw [hcomp.deriv, hXt']

/-- Uniqueness of `IsCovDerivAlong` on `Cigar`: every valid `D` agrees with `cigarCovDeriv γ`. -/
lemma covDeriv_eq_cigarCovDeriv {γ : ℝ → Cigar} (hγ : ContDiff ℝ ∞ (ofCigar ∘ γ))
    {D : ((t : ℝ) → TangentSpace (𝓡 2) (γ t)) → ((t : ℝ) → TangentSpace (𝓡 2) (γ t))}
    (hD : IsCovDerivAlong 2 cigarConn γ D)
    {V : (t : ℝ) → TangentSpace (𝓡 2) (γ t)} (hV : IsSmoothAlong 2 V) (t : ℝ) :
    D V t = cigarCovDeriv γ V t := by
  let E₀ : (x : Cigar) → TangentSpace (𝓡 2) x := fun x => toTang x (vec2 1 0)
  let E₁ : (x : Cigar) → TangentSpace (𝓡 2) x := fun x => toTang x (vec2 0 1)
  have hE₀ : IsSmoothVectorField 2 E₀ := (isSmoothVF_iff E₀).mpr contDiff_const
  have hE₁ : IsSmoothVectorField 2 E₁ := (isSmoothVF_iff E₁).mpr contDiff_const
  let X : (x : Cigar) → TangentSpace (𝓡 2) x := fun _ => curveVelocity 2 γ t
  have hX : IsSmoothVectorField 2 X := (isSmoothVF_iff X).mpr contDiff_const
  have hVcd : ContDiff ℝ ∞ (fun s : ℝ => (V s : E2)) := (isSmoothAlong_iff hγ V).mp hV
  let v₀ : ℝ → ℝ := fun s => (ofTang (V s)).ofLp 0
  let v₁ : ℝ → ℝ := fun s => (ofTang (V s)).ofLp 1
  have hv₀ : ContDiff ℝ ∞ v₀ := (smooth_coord 0).comp hVcd
  have hv₁ : ContDiff ℝ ∞ v₁ := (smooth_coord 1).comp hVcd
  have hdecomp : V = fun s => v₀ s • E₀ (γ s) + v₁ s • E₁ (γ s) := by
    funext s
    change ofTang (V s) = v₀ s • vec2 1 0 + v₁ s • vec2 0 1
    apply e2_ext <;> simp [v₀, v₁, vec2]
  have hsE₀ : IsSmoothAlong 2 (fun s => E₀ (γ s)) := (isSmoothAlong_iff hγ _).mpr contDiff_const
  have hsE₁ : IsSmoothAlong 2 (fun s => E₁ (γ s)) := (isSmoothAlong_iff hγ _).mpr contDiff_const
  have hsv₀ : IsSmoothAlong 2 (fun s => v₀ s • E₀ (γ s)) :=
    (isSmoothAlong_iff hγ _).mpr (hv₀.smul contDiff_const)
  have hsv₁ : IsSmoothAlong 2 (fun s => v₁ s • E₁ (γ s)) :=
    (isSmoothAlong_iff hγ _).mpr (hv₁.smul contDiff_const)
  have hC := cigarCovDeriv_isCovDeriv hγ
  calc D V t
      = D (fun s => v₀ s • E₀ (γ s)) t + D (fun s => v₁ s • E₁ (γ s)) t := by
          conv_lhs => rw [hdecomp]
          exact hD.2.1 _ _ hsv₀ hsv₁ t
    _ = (deriv v₀ t • E₀ (γ t) + v₀ t • cigarConn X E₀ (γ t)) +
        (deriv v₁ t • E₁ (γ t) + v₁ t • cigarConn X E₁ (γ t)) := by
          rw [hD.2.2.1 v₀ _ hv₀ hsE₀ t, hD.2.2.1 v₁ _ hv₁ hsE₁ t,
              hD.2.2.2 X E₀ hX hE₀ t rfl, hD.2.2.2 X E₁ hX hE₁ t rfl]
    _ = cigarCovDeriv γ (fun s => v₀ s • E₀ (γ s)) t +
        cigarCovDeriv γ (fun s => v₁ s • E₁ (γ s)) t := by
          rw [hC.2.2.1 v₀ _ hv₀ hsE₀ t, hC.2.2.1 v₁ _ hv₁ hsE₁ t,
              hC.2.2.2 X E₀ hX hE₀ t rfl, hC.2.2.2 X E₁ hX hE₁ t rfl]
    _ = cigarCovDeriv γ V t := by
          rw [← hC.2.1 _ _ hsv₀ hsv₁ t, ← hdecomp]

/-! ### Section 3: Explicit Riemann curvature and focal point on `Cigar` -/

/-- Exact 2D Gaussian curvature formula `R_x(u, v)z = 2 (1 + ‖x‖²)⁻² (⟪v, z⟫ u - ⟪u, z⟫ v)`
for the cigar soliton `(ℝ², (dx² + dy²) / (1 + x² + y²))`. -/
lemma cigar_riemannCurvature (x : Cigar) (u v z : TangentSpace (𝓡 2) x) :
    IsRiemannCurvatureAt 2 cigarConn x u v z
      ((2 * (cWeight (ofCigar x)) ^ 2) •
        (edot (v : E2) (z : E2) • (u : E2) - edot (u : E2) (z : E2) • (v : E2)) : E2) := by
  intro X Y Z hX hY hZ hXu hYv hZz
  rw [isSmoothVF_iff] at hX hY hZ
  let p : E2 := ofCigar x
  let xF : E2 → E2 := fun q => ofTang (X (toCigar q))
  let yF : E2 → E2 := fun q => ofTang (Y (toCigar q))
  let zF : E2 → E2 := fun q => ofTang (Z (toCigar q))
  -- Derivative of `q ↦ gammaTerm q (a q) (b q)` along `w : E2` at `p`.
  have hGamma : ∀ {a b : E2 → E2} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (w : E2),
      fderiv ℝ (fun q => gammaTerm q (a q) (b q)) p w =
        (2 * (cWeight p) ^ 2 * edot p w) •
          (edot p (a p) • b p + edot p (b p) • a p - edot (a p) (b p) • p) +
        (-cWeight p) • (
          (edot w (a p) + edot p (fderiv ℝ a p w)) • b p +
          edot p (a p) • fderiv ℝ b p w +
          (edot w (b p) + edot p (fderiv ℝ b p w)) • a p +
          edot p (b p) • fderiv ℝ a p w -
          ((edot (fderiv ℝ a p w) (b p) + edot (a p) (fderiv ℝ b p w)) • p +
            edot (a p) (b p) • w)) := by
    intro a b ha hb w
    have hda := (ha.differentiable (by simp) p).hasFDerivAt
    have hdb := (hb.differentiable (by simp) p).hasFDerivAt
    have hdid : HasFDerivAt (fun q : E2 => q) (ContinuousLinearMap.id ℝ E2) p := hasFDerivAt_id p
    have ht1 := (hasFDerivAt_edot hdid hda).smul hdb
    have ht2 := (hasFDerivAt_edot hdid hdb).smul hda
    have ht3 := (hasFDerivAt_edot hda hdb).smul hdid
    have hsum : HasFDerivAt
        (fun q : E2 => edot q (a q) • b q + edot q (b q) • a q - edot (a q) (b q) • q) _ p :=
      (ht1.add ht2).sub ht3
    have hcw' : HasFDerivAt (fun q : E2 => -cWeight q)
        (-((-(2 * cWeight p ^ 2)) • (innerSL ℝ p : E2 →L[ℝ] ℝ))) p :=
      (hasFDerivAt_cWeight p).neg
    have htot : HasFDerivAt (fun q : E2 => gammaTerm q (a q) (b q)) _ p := hcw'.smul hsum
    refine (congrArg (fun L : E2 →L[ℝ] E2 => L w) htot.fderiv).trans ?_
    apply e2_ext <;>
      simp only [add_apply, sub_apply, smul_apply, neg_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, innerSL_apply_apply, ← edot_eq_inner,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
      (dsimp [edot]; ring)
  have hYZ : fderiv ℝ (fun q => ofTang (cigarConn Y Z (toCigar q))) p (xF p) =
      fderiv ℝ (fderiv ℝ zF) p (xF p) (yF p) +
        fderiv ℝ zF p (fderiv ℝ yF p (xF p)) +
        fderiv ℝ (fun q => gammaTerm q (yF q) (zF q)) p (xF p) := by
    have h1 : HasFDerivAt (fun q => fderiv ℝ zF q (yF q))
        ((fderiv ℝ zF p).comp (fderiv ℝ yF p) + (fderiv ℝ (fderiv ℝ zF) p).flip (yF p)) p :=
      (((hZ.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).differentiable
        (by simp) p).hasFDerivAt).clm_apply
        (hY.differentiable (by simp) p).hasFDerivAt
    have h2 := (smooth_gammaTerm contDiff_id hY hZ).differentiable (by simp) p |>.hasFDerivAt
    exact (congrArg (fun L : E2 →L[ℝ] E2 => L (xF p)) (h1.add h2).fderiv).trans (by
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply]
      abel)
  have hXZ : fderiv ℝ (fun q => ofTang (cigarConn X Z (toCigar q))) p (yF p) =
      fderiv ℝ (fderiv ℝ zF) p (yF p) (xF p) +
        fderiv ℝ zF p (fderiv ℝ xF p (yF p)) +
        fderiv ℝ (fun q => gammaTerm q (xF q) (zF q)) p (yF p) := by
    have h1 : HasFDerivAt (fun q => fderiv ℝ zF q (xF q))
        ((fderiv ℝ zF p).comp (fderiv ℝ xF p) + (fderiv ℝ (fderiv ℝ zF) p).flip (xF p)) p :=
      (((hZ.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).differentiable
        (by simp) p).hasFDerivAt).clm_apply
        (hX.differentiable (by simp) p).hasFDerivAt
    have h2 := (smooth_gammaTerm contDiff_id hX hZ).differentiable (by simp) p |>.hasFDerivAt
    exact (congrArg (fun L : E2 →L[ℝ] E2 => L (yF p)) (h1.add h2).fderiv).trans (by
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply]
      abel)
  have hsym : fderiv ℝ (fderiv ℝ zF) p (xF p) (yF p) =
      fderiv ℝ (fderiv ℝ zF) p (yF p) (xF p) :=
    (hZ.contDiffAt.of_le (show ((2 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) from
          WithTop.coe_le_coe.mpr le_top)).isSymmSndFDerivAt
          (by simp [minSmoothness_of_isRCLikeNormedField]) _ _
  have hbrk : ofTang ((cigarConn X Y - cigarConn Y X) x) =
      fderiv ℝ yF p (xF p) - fderiv ℝ xF p (yF p) := by
    change (fderiv ℝ yF p (xF p) + gammaTerm p (xF p) (yF p)) -
      (fderiv ℝ xF p (yF p) + gammaTerm p (yF p) (xF p)) = _
    rw [gammaTerm_symm]; abel
  -- Expand `R(X, Y)Z(x)` and cancel all derivative terms algebraically!
  let u' : E2 := ofTang u; let v' : E2 := ofTang v; let z' : E2 := ofTang z
  change (2 * cWeight p ^ 2) • (edot v' z' • u' - edot u' z' • v') =
    (fderiv ℝ (fun q => ofTang (cigarConn Y Z (toCigar q))) p (xF p) +
      gammaTerm p (xF p) (fderiv ℝ zF p (yF p) + gammaTerm p (yF p) (zF p))) -
    (fderiv ℝ (fun q => ofTang (cigarConn X Z (toCigar q))) p (yF p) +
      gammaTerm p (yF p) (fderiv ℝ zF p (xF p) + gammaTerm p (xF p) (zF p))) -
    (fderiv ℝ zF p (ofTang ((cigarConn X Y - cigarConn Y X) x)) +
      gammaTerm p (ofTang ((cigarConn X Y - cigarConn Y X) x)) (zF p))
  rw [hYZ, hXZ, hGamma hY hZ (xF p), hGamma hX hZ (yF p), hsym, hbrk, map_sub]
  have hx' : ofTang (X (toCigar p)) = u' := congrArg ofTang hXu
  have hy' : ofTang (Y (toCigar p)) = v' := congrArg ofTang hYv
  have hz' : ofTang (Z (toCigar p)) = z' := congrArg ofTang hZz
  dsimp only [xF, yF, zF]
  rw [hx', hy', hz']
  have hcw : cWeight p * (1 + (p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2)) = 1 :=
    inv_mul_cancel₀ (one_add_esq_ne_zero p)
  apply e2_ext
  · change 2 * cWeight p ^ 2 * (edot v' z' * u'.ofLp 0 - edot u' z' * v'.ofLp 0) = _
    simp only [gammaTerm_coord, edot, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination 2 * cWeight p *
      ((v'.ofLp 0 * z'.ofLp 0 + v'.ofLp 1 * z'.ofLp 1) * u'.ofLp 0 -
       (u'.ofLp 0 * z'.ofLp 0 + u'.ofLp 1 * z'.ofLp 1) * v'.ofLp 0) * hcw
  · change 2 * cWeight p ^ 2 * (edot v' z' * u'.ofLp 1 - edot u' z' * v'.ofLp 1) = _
    simp only [gammaTerm_coord, edot, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination 2 * cWeight p *
      ((v'.ofLp 0 * z'.ofLp 0 + v'.ofLp 1 * z'.ofLp 1) * u'.ofLp 1 -
       (u'.ofLp 0 * z'.ofLp 0 + u'.ofLp 1 * z'.ofLp 1) * v'.ofLp 1) * hcw

/-- Unit-speed geodesic `γ₀(t) = (sinh t, 0)` on `Cigar`. -/
def gammaX (t : ℝ) : Cigar := toCigar (vec2 (Real.sinh t) 0)

/-- Orthogonal unit-speed geodesic `σ₀(u) = (0, sinh u)` on `Cigar`. -/
def sigmaY (u : ℝ) : Cigar := toCigar (vec2 0 (Real.sinh u))

lemma smooth_vec2 {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun t => vec2 (f t) (g t)) := by
  rw [contDiff_euclidean]
  intro i; fin_cases i; exact hf; exact hg

lemma deriv_vec2 {f g : ℝ → ℝ} {a b t : ℝ} (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun s => vec2 (f s) (g s)) (vec2 a b) t := by
  have heq : (fun s => vec2 (f s) (g s)) =
      fun s => f s • vec2 1 0 + g s • vec2 0 1 := by
    funext s; apply e2_ext <;> simp [vec2]
  rw [heq]
  refine ((hf.smul_const (vec2 1 0)).add (hg.smul_const (vec2 0 1))).congr_deriv ?_
  apply e2_ext <;> simp [vec2]

lemma one_add_sinh_sq (t : ℝ) : 1 + Real.sinh t ^ 2 = Real.cosh t ^ 2 := by
  linarith [Real.cosh_sq_sub_sinh_sq t]

lemma cWeight_gammaX (t : ℝ) : cWeight (ofCigar (gammaX t)) = (Real.cosh t ^ 2)⁻¹ := by
  simp [cWeight, esq, gammaX, ofCigar, toCigar, vec2, one_add_sinh_sq]

lemma cWeight_sigmaY (t : ℝ) : cWeight (ofCigar (sigmaY t)) = (Real.cosh t ^ 2)⁻¹ := by
  simp [cWeight, esq, sigmaY, ofCigar, toCigar, vec2, one_add_sinh_sq]

lemma deriv_gammaX (t : ℝ) : deriv (ofCigar ∘ gammaX) t = vec2 (Real.cosh t) 0 :=
  (deriv_vec2 (Real.hasDerivAt_sinh t) (hasDerivAt_const t 0)).deriv

lemma deriv_sigmaY (t : ℝ) : deriv (ofCigar ∘ sigmaY) t = vec2 0 (Real.cosh t) :=
  (deriv_vec2 (hasDerivAt_const t 0) (Real.hasDerivAt_sinh t)).deriv

lemma gammaX_isGeodesic : IsGeodesic 2 cigarConn gammaX := by
  have hsm : ContDiff ℝ ∞ (ofCigar ∘ gammaX) :=
    smooth_vec2 Real.contDiff_sinh contDiff_const
  refine ⟨hsm.contMDiff, cigarCovDeriv gammaX, cigarCovDeriv_isCovDeriv hsm, fun t => ?_⟩
  have hvel : (fun s => ofTang (curveVelocity 2 gammaX s)) = fun s => vec2 (Real.cosh s) 0 :=
    funext fun s => (curveVelocity_cigar gammaX s).trans (deriv_gammaX s)
  have hd2 : deriv (fun s => ofTang (curveVelocity 2 gammaX s)) t = vec2 (Real.sinh t) 0 := by
    rw [hvel]; exact (deriv_vec2 (Real.hasDerivAt_cosh t) (hasDerivAt_const t 0)).deriv
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  change ofTang _ = 0
  apply e2_ext
  · change (deriv (fun s => ofTang (curveVelocity 2 gammaX s)) t +
      gammaTerm (ofCigar (gammaX t)) (deriv (ofCigar ∘ gammaX) t)
        (ofTang (curveVelocity 2 gammaX t))) 0 = 0
    rw [hd2, curveVelocity_cigar gammaX t, deriv_gammaX]
    simp only [PiLp.add_apply, gammaTerm_coord, edot]
    rw [cWeight_gammaX]
    simp only [gammaX, ofCigar, toCigar, vec2]
    dsimp; field_simp [hc]; ring
  · change (deriv (fun s => ofTang (curveVelocity 2 gammaX s)) t +
      gammaTerm (ofCigar (gammaX t)) (deriv (ofCigar ∘ gammaX) t)
        (ofTang (curveVelocity 2 gammaX t))) 1 = 0
    rw [hd2, curveVelocity_cigar gammaX t, deriv_gammaX]
    simp [gammaTerm_coord, edot, vec2, gammaX, ofCigar, toCigar]

lemma sigmaY_isGeodesic : IsGeodesic 2 cigarConn sigmaY := by
  have hsm : ContDiff ℝ ∞ (ofCigar ∘ sigmaY) :=
    smooth_vec2 contDiff_const Real.contDiff_sinh
  refine ⟨hsm.contMDiff, cigarCovDeriv sigmaY, cigarCovDeriv_isCovDeriv hsm, fun t => ?_⟩
  have hvel : (fun s => ofTang (curveVelocity 2 sigmaY s)) = fun s => vec2 0 (Real.cosh s) :=
    funext fun s => (curveVelocity_cigar sigmaY s).trans (deriv_sigmaY s)
  have hd2 : deriv (fun s => ofTang (curveVelocity 2 sigmaY s)) t = vec2 0 (Real.sinh t) := by
    rw [hvel]; exact (deriv_vec2 (hasDerivAt_const t 0) (Real.hasDerivAt_cosh t)).deriv
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  change ofTang _ = 0
  apply e2_ext
  · change (deriv (fun s => ofTang (curveVelocity 2 sigmaY s)) t +
      gammaTerm (ofCigar (sigmaY t)) (deriv (ofCigar ∘ sigmaY) t)
        (ofTang (curveVelocity 2 sigmaY t))) 0 = 0
    rw [hd2, curveVelocity_cigar sigmaY t, deriv_sigmaY]
    simp [gammaTerm_coord, edot, vec2, sigmaY, ofCigar, toCigar]
  · change (deriv (fun s => ofTang (curveVelocity 2 sigmaY s)) t +
      gammaTerm (ofCigar (sigmaY t)) (deriv (ofCigar ∘ sigmaY) t)
        (ofTang (curveVelocity 2 sigmaY t))) 1 = 0
    rw [hd2, curveVelocity_cigar sigmaY t, deriv_sigmaY]
    simp only [PiLp.add_apply, gammaTerm_coord, edot]
    rw [cWeight_sigmaY]
    simp only [sigmaY, ofCigar, toCigar, vec2]
    dsimp; field_simp [hc]; ring

/-- Pöschl–Teller normal Jacobi amplitude `u(t) = 1 - t tanh t`, solving
`u''(t) + (2 / cosh² t) u(t) = 0`. -/
def ptAmp (t : ℝ) : ℝ := 1 - t * (Real.sinh t / Real.cosh t)

def ptAmp' (t : ℝ) : ℝ := -(Real.sinh t / Real.cosh t) - t / Real.cosh t ^ 2

lemma hasDerivAt_ptAmp (t : ℝ) : HasDerivAt ptAmp (ptAmp' t) t := by
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hth : HasDerivAt (fun s => Real.sinh s / Real.cosh s) (1 / Real.cosh t ^ 2) t :=
    ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc).congr_deriv (by
      have hsq := Real.cosh_sq_sub_sinh_sq t
      field_simp [hc]; linarith)
  exact ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).mul hth)).congr_deriv
    (by dsimp [ptAmp']; ring)

lemma hasDerivAt_ptAmp' (t : ℝ) :
    HasDerivAt ptAmp' (-(2 / Real.cosh t ^ 2) * ptAmp t) t := by
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hth : HasDerivAt (fun s => Real.sinh s / Real.cosh s) (1 / Real.cosh t ^ 2) t :=
    ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc).congr_deriv (by
      have hsq := Real.cosh_sq_sub_sinh_sq t
      field_simp [hc]; linarith)
  have hc2 : HasDerivAt (fun s => Real.cosh s ^ 2) (2 * Real.cosh t * Real.sinh t) t :=
    ((Real.hasDerivAt_cosh t).pow 2).congr_deriv (by simp)
  have hq := (hasDerivAt_id t).div hc2 (pow_ne_zero 2 hc)
  exact (hth.neg.sub hq).congr_deriv (by dsimp [ptAmp]; field_simp [hc]; ring)

/-- Normal `σ₀`-Jacobi field `J(t) = (0, (1 - t tanh t) cosh t) = (0, cosh t - t sinh t)`
along `γ₀(t) = (sinh t, 0)`. -/
def focalJ (t : ℝ) : TangentSpace (𝓡 2) (gammaX t) :=
  (vec2 0 (ptAmp t * Real.cosh t) : E2)

lemma cigarCovDeriv_focalJ (t : ℝ) :
    ofTang (cigarCovDeriv gammaX focalJ t) = vec2 0 (ptAmp' t * Real.cosh t) := by
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hd : deriv (fun s => ofTang (focalJ s)) t =
      vec2 0 (ptAmp' t * Real.cosh t + ptAmp t * Real.sinh t) :=
    (deriv_vec2 (hasDerivAt_const t 0)
      ((hasDerivAt_ptAmp t).mul (Real.hasDerivAt_cosh t))).deriv
  change (deriv (fun s => ofTang (focalJ s)) t +
    gammaTerm (ofCigar (gammaX t)) (deriv (ofCigar ∘ gammaX) t) (ofTang (focalJ t))) = _
  rw [hd, deriv_gammaX]
  apply e2_ext
  · simp [gammaTerm_coord, edot, vec2, gammaX, focalJ, ofTang, ofCigar, toCigar]
  · simp only [PiLp.add_apply, gammaTerm_coord, edot]
    rw [cWeight_gammaX]
    simp only [gammaX, focalJ, ofTang, ofCigar, toCigar, vec2]
    dsimp; field_simp [hc]; ring

lemma cigarCovDeriv2_focalJ (t : ℝ) :
    ofTang (cigarCovDeriv gammaX (cigarCovDeriv gammaX focalJ) t) =
      vec2 0 (-(2 / Real.cosh t ^ 2) * ptAmp t * Real.cosh t) := by
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have h1 : (fun s => ofTang (cigarCovDeriv gammaX focalJ s)) =
      fun s => vec2 0 (ptAmp' s * Real.cosh s) := funext cigarCovDeriv_focalJ
  have hd : deriv (fun s => ofTang (cigarCovDeriv gammaX focalJ s)) t =
      vec2 0 (-(2 / Real.cosh t ^ 2) * ptAmp t * Real.cosh t + ptAmp' t * Real.sinh t) := by
    rw [h1]
    exact (deriv_vec2 (hasDerivAt_const t 0)
      ((hasDerivAt_ptAmp' t).mul (Real.hasDerivAt_cosh t))).deriv
  change (deriv (fun s => ofTang (cigarCovDeriv gammaX focalJ s)) t +
    gammaTerm (ofCigar (gammaX t)) (deriv (ofCigar ∘ gammaX) t)
      (ofTang (cigarCovDeriv gammaX focalJ t))) = _
  rw [hd, cigarCovDeriv_focalJ t, deriv_gammaX]
  apply e2_ext
  · simp [gammaTerm_coord, edot, vec2, gammaX, ofCigar, toCigar]
  · simp only [PiLp.add_apply, gammaTerm_coord, edot]
    rw [cWeight_gammaX]
    simp only [gammaX, ofCigar, toCigar, vec2]
    dsimp; field_simp [hc]; ring

lemma cigar_hasFocalPoint : HasFocalPoint 2 cigarConn := by
  have hsmG : ContDiff ℝ ∞ (ofCigar ∘ gammaX) :=
    smooth_vec2 Real.contDiff_sinh contDiff_const
  have hsmAmp : ContDiff ℝ ∞ ptAmp :=
    contDiff_const.sub (contDiff_id.mul
      (Real.contDiff_sinh.div Real.contDiff_cosh fun t => (Real.cosh_pos t).ne'))
  have hsmJ : IsSmoothAlong 2 focalJ :=
    (isSmoothAlong_iff hsmG focalJ).mpr
      (smooth_vec2 contDiff_const (hsmAmp.mul Real.contDiff_cosh))
  have hσ0 : ofTang (curveVelocity 2 sigmaY 0) = vec2 0 1 := by
    rw [curveVelocity_cigar, deriv_sigmaY, Real.cosh_zero]
  have hγ0 : ofTang (curveVelocity 2 gammaX 0) = vec2 1 0 := by
    rw [curveVelocity_cigar, deriv_gammaX, Real.cosh_zero]
  have hbase : sigmaY 0 = gammaX 0 := by
    change toCigar (vec2 0 (Real.sinh 0)) = toCigar (vec2 (Real.sinh 0) 0)
    simp
  refine ⟨sigmaY, gammaX, sigmaY_isGeodesic, gammaX_isGeodesic, ?_, ?_, hbase, ?_,
    focalJ, cigarCovDeriv gammaX, ?_, cigarCovDeriv_isCovDeriv hsmG, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have : (ofTang (curveVelocity 2 sigmaY 0)).ofLp 1 = 0 := by rw [h]; rfl
    rw [hσ0] at this; simp [vec2] at this
  · intro h
    have : (ofTang (curveVelocity 2 gammaX 0)).ofLp 0 = 0 := by rw [h]; rfl
    rw [hγ0] at this; simp [vec2] at this
  · have hw : ofTang (Eq.rec (motive := fun x _ => TangentSpace (𝓡 2) x)
        (curveVelocity 2 sigmaY 0) hbase) = vec2 0 1 := by
      have : ∀ {a b : Cigar} (hab : a = b) (v : TangentSpace (𝓡 2) a),
          ofTang (Eq.rec (motive := fun x _ => TangentSpace (𝓡 2) x) v hab) = ofTang v := by
        intro a b hab v; cases hab; rfl
      rw [this, hσ0]
    rw [cigar_inner, hγ0, hw]
    simp [edot, vec2]
  · refine ⟨hsmJ, cigarCovDeriv gammaX, cigarCovDeriv_isCovDeriv hsmG, fun t => ?_⟩
    have hcurv := cigar_riemannCurvature (gammaX t) (focalJ t)
      (curveVelocity 2 gammaX t) (curveVelocity 2 gammaX t)
    have heq : -cigarCovDeriv gammaX (cigarCovDeriv gammaX focalJ) t =
        toTang (gammaX t) ((2 * cWeight (ofCigar (gammaX t)) ^ 2) •
          (edot (ofTang (curveVelocity 2 gammaX t)) (ofTang (curveVelocity 2 gammaX t)) •
            (ofTang (focalJ t)) -
          edot (ofTang (focalJ t)) (ofTang (curveVelocity 2 gammaX t)) •
            (ofTang (curveVelocity 2 gammaX t)))) := by
      have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
      change -ofTang (cigarCovDeriv gammaX (cigarCovDeriv gammaX focalJ) t) = _
      rw [cigarCovDeriv2_focalJ, curveVelocity_cigar, deriv_gammaX]
      apply e2_ext
      · simp [focalJ, ofTang, toTang, edot, vec2]
      · simp only [cWeight_gammaX, focalJ, ofTang, toTang, edot, PiLp.neg_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul, vec2]
        dsimp; field_simp [hc]; ring
    rw [heq]; exact hcurv
  · refine ⟨0, fun h => ?_⟩
    have : (ofTang (focalJ 0)).ofLp 1 = 0 := by rw [h]; rfl
    simp [focalJ, ofTang, ptAmp, vec2] at this
  · refine ⟨1, ?_⟩
    have hw : ofTang (Eq.rec (motive := fun x _ => TangentSpace (𝓡 2) x)
        (curveVelocity 2 sigmaY 0) hbase) = vec2 0 1 := by
      have : ∀ {a b : Cigar} (hab : a = b) (v : TangentSpace (𝓡 2) a),
          ofTang (Eq.rec (motive := fun x _ => TangentSpace (𝓡 2) x) v hab) = ofTang v := by
        intro a b hab v; cases hab; rfl
      rw [this, hσ0]
    rw [one_smul]
    change ofTang (focalJ 0) = ofTang _
    rw [hw]; apply e2_ext <;> simp [focalJ, ofTang, ptAmp, vec2]
  · have hd0 : ofTang (cigarCovDeriv gammaX focalJ 0) = 0 := by
      rw [cigarCovDeriv_focalJ]; apply e2_ext <;> simp [ptAmp', vec2]
    rw [cigar_inner, hd0]; simp [edot]
  · have hd0 : ofTang (cigarCovDeriv gammaX focalJ 0) = 0 := by
      rw [cigarCovDeriv_focalJ]; apply e2_ext <;> simp [ptAmp', vec2]
    rw [cigar_inner, hd0]; simp [edot]
  · -- Root `t₀ ∈ (0, 2)` of `ptAmp t₀ = 1 - t₀ tanh t₀ = 0` via IVT.
    have hp0 : (0 : ℝ) < ptAmp 0 := by simp [ptAmp]
    have hp2 : ptAmp 2 < 0 := by
      have he1 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have he4 : (16 : ℝ) < Real.exp 4 := by
        have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        have he2 : (4 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
        rw [this]; nlinarith
      have hem2 : 0 < Real.exp (-2) := Real.exp_pos (-2)
      have hprod : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
      have he2sq : Real.exp 2 * Real.exp 2 = Real.exp 4 := by rw [← Real.exp_add]; norm_num
      have hdiff : Real.cosh 2 < 2 * Real.sinh 2 := by
        rw [Real.cosh_eq, Real.sinh_eq]
        nlinarith [he4, hem2, hprod, he2sq]
      dsimp [ptAmp]
      have hc2 : 0 < Real.cosh 2 := Real.cosh_pos 2
      rw [sub_neg, mul_div_assoc', lt_div_iff₀ hc2, one_mul]
      exact hdiff
    have hivt : (0 : ℝ) ∈ ptAmp '' Icc 0 2 :=
      intermediate_value_Icc' (by norm_num) hsmAmp.continuous.continuousOn ⟨hp2.le, hp0.le⟩
    rcases hivt with ⟨t₀, ht₀I, ht₀0⟩
    have ht₀pos : 0 < t₀ := lt_of_le_of_ne ht₀I.1 fun h => by subst h; linarith
    refine ⟨t₀, ht₀pos, ?_⟩
    change ofTang (focalJ t₀) = 0
    apply e2_ext <;> simp [focalJ, ofTang, ht₀0, vec2]

/-! ### Section 4: Strict radial convexity rules out all closed geodesics -/

lemma cigar_no_closed_geodesic : ¬ ∃ γ : ℝ → Cigar, IsClosedGeodesic 2 cigarConn γ := by
  rintro ⟨γ, ⟨hγsm, D, hD, hgeo⟩, ⟨t_nz, hvnz⟩, T, hT, hper⟩
  have hγ : ContDiff ℝ ∞ (ofCigar ∘ γ) := contMDiff_iff_contDiff.mp hγsm
  let g : ℝ → E2 := ofCigar ∘ γ
  have hg' : ContDiff ℝ ∞ (deriv g) := contDiff_deriv_of_top hγ
  have hvs : IsSmoothAlong 2 (curveVelocity 2 γ) := by
    rw [isSmoothAlong_iff hγ]
    have heq : (fun s => ofTang (curveVelocity 2 γ s)) = deriv g :=
      funext (curveVelocity_cigar γ)
    rw [heq]; exact hg'
  have hacc : ∀ t : ℝ, deriv (deriv g) t = -gammaTerm (g t) (deriv g t) (deriv g t) := fun t => by
    have h0 : ofTang (cigarCovDeriv γ (curveVelocity 2 γ) t) = 0 := by
      rw [← covDeriv_eq_cigarCovDeriv hγ hD hvs t, hgeo t]; rfl
    have heq : (fun s => ofTang (curveVelocity 2 γ s)) = deriv g :=
      funext (curveVelocity_cigar γ)
    change deriv (fun s => ofTang (curveVelocity 2 γ s)) t +
      gammaTerm (g t) (deriv g t) (ofTang (curveVelocity 2 γ t)) = 0 at h0
    rw [heq, curveVelocity_cigar γ t] at h0
    exact eq_neg_of_add_eq_zero_left h0
  -- First show `γ` has constant nonzero cigar speed `E₀ > 0`, so `deriv g t ≠ 0` for all `t`.
  let E : ℝ → ℝ := fun t => cWeight (g t) * esq (deriv g t)
  have hEderiv : ∀ t : ℝ, HasDerivAt E 0 t := fun t => by
    have hcw : HasDerivAt (fun s => cWeight (g s))
        (-(2 * (cWeight (g t)) ^ 2) * edot (g t) (deriv g t)) t :=
      ((hasFDerivAt_cWeight (g t)).comp_hasDerivAt t
        (hγ.differentiable (by simp) t).hasDerivAt).congr_deriv (by
          change -(2 * cWeight (g t) ^ 2) * @inner ℝ E2 _ (g t) (deriv g t) = _
          rw [← edot_eq_inner])
    have hsq : HasDerivAt (fun s => esq (deriv g s))
        (2 * edot (deriv g t) (deriv (deriv g) t)) t :=
      ((hasFDerivAt_esq (deriv g t)).comp_hasDerivAt t
        (hg'.differentiable (by simp) t).hasDerivAt).congr_deriv (by
          change 2 * @inner ℝ E2 _ (deriv g t) (deriv (deriv g) t) = _
          rw [← edot_eq_inner])
    refine (hcw.mul hsq).congr_deriv ?_
    rw [hacc t]
    simp only [edot, esq, PiLp.neg_apply, gammaTerm_coord]
    ring
  have hEconst : ∀ t : ℝ, E t = E t_nz := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hEderiv s).differentiableAt) (fun s => (hEderiv s).deriv)
      t t_nz
  have hEpos : 0 < E t_nz := by
    refine mul_pos (cWeight_pos _) ?_
    rw [esq_eq_norm_sq]
    refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
    rw [← curveVelocity_cigar]
    intro h0; apply hvnz; exact h0
  -- Now `h(t) = esq (g t)` is smooth and `T`-periodic with `h''(t) > 0` everywhere.
  let h : ℝ → ℝ := fun t => esq (g t)
  let h' : ℝ → ℝ := fun t => 2 * edot (g t) (deriv g t)
  have hh1 : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t =>
    ((hasFDerivAt_esq (g t)).comp_hasDerivAt t
      (hγ.differentiable (by simp) t).hasDerivAt).congr_deriv (by
        change 2 * @inner ℝ E2 _ (g t) (deriv g t) = 2 * edot (g t) (deriv g t)
        rw [← edot_eq_inner])
  have hh2 : ∀ t : ℝ, HasDerivAt h'
      (2 * cWeight (g t) * (esq (deriv g t) + 2 * edot (g t) (deriv g t) ^ 2)) t := fun t => by
    have hgd := (hγ.differentiable (by simp) t).hasDerivAt
    have hvd := (hg'.differentiable (by simp) t).hasDerivAt
    let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
    have hd0 := (p0.hasFDerivAt.comp_hasDerivAt t hgd).mul (p0.hasFDerivAt.comp_hasDerivAt t hvd)
    have hd1 := (p1.hasFDerivAt.comp_hasDerivAt t hgd).mul (p1.hasFDerivAt.comp_hasDerivAt t hvd)
    refine ((hd0.add hd1).const_mul 2).congr_deriv ?_
    change 2 *
      ((deriv g t).ofLp 0 * (deriv g t).ofLp 0 + (g t).ofLp 0 * (deriv (deriv g) t).ofLp 0 +
      ((deriv g t).ofLp 1 * (deriv g t).ofLp 1 + (g t).ofLp 1 * (deriv (deriv g) t).ofLp 1)) = _
    rw [hacc t]
    have hcw : cWeight (g t) * (1 + ((g t).ofLp 0 ^ 2 + (g t).ofLp 1 ^ 2)) = 1 :=
      inv_mul_cancel₀ (one_add_esq_ne_zero (g t))
    simp only [edot, esq, PiLp.neg_apply, gammaTerm_coord]
    linear_combination -2 * ((deriv g t).ofLp 0 ^ 2 + (deriv g t).ofLp 1 ^ 2) * hcw
  have hper_h : Function.Periodic h T := fun t => by simp [h, g, hper t]
  have hcont_h : Continuous h := smooth_esq.continuous.comp hγ.continuous
  obtain ⟨t₀, _, ht₀max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hT.le) hcont_h.continuousOn
  have hglobal : ∀ t : ℝ, h t ≤ h t₀ := fun t => by
    let k : ℤ := ⌊t / T⌋
    have hsI : t - k * T ∈ Icc 0 T := by
      constructor
      · linarith [Int.floor_le (t / T), (le_div_iff₀ hT).mp (Int.floor_le (t / T))]
      · have hlt := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
        linarith
    have heq : h (t - k * T) = h t := by simpa using hper_h.sub_zsmul_eq k
    rw [← heq]
    exact ht₀max hsI
  -- Global maximum at `t₀` gives `h'(t₀) = 0`, contradicting `h''(t₀) > 0`.
  have hmax : IsLocalMax h t₀ := Eventually.of_forall hglobal
  have hh'0 : h' t₀ = 0 := hmax.hasDerivAt_eq_zero (hh1 t₀)
  -- Strict positivity of `h''(t₀)` gives `h' > 0` on `(t₀, t₀ + δ)`, hence `h(t₀ + δ/2) > h(t₀)`!
  have hh''pos : 0 <
      2 * cWeight (g t₀) * (esq (deriv g t₀) + 2 * edot (g t₀) (deriv g t₀) ^ 2) := by
    have hEt0 : 0 < cWeight (g t₀) * esq (deriv g t₀) := by
      change 0 < E t₀; rw [hEconst t₀]; exact hEpos
    have hsq0 : 0 ≤ 2 * cWeight (g t₀) * (2 * edot (g t₀) (deriv g t₀) ^ 2) :=
      mul_nonneg (mul_nonneg zero_le_two (cWeight_pos _).le) (by positivity)
    linarith
  have hev : ∀ᶠ s in 𝓝[>] t₀, 0 < slope h' t₀ s :=
    (hasDerivAt_iff_tendsto_slope.mp (hh2 t₀)).mono_left
      (nhdsWithin_mono t₀ fun _ hs => ne_of_gt hs)
      |>.eventually (lt_mem_nhds hh''pos)
  rw [eventually_nhdsWithin_iff] at hev
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hδp⟩
  have hh'pos : ∀ s ∈ Ioo t₀ (t₀ + δ), 0 < h' s := fun s hs => by
    have hd : dist s t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2]
    have hsl : 0 < (h' s - h' t₀) / (s - t₀) := by
      simpa [slope_def_field] using hδp hd hs.1
    rw [hh'0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hs.1)] at hsl
    exact hsl
  let t₁ : ℝ := t₀ + δ / 2
  have ht₁gt : t₀ < t₁ := by dsimp [t₁]; linarith
  obtain ⟨ξ, hξI, hξmvt⟩ := exists_hasDerivAt_eq_slope h h' ht₁gt
    hcont_h.continuousOn fun s hs => hh1 s
  have hξpos : 0 < h' ξ := hh'pos ξ ⟨hξI.1, by dsimp [t₁] at hξI; linarith [hξI.2]⟩
  rw [hξmvt, div_pos_iff_of_pos_right (sub_pos.mpr ht₁gt)] at hξpos
  linarith [hglobal t₁]

end P179469

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179469.main) := by
  intro hmain
  obtain ⟨γ, _, hclosed, _⟩ :=
    hmain 2 P179469.Cigar P179469.cigarConn
      P179469.cigarConn_isLeviCivita P179469.cigar_hasFocalPoint
  exact P179469.cigar_no_closed_geodesic ⟨γ, hclosed⟩
