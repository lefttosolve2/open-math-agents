import OMAStatements.S_mo_66706
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Disproof of MathOverflow 66706

For the constant-drift elliptic operator `L u = Δ u + α · ∇ u` with `α = (2, 0)` on `ℝ²` and the
bounded simply connected Jordan domains `D₁ = ball 0 1` and `D₂ = ball 0 2`:

1. Explicit `L`-elliptic measures `ω_R` (`R = 1, 2`) are constructed on `ball 0 R` via the
   exponential gauge transformation `u(x) = exp (-x₀) v(x)` reducing `L u = 0` to the modified
   Helmholtz equation `Δ v - v = 0`, whose Poisson kernel `P_R(x, φ)` is built as the
   Fourier-Bessel series with normalized radial modes
   `besselTilde n (‖x‖²) / (R^n besselTilde n R²)`
   and complex harmonic polynomials `Re(z^n), Im(z^n)` (regular at the origin without polar
   coordinates). Pointwise nonnegativity of `P_R` and continuous Dirichlet boundary attainment on
   `closedBall 0 R` follow from Stone-Weierstrass trigonometric approximation on `sphere 0 R` and
   the elementary interior minimum principle for `Δ v - v ≤ 0`.

2. Any homeomorphism `f : closure D₁ ≃ₜ closure D₂` restricting to a bijection `D₁ → D₂` and
   preserving elliptic measure pushes `ω₁ x` forward to `ω₂ (f x)`, hence pulls back every global
   `C²` `L`-harmonic function on `ℝ²` to an `L`-harmonic function on `D₁`. Testing against
   `y₁`, `y₁² - y₀`, `exp (-2 y₀)`, and `y₁ exp (-2 y₀)` yields `f ∈ C²(D₁)` with `|∇ f₀| = |∇ f₁|`
   and `∇ f₀ ⊥ ∇ f₁` (pointwise Cauchy-Riemann or anti-Cauchy-Riemann equations). On open regions
   where `det Df ≠ 0`, Clairaut symmetry forces `Δ f₀ = Δ f₁ = 0`, reducing `L f₁ = 0` and
   `L f₀ = 2 |∇ f₀|²` to `Df = diag(1, ±1)`. Connectedness of `D₁` and injectivity of `f` force
   `f` to be a Euclidean isometry on `D₁` (translation or reflection across a line parallel to `α`),
   contradicting `f(ball 0 1) = ball 0 2`.
-/

namespace Mo66706

open MeasureTheory OMA.S_mo_66706

/-! ### Section 1: Basic calculus for `partialDeriv`, `laplacian`, and `driftLaplacian` -/

private noncomputable def eVec (i : Fin 2) : Plane := EuclideanSpace.single i 1

private noncomputable def projCLM (i : Fin 2) : Plane →L[ℝ] ℝ := EuclideanSpace.proj i

private noncomputable def alpha0 : Plane := EuclideanSpace.single 0 2

private lemma abs_add5_le {x1 x2 x3 x4 x5 b1 b2 b3 b4 b5 B : ℝ}
    (h1 : |x1| ≤ b1) (h2 : |x2| ≤ b2) (h3 : |x3| ≤ b3) (h4 : |x4| ≤ b4) (h5 : |x5| ≤ b5)
    (hs : b1 + b2 + b3 + b4 + b5 ≤ B) :
    |x1 + x2 + x3 + x4 + x5| ≤ B := by
  have t1 := abs_add_le (x1 + x2 + x3 + x4) x5
  have t2 := abs_add_le (x1 + x2 + x3) x4
  have t3 := abs_add_le (x1 + x2) x3
  have t4 := abs_add_le x1 x2
  linarith

private lemma abs_add_mul_le (a u b v : ℝ) :
    |a * u + b * v| ≤ |a| * |u| + |b| * |v| := by
  calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
    _ = |a| * |u| + |b| * |v| := by rw [abs_mul, abs_mul]

private lemma alpha0_zero : alpha0 0 = 2 := by simp [alpha0]

private lemma alpha0_one : alpha0 1 = 0 := by simp [alpha0]

private lemma norm_eVec (i : Fin 2) : ‖eVec i‖ = 1 := by simp [eVec]

private lemma projCLM_apply (i : Fin 2) (x : Plane) : projCLM i x = x i := rfl

private lemma projCLM_eVec (i j : Fin 2) :
    projCLM i (eVec j) = if i = j then 1 else 0 := by
  simp [projCLM, eVec]

private lemma norm_coord_le (i : Fin 2) (x : Plane) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma plane_sq_norm (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma plane_decomp (x : Plane) : x = x 0 • eVec 0 + x 1 • eVec 1 := by
  ext i
  fin_cases i <;> simp [eVec]

private lemma contDiff_coord (j : Fin 2) : ContDiff ℝ 2 (fun y : Plane => y j) :=
  (projCLM j).contDiff

private lemma differentiableAt_coord (j : Fin 2) (x : Plane) :
    DifferentiableAt ℝ (fun y : Plane => y j) x :=
  (projCLM j).differentiableAt

private lemma partialDeriv_eq_fderiv (i : Fin 2) (u : Plane → ℝ) (x : Plane) :
    partialDeriv i u x = fderiv ℝ u x (eVec i) := rfl

private lemma partialDeriv_of_hasFDerivAt {u : Plane → ℝ} {L : Plane →L[ℝ] ℝ} {x : Plane}
    (h : HasFDerivAt u L x) (i : Fin 2) : partialDeriv i u x = L (eVec i) := by
  simp [partialDeriv, h.fderiv, eVec]

private lemma fderiv_eq_partialDerivs {u : Plane → ℝ} {x : Plane}
    (_hu : DifferentiableAt ℝ u x) :
    fderiv ℝ u x = partialDeriv 0 u x • projCLM 0 + partialDeriv 1 u x • projCLM 1 := by
  ext v
  conv_lhs => rw [plane_decomp v]
  simp [map_add, map_smul, partialDeriv_eq_fderiv, projCLM_apply, smul_eq_mul]
  ring

private lemma partialDeriv_contDiffAt {u : Plane → ℝ} {x : Plane} {n : ℕ}
    (hu : ContDiffAt ℝ (n + 1) u x) (i : Fin 2) :
    ContDiffAt ℝ n (partialDeriv i u) x :=
  (hu.fderiv_right (by norm_cast)).clm_apply contDiffAt_const

private lemma partialDeriv_differentiableAt {u : Plane → ℝ} {x : Plane}
    (hu : ContDiffAt ℝ 2 u x) (i : Fin 2) :
    DifferentiableAt ℝ (partialDeriv i u) x :=
  (partialDeriv_contDiffAt (n := 1) hu i).differentiableAt (by norm_num)

private lemma partialDeriv_congr {u v : Plane → ℝ} {x : Plane}
    (h : u =ᶠ[nhds x] v) (i : Fin 2) :
    partialDeriv i u x = partialDeriv i v x := by
  simp only [partialDeriv, h.fderiv_eq]

private lemma laplacian_congr {u v : Plane → ℝ} {x : Plane}
    (h : u =ᶠ[nhds x] v) :
    laplacian u x = laplacian v x := by
  have h0 : partialDeriv 0 u =ᶠ[nhds x] partialDeriv 0 v :=
    h.eventuallyEq_nhds.mono fun _ hy => partialDeriv_congr hy 0
  have h1 : partialDeriv 1 u =ᶠ[nhds x] partialDeriv 1 v :=
    h.eventuallyEq_nhds.mono fun _ hy => partialDeriv_congr hy 1
  simp only [laplacian, partialDeriv_congr h0 0, partialDeriv_congr h1 1]

private lemma driftLaplacian_congr {α : Plane} {u v : Plane → ℝ} {x : Plane}
    (h : u =ᶠ[nhds x] v) :
    driftLaplacian α u x = driftLaplacian α v x := by
  simp only [driftLaplacian, laplacian_congr h, partialDeriv_congr h 0, partialDeriv_congr h 1]

private lemma partialDeriv_eq_deriv (i : Fin 2) {u : Plane → ℝ} {x : Plane}
    (hu : DifferentiableAt ℝ u x) :
    partialDeriv i u x = deriv (fun t : ℝ => u (x + t • eVec i)) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => x + t • eVec i) (eVec i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec i)).const_add x
  have hhu : HasFDerivAt u (fderiv ℝ u (x + (0 : ℝ) • eVec i)) (x + (0 : ℝ) • eVec i) := by
    simpa using hu.hasFDerivAt
  have hcomp := hhu.comp_hasDerivAt 0 hlin
  have hce : (u ∘ fun t : ℝ => x + t • eVec i) = fun t => u (x + t • eVec i) := rfl
  rw [hce] at hcomp
  simpa [partialDeriv, eVec] using hcomp.deriv.symm

private lemma partialDeriv_add {u v : Plane → ℝ} {x : Plane}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin 2) :
    partialDeriv i (fun y => u y + v y) x = partialDeriv i u x + partialDeriv i v x := by
  simp [partialDeriv, fderiv_fun_add hu hv]

private lemma partialDeriv_sub {u v : Plane → ℝ} {x : Plane}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin 2) :
    partialDeriv i (fun y => u y - v y) x = partialDeriv i u x - partialDeriv i v x := by
  simp [partialDeriv, fderiv_fun_sub hu hv]

private lemma partialDeriv_const_mul (c : ℝ) {u : Plane → ℝ} {x : Plane}
    (hu : DifferentiableAt ℝ u x) (i : Fin 2) :
    partialDeriv i (fun y => c * u y) x = c * partialDeriv i u x := by
  simp [partialDeriv, fderiv_const_mul hu]

private lemma partialDeriv_const (c : ℝ) (x : Plane) (i : Fin 2) :
    partialDeriv i (fun _ => c) x = 0 := by
  simp [partialDeriv]

private lemma partialDeriv_mul {u v : Plane → ℝ} {x : Plane}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin 2) :
    partialDeriv i (fun y => u y * v y) x =
      u x * partialDeriv i v x + v x * partialDeriv i u x := by
  have h := hu.hasFDerivAt.mul hv.hasFDerivAt
  have heq : (u * v) = fun y => u y * v y := rfl
  rw [← heq, partialDeriv_of_hasFDerivAt h i]
  simp [partialDeriv_eq_fderiv, smul_eq_mul]

private lemma partialDeriv_exp_mul (c : ℝ) {u : Plane → ℝ} {x : Plane}
    (hu : DifferentiableAt ℝ u x) (i : Fin 2) :
    partialDeriv i (fun y => Real.exp (c * u y)) x =
      Real.exp (c * u x) * (c * partialDeriv i u x) := by
  have hcu : HasFDerivAt (fun y => c * u y) (c • fderiv ℝ u x) x :=
    hu.hasFDerivAt.const_mul c
  have hexp := (Real.hasDerivAt_exp (c * u x)).comp_hasFDerivAt x hcu
  have heq : (Real.exp ∘ fun y => c * u y) = fun y => Real.exp (c * u y) := rfl
  rw [← heq, partialDeriv_of_hasFDerivAt hexp i]
  simp [partialDeriv_eq_fderiv, smul_eq_mul]

private lemma partialDeriv_coord (j i : Fin 2) (x : Plane) :
    partialDeriv i (fun y : Plane => y j) x = if j = i then 1 else 0 := by
  change partialDeriv i (projCLM j) x = _
  rw [partialDeriv_of_hasFDerivAt (projCLM j).hasFDerivAt i, projCLM_eVec]

private lemma partialDeriv_comm {u : Plane → ℝ} {x : Plane}
    (hu : ContDiffAt ℝ 2 u x) :
    partialDeriv 0 (partialDeriv 1 u) x = partialDeriv 1 (partialDeriv 0 u) x := by
  have hsymm := hu.isSymmSndFDerivAt (by norm_num)
  have hfd1 : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) x := hfd1.differentiableAt (by norm_num)
  have h01 : partialDeriv 0 (partialDeriv 1 u) x =
      fderiv ℝ (fderiv ℝ u) x (eVec 0) (eVec 1) := by
    have hclm := (ContinuousLinearMap.apply ℝ ℝ (eVec 1)).hasFDerivAt.comp x hfd.hasFDerivAt
    have heq : (ContinuousLinearMap.apply ℝ ℝ (eVec 1) ∘ fderiv ℝ u) = partialDeriv 1 u := rfl
    rw [← heq, partialDeriv_of_hasFDerivAt hclm 0]
    rfl
  have h10 : partialDeriv 1 (partialDeriv 0 u) x =
      fderiv ℝ (fderiv ℝ u) x (eVec 1) (eVec 0) := by
    have hclm := (ContinuousLinearMap.apply ℝ ℝ (eVec 0)).hasFDerivAt.comp x hfd.hasFDerivAt
    have heq : (ContinuousLinearMap.apply ℝ ℝ (eVec 0) ∘ fderiv ℝ u) = partialDeriv 0 u := rfl
    rw [← heq, partialDeriv_of_hasFDerivAt hclm 1]
    rfl
  rw [h01, h10, hsymm.eq]

private lemma laplacian_add {u v : Plane → ℝ} {x : Plane}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    laplacian (fun y => u y + v y) x = laplacian u x + laplacian v x := by
  have hdu : ∀ᶠ y in nhds x, DifferentiableAt ℝ u y :=
    (hu.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)
  have hdv : ∀ᶠ y in nhds x, DifferentiableAt ℝ v y :=
    (hv.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)
  have heq : ∀ i, partialDeriv i (fun y => u y + v y) =ᶠ[nhds x]
      fun y => partialDeriv i u y + partialDeriv i v y := fun i =>
    (hdu.and hdv).mono fun _ ⟨h1, h2⟩ => partialDeriv_add h1 h2 i
  simp only [laplacian, partialDeriv_congr (heq 0) 0, partialDeriv_congr (heq 1) 1,
    partialDeriv_add (partialDeriv_differentiableAt hu 0) (partialDeriv_differentiableAt hv 0) 0,
    partialDeriv_add (partialDeriv_differentiableAt hu 1) (partialDeriv_differentiableAt hv 1) 1]
  ring

private lemma laplacian_sub {u v : Plane → ℝ} {x : Plane}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    laplacian (fun y => u y - v y) x = laplacian u x - laplacian v x := by
  have hdu : ∀ᶠ y in nhds x, DifferentiableAt ℝ u y :=
    (hu.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)
  have hdv : ∀ᶠ y in nhds x, DifferentiableAt ℝ v y :=
    (hv.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)
  have heq : ∀ i, partialDeriv i (fun y => u y - v y) =ᶠ[nhds x]
      fun y => partialDeriv i u y - partialDeriv i v y := fun i =>
    (hdu.and hdv).mono fun _ ⟨h1, h2⟩ => partialDeriv_sub h1 h2 i
  simp only [laplacian, partialDeriv_congr (heq 0) 0, partialDeriv_congr (heq 1) 1,
    partialDeriv_sub (partialDeriv_differentiableAt hu 0) (partialDeriv_differentiableAt hv 0) 0,
    partialDeriv_sub (partialDeriv_differentiableAt hu 1) (partialDeriv_differentiableAt hv 1) 1]
  ring

private lemma laplacian_const_mul (c : ℝ) {u : Plane → ℝ} {x : Plane}
    (hu : ContDiffAt ℝ 2 u x) :
    laplacian (fun y => c * u y) x = c * laplacian u x := by
  have hdu : ∀ᶠ y in nhds x, DifferentiableAt ℝ u y :=
    (hu.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)
  have heq : ∀ i, partialDeriv i (fun y => c * u y) =ᶠ[nhds x]
      fun y => c * partialDeriv i u y := fun i =>
    hdu.mono fun _ hy => partialDeriv_const_mul c hy i
  simp only [laplacian, partialDeriv_congr (heq 0) 0, partialDeriv_congr (heq 1) 1,
    partialDeriv_const_mul c (partialDeriv_differentiableAt hu 0) 0,
    partialDeriv_const_mul c (partialDeriv_differentiableAt hu 1) 1]
  ring

private lemma laplacian_const (c : ℝ) (x : Plane) :
    laplacian (fun _ => c) x = 0 := by
  have h0 : partialDeriv 0 (fun _ => c) = fun _ => 0 := funext fun y => partialDeriv_const c y 0
  have h1 : partialDeriv 1 (fun _ => c) = fun _ => 0 := funext fun y => partialDeriv_const c y 1
  simp [laplacian, h0, h1, partialDeriv_const]

private lemma laplacian_mul {u v : Plane → ℝ} {x : Plane}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    laplacian (fun y => u y * v y) x =
      u x * laplacian v x + v x * laplacian u x +
        2 * (partialDeriv 0 u x * partialDeriv 0 v x +
             partialDeriv 1 u x * partialDeriv 1 v x) := by
  have hdu : ∀ᶠ y in nhds x, DifferentiableAt ℝ u y :=
    (hu.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)
  have hdv : ∀ᶠ y in nhds x, DifferentiableAt ℝ v y :=
    (hv.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)
  have hstep : ∀ i, partialDeriv i (partialDeriv i (fun y => u y * v y)) x =
      u x * partialDeriv i (partialDeriv i v) x +
      v x * partialDeriv i (partialDeriv i u) x +
      2 * (partialDeriv i u x * partialDeriv i v x) := by
    intro i
    have heq : partialDeriv i (fun y => u y * v y) =ᶠ[nhds x]
        fun y => u y * partialDeriv i v y + v y * partialDeriv i u y :=
      (hdu.and hdv).mono fun _ ⟨h1, h2⟩ => partialDeriv_mul h1 h2 i
    rw [partialDeriv_congr heq i]
    have hd1 : DifferentiableAt ℝ (fun y => u y * partialDeriv i v y) x :=
      (hu.differentiableAt (by norm_num)).mul (partialDeriv_differentiableAt hv i)
    have hd2 : DifferentiableAt ℝ (fun y => v y * partialDeriv i u y) x :=
      (hv.differentiableAt (by norm_num)).mul (partialDeriv_differentiableAt hu i)
    rw [partialDeriv_add hd1 hd2 i,
      partialDeriv_mul (hu.differentiableAt (by norm_num)) (partialDeriv_differentiableAt hv i) i,
      partialDeriv_mul (hv.differentiableAt (by norm_num)) (partialDeriv_differentiableAt hu i) i]
    ring
  simp only [laplacian, hstep 0, hstep 1]
  ring

private lemma driftLaplacian_mul {α : Plane} {u v : Plane → ℝ} {x : Plane}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    driftLaplacian α (fun y => u y * v y) x =
      u x * driftLaplacian α v x + v x * driftLaplacian α u x +
        2 * (partialDeriv 0 u x * partialDeriv 0 v x +
             partialDeriv 1 u x * partialDeriv 1 v x) := by
  have hd0 := partialDeriv_mul (hu.differentiableAt (by norm_num))
    (hv.differentiableAt (by norm_num)) 0
  have hd1 := partialDeriv_mul (hu.differentiableAt (by norm_num))
    (hv.differentiableAt (by norm_num)) 1
  simp only [driftLaplacian, laplacian_mul hu hv, hd0, hd1]
  ring

private lemma driftLaplacian_exp_mul (α : Plane) (c : ℝ) {u : Plane → ℝ} {x : Plane}
    (hu : ContDiffAt ℝ 2 u x) :
    driftLaplacian α (fun y => Real.exp (c * u y)) x =
      Real.exp (c * u x) * (c * driftLaplacian α u x +
        c ^ 2 * (partialDeriv 0 u x ^ 2 + partialDeriv 1 u x ^ 2)) := by
  have hdu : ∀ᶠ y in nhds x, DifferentiableAt ℝ u y :=
    (hu.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)
  have hux : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hexp_diff : DifferentiableAt ℝ (fun y => Real.exp (c * u y)) x :=
    (hux.const_mul c).exp
  have hstep : ∀ i, partialDeriv i (partialDeriv i (fun y => Real.exp (c * u y))) x =
      Real.exp (c * u x) * (c * partialDeriv i (partialDeriv i u) x +
        c ^ 2 * partialDeriv i u x ^ 2) := by
    intro i
    have heq : partialDeriv i (fun y => Real.exp (c * u y)) =ᶠ[nhds x]
        fun y => Real.exp (c * u y) * (c * partialDeriv i u y) :=
      hdu.mono fun _ hy => partialDeriv_exp_mul c hy i
    rw [partialDeriv_congr heq i,
      partialDeriv_mul hexp_diff ((partialDeriv_differentiableAt hu i).const_mul c) i,
      partialDeriv_exp_mul c hux i,
      partialDeriv_const_mul c (partialDeriv_differentiableAt hu i) i]
    ring
  simp only [driftLaplacian, laplacian, hstep 0, hstep 1,
    partialDeriv_exp_mul c hux 0, partialDeriv_exp_mul c hux 1]
  ring

private lemma driftLaplacian_alpha0_gauge {v : Plane → ℝ} {x : Plane}
    (hv : ContDiffAt ℝ 2 v x) :
    driftLaplacian alpha0 (fun y => Real.exp (-y 0) * v y) x =
      Real.exp (-x 0) * (laplacian v x - v x) := by
  have he : ContDiffAt ℝ 2 (fun y : Plane => Real.exp ((-1 : ℝ) * y 0)) x :=
    (contDiffAt_const.mul (contDiff_coord 0).contDiffAt).exp
  have hEq : (fun y : Plane => Real.exp (-y 0) * v y) =
      (fun y : Plane => Real.exp ((-1 : ℝ) * y 0) * v y) := by
    ext y; ring_nf
  rw [hEq, driftLaplacian_mul he hv]
  have hde := driftLaplacian_exp_mul alpha0 (-1) (contDiff_coord 0).contDiffAt (x := x)
  have h00 : partialDeriv 0 (fun y : Plane => y 0) = fun _ => 1 := by
    ext y; simp [partialDeriv_coord]
  have h10 : partialDeriv 1 (fun y : Plane => y 0) = fun _ => 0 := by
    ext y; simp [partialDeriv_coord]
  have hlap0 : laplacian (fun y : Plane => y 0) x = 0 := by
    simp [laplacian, h00, h10, partialDeriv_const]
  have hd_coord0 : driftLaplacian alpha0 (fun y : Plane => y 0) x = 2 := by
    simp [driftLaplacian, hlap0, h00, h10, alpha0_zero, alpha0_one]
  have hpe0 : partialDeriv 0 (fun y : Plane => Real.exp ((-1 : ℝ) * y 0)) x =
      -Real.exp (-x 0) := by
    rw [partialDeriv_exp_mul (-1) (differentiableAt_coord 0 x) 0, h00]
    ring_nf
  have hpe1 : partialDeriv 1 (fun y : Plane => Real.exp ((-1 : ℝ) * y 0)) x = 0 := by
    rw [partialDeriv_exp_mul (-1) (differentiableAt_coord 0 x) 1, h10]
    ring
  rw [hde, hd_coord0, h00, h10, hpe0, hpe1]
  simp only [driftLaplacian, alpha0_zero, alpha0_one]
  ring_nf

/-! ### 1D Second-Derivative Test and Maximum Principle -/

private lemma contDiffAt_deriv {f : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 1) f x) : ContDiffAt ℝ n (deriv f) x := by
  have heq : deriv f = fun t => fderiv ℝ f t 1 := funext fun t => by simp
  rw [heq]
  exact (hf.fderiv_right (by norm_cast)).clm_apply contDiffAt_const

private lemma localMin_secondDeriv_nonneg {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hmin : IsLocalMin f 0) :
    0 ≤ deriv (deriv f) 0 := by
  by_contra hneg
  push Not at hneg
  have hdf0 : deriv f 0 = 0 := hmin.deriv_eq_zero
  have hd1 : ContDiffAt ℝ 1 (deriv f) 0 := contDiffAt_deriv (n := 1) hf
  have hd2_cont : ContinuousAt (deriv (deriv f)) 0 :=
    (contDiffAt_deriv (n := 0) hd1).continuousAt
  have hd_diff : ∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ (deriv f) t :=
    (hd1.eventually (by norm_num)).mono fun _ ht => ht.differentiableAt (by norm_num)
  have hf_diff : ∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ f t :=
    (hf.eventually (by norm_num)).mono fun _ ht => ht.differentiableAt (by norm_num)
  have hneg_ev : ∀ᶠ t in nhds (0 : ℝ), deriv (deriv f) t < 0 :=
    hd2_cont.eventually (gt_mem_nhds hneg)
  rcases Metric.eventually_nhds_iff.mp (hmin.and (hd_diff.and (hf_diff.and hneg_ev))) with
    ⟨δ, hδ, hprop⟩
  have hpos : 0 < δ / 2 := half_pos hδ
  have hmem : ∀ t ∈ Set.Icc 0 (δ / 2), dist t 0 < δ := by
    intro t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  have hdf_strict : StrictAntiOn (deriv f) (Set.Icc 0 (δ / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 (δ / 2))
      (fun t ht => (hprop (hmem t ht)).2.1.continuousAt.continuousWithinAt)
      (fun t ht => (hprop (hmem t (interior_subset ht))).2.2.2)
  have hf_strict : StrictAntiOn f (Set.Icc 0 (δ / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 (δ / 2))
      (fun t ht => (hprop (hmem t ht)).2.2.1.continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        have hlt := hdf_strict (Set.left_mem_Icc.mpr hpos.le) ⟨ht.1.le, ht.2.le⟩ ht.1
        rwa [hdf0] at hlt)
  have hlt : f (δ / 2) < f 0 :=
    hf_strict (Set.left_mem_Icc.mpr hpos.le) (Set.right_mem_Icc.mpr hpos.le) hpos
  have hge : f 0 ≤ f (δ / 2) := (hprop (hmem (δ / 2) (Set.right_mem_Icc.mpr hpos.le))).1
  linarith

private lemma localMin_secondPartial_nonneg {v : Plane → ℝ} {x : Plane}
    (hv : ContDiffAt ℝ 2 v x) (hmin : IsLocalMin v x) (i : Fin 2) :
    0 ≤ partialDeriv i (partialDeriv i v) x := by
  let g : ℝ → ℝ := fun t => v (x + t • eVec i)
  have hline : ContDiff ℝ 2 (fun t : ℝ => x + t • eVec i) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hv0 : ContDiffAt ℝ 2 v (x + (0 : ℝ) • eVec i) := by simpa using hv
  have hg : ContDiffAt ℝ 2 g 0 := hv0.comp 0 hline.contDiffAt
  have hgmin : IsLocalMin g 0 := by
    have hcont : ContinuousAt (fun t : ℝ => x + t • eVec i) 0 := hline.continuous.continuousAt
    have hm0 : IsLocalMin v ((fun t : ℝ => x + t • eVec i) 0) := by simpa using hmin
    exact IsLocalMin.comp_continuous (g := fun t : ℝ => x + t • eVec i) hm0 hcont
  have hv_diff : ∀ᶠ y in nhds x, DifferentiableAt ℝ v y :=
    (hv.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)
  have hdg : deriv g =ᶠ[nhds (0 : ℝ)] fun t => partialDeriv i v (x + t • eVec i) := by
    have hcont : ContinuousAt (fun t : ℝ => x + t • eVec i) 0 := hline.continuous.continuousAt
    have h0 : ∀ᶠ y in nhds (x + (0 : ℝ) • eVec i), DifferentiableAt ℝ v y := by
      simpa using hv_diff
    filter_upwards [hcont.eventually h0] with t ht
    have hl : HasDerivAt (fun s : ℝ => x + s • eVec i) (eVec i) t := by
      simpa using ((hasDerivAt_id t).smul_const (eVec i)).const_add x
    exact (ht.hasFDerivAt.comp_hasDerivAt t hl).deriv
  have hd2g : deriv (deriv g) 0 = partialDeriv i (partialDeriv i v) x := by
    rw [hdg.deriv_eq]
    exact (partialDeriv_eq_deriv i (partialDeriv_differentiableAt hv i)).symm
  rw [← hd2g]
  exact localMin_secondDeriv_nonneg hg hgmin

private lemma helmholtz_min_principle {R : ℝ} (hR : 0 < R) {v : Plane → ℝ}
    (hcont : ContinuousOn v (Metric.closedBall 0 R))
    (hc2 : ContDiffOn ℝ 2 v (Metric.ball 0 R))
    (hpde : ∀ x ∈ Metric.ball 0 R, laplacian v x - v x ≤ 0)
    (hbdy : ∀ y ∈ Metric.sphere 0 R, 0 ≤ v y) :
    ∀ x ∈ Metric.closedBall 0 R, 0 ≤ v x := by
  have hne : (Metric.closedBall (0 : Plane) R).Nonempty :=
    Metric.nonempty_closedBall.mpr hR.le
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    (isCompact_closedBall (0 : Plane) R).exists_isMinOn hne hcont
  intro x hx
  have hle : v x₀ ≤ v x := hx₀_min hx
  suffices h0 : 0 ≤ v x₀ by linarith
  by_contra hneg
  push Not at hneg
  have hx₀_ball : x₀ ∈ Metric.ball 0 R := by
    rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hx₀_mem) with hlt | heq
    · exact Metric.mem_ball.mpr hlt
    · exfalso
      have : 0 ≤ v x₀ := hbdy x₀ (Metric.mem_sphere.mpr heq)
      linarith
  have hloc : IsLocalMin v x₀ :=
    hx₀_min.isLocalMin (Metric.closedBall_mem_nhds_of_mem hx₀_ball)
  have hvc2 : ContDiffAt ℝ 2 v x₀ := hc2.contDiffAt (Metric.isOpen_ball.mem_nhds hx₀_ball)
  have h00 := localMin_secondPartial_nonneg hvc2 hloc 0
  have h11 := localMin_secondPartial_nonneg hvc2 hloc 1
  have hlp : 0 ≤ laplacian v x₀ := by simp [laplacian]; linarith
  have := hpde x₀ hx₀_ball
  linarith

private lemma helmholtz_abs_bound {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) {v : Plane → ℝ}
    (hcont : ContinuousOn v (Metric.closedBall 0 R))
    (hc2 : ContDiffOn ℝ 2 v (Metric.ball 0 R))
    (hpde : ∀ x ∈ Metric.ball 0 R, laplacian v x = v x)
    (hbdy : ∀ y ∈ Metric.sphere 0 R, |v y| ≤ M) :
    ∀ x ∈ Metric.closedBall 0 R, |v x| ≤ M := by
  have hup : ∀ x ∈ Metric.closedBall 0 R, 0 ≤ M - v x :=
    helmholtz_min_principle hR (continuousOn_const.sub hcont) (contDiffOn_const.sub hc2)
      (fun x hx => by
        have hvc := hc2.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
        rw [laplacian_sub contDiffAt_const hvc, laplacian_const, hpde x hx]
        linarith)
      (fun y hy => by linarith [(abs_le.mp (hbdy y hy)).2])
  have hlo : ∀ x ∈ Metric.closedBall 0 R, 0 ≤ M + v x :=
    helmholtz_min_principle hR (continuousOn_const.add hcont) (contDiffOn_const.add hc2)
      (fun x hx => by
        have hvc := hc2.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
        rw [laplacian_add contDiffAt_const hvc, laplacian_const, hpde x hx]
        linarith)
      (fun y hy => by linarith [(abs_le.mp (hbdy y hy)).1])
  intro x hx
  exact abs_le.mpr ⟨by linarith [hlo x hx], by linarith [hup x hx]⟩

private lemma driftLaplacian_unique {R : ℝ} (hR : 0 < R) {u₁ u₂ : Plane → ℝ}
    (hc₁ : ContinuousOn u₁ (Metric.closedBall 0 R))
    (hc₂ : ContinuousOn u₂ (Metric.closedBall 0 R))
    (hh₁ : IsLHarmonic alpha0 (Metric.ball 0 R) u₁)
    (hh₂ : IsLHarmonic alpha0 (Metric.ball 0 R) u₂)
    (hbdy : ∀ y ∈ Metric.sphere 0 R, u₁ y = u₂ y) :
    ∀ x ∈ Metric.closedBall 0 R, u₁ x = u₂ x := by
  let v : Plane → ℝ := fun x => Real.exp (x 0) * (u₁ x - u₂ x)
  have hvc : ContinuousOn v (Metric.closedBall 0 R) :=
    ((Real.continuous_exp.comp (contDiff_coord 0).continuous).continuousOn).mul (hc₁.sub hc₂)
  have hvc2 : ContDiffOn ℝ 2 v (Metric.ball 0 R) :=
    ((contDiff_coord 0).exp.contDiffOn).mul (hh₁.1.sub hh₂.1)
  have hvpde : ∀ x ∈ Metric.ball 0 R, laplacian v x = v x := by
    intro x hx
    have h1 := hh₁.1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    have h2 := hh₂.1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    have hvx := hvc2.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    have hdiff : driftLaplacian alpha0 (fun y => u₁ y - u₂ y) x = 0 := by
      simp only [driftLaplacian, laplacian_sub h1 h2,
        partialDeriv_sub (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num)) 0,
        partialDeriv_sub (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num)) 1]
      have e1 := hh₁.2 x hx
      have e2 := hh₂.2 x hx
      simp only [driftLaplacian] at e1 e2
      linarith
    have hback : (fun y => Real.exp (-y 0) * v y) = (fun y => u₁ y - u₂ y) := by
      ext y; simp [v, ← mul_assoc, ← Real.exp_add]
    have hg := driftLaplacian_alpha0_gauge hvx
    rw [hback, hdiff] at hg
    have hpos : 0 < Real.exp (-x 0) := Real.exp_pos _
    nlinarith
  have hvb : ∀ y ∈ Metric.sphere 0 R, |v y| ≤ 0 := fun y hy => by
    simp [v, hbdy y hy]
  intro x hx
  have hv0 : v x = 0 := abs_nonpos_iff.mp (helmholtz_abs_bound hR le_rfl hvc hvc2 hvpde hvb x hx)
  have hpos : 0 < Real.exp (x 0) := Real.exp_pos _
  nlinarith [show Real.exp (x 0) * (u₁ x - u₂ x) = 0 from hv0]

/-! ### Section 2: Open disks are bounded simply connected Jordan domains -/

private lemma isBoundedJordanDomain_ball {R : ℝ} (hR : 0 < R) :
    IsBoundedJordanDomain (Metric.ball (0 : Plane) R) := by
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, Metric.nonempty_ball.mpr hR,
    (convex_ball (0 : Plane) R).isPreconnected, ?_, ?_⟩
  · have hne : (Metric.ball (0 : Plane) R).Nonempty := Metric.nonempty_ball.mpr hR
    have : ContractibleSpace (Metric.ball (0 : Plane) R) :=
      (convex_ball (0 : Plane) R).contractibleSpace hne
    exact inferInstance
  · rw [frontier_ball (0 : Plane) hR.ne']
    let toF : Metric.sphere (0 : Plane) 1 → Metric.sphere (0 : Plane) R :=
      fun x => ⟨R • (x : Plane), by
        have hx : ‖(x : Plane)‖ = 1 := by simp [← dist_zero_right, Metric.mem_sphere.mp x.2]
        simp [norm_smul, Real.norm_of_nonneg hR.le, hx]⟩
    let invF : Metric.sphere (0 : Plane) R → Metric.sphere (0 : Plane) 1 :=
      fun y => ⟨R⁻¹ • (y : Plane), by
        have hy : ‖(y : Plane)‖ = R := by simp [← dist_zero_right, Metric.mem_sphere.mp y.2]
        simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hy, inv_mul_cancel₀ hR.ne']⟩
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := fun x => Subtype.ext (by simp [toF, invF, smul_smul, inv_mul_cancel₀ hR.ne'])
      right_inv := fun y => Subtype.ext (by simp [toF, invF, smul_smul, mul_inv_cancel₀ hR.ne'])
      continuous_toFun := Continuous.subtype_mk
        (f := fun x : Metric.sphere (0 : Plane) 1 => R • (x : Plane))
        (by fun_prop) _
      continuous_invFun := Continuous.subtype_mk
        (f := fun y : Metric.sphere (0 : Plane) R => R⁻¹ • (y : Plane))
        (by fun_prop) _
    }⟩

/-! ### Section 3: Modified Bessel functions and Helmholtz modes -/

private lemma hasDerivAt_tsum_of_lip {f f' : ℕ → ℝ → ℝ} {M : ℕ → ℝ}
    {s r : ℝ} (hr : 0 < r)
    (hM_nn : ∀ k, 0 ≤ M k) (hM_sum : Summable M)
    (hf_sum : ∀ t ∈ Metric.ball s r, Summable fun k => f k t)
    (hf'_sum : Summable fun k => f' k s)
    (hderiv : ∀ k, ∀ t ∈ Metric.ball s r, HasDerivAt (f k) (f' k t) t)
    (hlip : ∀ k, ∀ t ∈ Metric.ball s r, |f' k t - f' k s| ≤ M k * |t - s|) :
    HasDerivAt (fun t => ∑' k, f k t) (∑' k, f' k s) s := by
  rw [hasDerivAt_iff_isLittleO]
  have hrem : ∀ k, ∀ t ∈ Metric.ball s r,
      |f k t - f k s - (t - s) * f' k s| ≤ M k * |t - s| ^ 2 := by
    intro k t ht
    let g : ℝ → ℝ := fun u => f k u - f k s - (u - s) * f' k s
    have hgs : g s = 0 := by simp [g]
    have hgd : ∀ u ∈ Metric.ball s r, HasDerivAt g (f' k u - f' k s) u := by
      intro u hu
      have h1 : HasDerivAt (fun w => f k w - f k s) (f' k u) u :=
        (hderiv k u hu).sub_const (f k s)
      have h2 : HasDerivAt (fun w => (w - s) * f' k s) (1 * f' k s) u :=
        ((hasDerivAt_id u).sub_const s).mul_const (f' k s)
      have h3 := h1.fun_sub h2
      simpa [g] using h3
    have hseg : segment ℝ s t ⊆ Metric.ball s r :=
      (convex_ball s r).segment_subset (Metric.mem_ball_self hr) ht
    have hbd : ∀ u ∈ segment ℝ s t, ‖f' k u - f' k s‖ ≤ M k * |t - s| := by
      intro u hu
      rw [Real.norm_eq_abs]
      have hus : |u - s| ≤ |t - s| := by
        rw [segment_eq_image] at hu
        rcases hu with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        have : (1 - θ) • s + θ • t - s = θ * (t - s) := by simp [smul_eq_mul]; ring
        rw [this, abs_mul, abs_of_nonneg hθ0]
        exact mul_le_of_le_one_left (abs_nonneg _) hθ1
      exact (hlip k u (hseg hu)).trans (mul_le_mul_of_nonneg_left hus (hM_nn k))
    have hmv := (convex_segment s t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hgd u (hseg hu)).hasDerivWithinAt) hbd
      (left_mem_segment ℝ s t) (right_mem_segment ℝ s t)
    simp only [g, hgs, sub_zero, Real.norm_eq_abs] at hmv
    nlinarith [hmv, sq |t - s|]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set S := ∑' k, M k
  have hS : 0 ≤ S := tsum_nonneg hM_nn
  refine Metric.eventually_nhds_iff.mpr ⟨min r (c / (S + 1)),
    lt_min hr (div_pos hc (by linarith)), fun t ht => ?_⟩
  have htb : t ∈ Metric.ball s r := Metric.mem_ball.mpr (lt_of_lt_of_le ht (min_le_left _ _))
  have htc : |t - s| < c / (S + 1) := by
    simpa [Real.dist_eq] using lt_of_lt_of_le ht (min_le_right _ _)
  have hdiff : (∑' k, f k t) - (∑' k, f k s) - (t - s) • (∑' k, f' k s) =
      ∑' k, (f k t - f k s - (t - s) * f' k s) := by
    have h1 := (hf_sum t htb).tsum_sub (hf_sum s (Metric.mem_ball_self hr))
    have h2 : (t - s) • (∑' k, f' k s) = ∑' k, (t - s) * f' k s := by
      simp [smul_eq_mul, tsum_mul_left]
    rw [h2, ← h1]
    exact (((hf_sum t htb).sub (hf_sum s (Metric.mem_ball_self hr))).tsum_sub
      (hf'_sum.mul_left (t - s))).symm
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs]
  have hsum_rem : Summable fun k => M k * |t - s| ^ 2 := hM_sum.mul_right _
  have habs_sum : Summable fun k => |f k t - f k s - (t - s) * f' k s| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => hrem k t htb) hsum_rem
  have hle : |∑' k, (f k t - f k s - (t - s) * f' k s)| ≤ ∑' k, (M k * |t - s| ^ 2) := by
    have h1 : ‖∑' k, (f k t - f k s - (t - s) * f' k s)‖ ≤
        ∑' k, ‖f k t - f k s - (t - s) * f' k s‖ :=
      norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using habs_sum)
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans (habs_sum.tsum_le_tsum (fun k => hrem k t htb) hsum_rem)
  rw [tsum_mul_right] at hle
  have h1 : (S + 1) * |t - s| ≤ c := by
    have := (lt_div_iff₀ (show 0 < S + 1 by linarith)).mp htc
    linarith
  nlinarith [hle, abs_nonneg (t - s), sq_nonneg (t - s)]

private lemma hasFDerivAt_tsum_plane {f f0 f1 : ℕ → Plane → ℝ} {M : ℕ → ℝ}
    {x₀ : Plane} {r : ℝ} (hr : 0 < r)
    (hM_nn : ∀ k, 0 ≤ M k) (hM_sum : Summable M)
    (hf_sum : ∀ x ∈ Metric.ball x₀ r, Summable fun k => f k x)
    (hf0_sum : Summable fun k => f0 k x₀)
    (hf1_sum : Summable fun k => f1 k x₀)
    (hderiv : ∀ k, ∀ x ∈ Metric.ball x₀ r,
      HasFDerivAt (f k) (f0 k x • projCLM 0 + f1 k x • projCLM 1) x)
    (hlip0 : ∀ k, ∀ x ∈ Metric.ball x₀ r, |f0 k x - f0 k x₀| ≤ M k * ‖x - x₀‖)
    (hlip1 : ∀ k, ∀ x ∈ Metric.ball x₀ r, |f1 k x - f1 k x₀| ≤ M k * ‖x - x₀‖) :
    HasFDerivAt (fun x => ∑' k, f k x)
      ((∑' k, f0 k x₀) • projCLM 0 + (∑' k, f1 k x₀) • projCLM 1) x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ k, ∀ h : Plane, ‖h‖ < r →
      |f k (x₀ + h) - f k x₀ - (f0 k x₀ * h 0 + f1 k x₀ * h 1)| ≤ 2 * M k * ‖h‖ ^ 2 := by
    intro k h hh
    let L₀ : Plane →L[ℝ] ℝ := f0 k x₀ • projCLM 0 + f1 k x₀ • projCLM 1
    let g : Plane → ℝ := fun u => f k u - f k x₀ - L₀ (u - x₀)
    have hgx : g x₀ = 0 := by simp [g]
    have hgd : ∀ u ∈ Metric.ball x₀ r,
        HasFDerivAt g ((f0 k u - f0 k x₀) • projCLM 0 + (f1 k u - f1 k x₀) • projCLM 1) u := by
      intro u hu
      have h1 : HasFDerivAt (fun w => f k w - f k x₀)
          (f0 k u • projCLM 0 + f1 k u • projCLM 1) u :=
        (hderiv k u hu).sub_const (f k x₀)
      have h2 : HasFDerivAt (fun w => L₀ (w - x₀)) L₀ u := by
        have hcomp := L₀.hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const x₀)
        have hL : L₀.comp (ContinuousLinearMap.id ℝ Plane) = L₀ :=
          ContinuousLinearMap.comp_id L₀
        rw [hL] at hcomp
        exact hcomp
      have hLeq : (f0 k u • projCLM 0 + f1 k u • projCLM 1) - L₀ =
          (f0 k u - f0 k x₀) • projCLM 0 + (f1 k u - f1 k x₀) • projCLM 1 := by
        ext v
        simp [L₀, projCLM_apply, smul_eq_mul]
        ring
      rw [← hLeq]
      exact h1.fun_sub h2
    have hxh : x₀ + h ∈ Metric.ball x₀ r := by simpa [Metric.mem_ball, dist_eq_norm] using hh
    have hseg : segment ℝ x₀ (x₀ + h) ⊆ Metric.ball x₀ r :=
      (convex_ball x₀ r).segment_subset (Metric.mem_ball_self hr) hxh
    have hbd : ∀ u ∈ segment ℝ x₀ (x₀ + h),
        ‖(f0 k u - f0 k x₀) • projCLM 0 + (f1 k u - f1 k x₀) • projCLM 1‖ ≤
          2 * M k * ‖h‖ := by
      intro u hu
      have hux : ‖u - x₀‖ ≤ ‖h‖ := by
        rw [segment_eq_image] at hu
        rcases hu with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        have : (1 - θ) • x₀ + θ • (x₀ + h) - x₀ = θ • h := by module
        rw [this, norm_smul, Real.norm_of_nonneg hθ0]
        exact mul_le_of_le_one_left (norm_nonneg _) hθ1
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg zero_le_two (hM_nn k)) (norm_nonneg h)) fun v => ?_
      have hval : ((f0 k u - f0 k x₀) • projCLM 0 + (f1 k u - f1 k x₀) • projCLM 1) v =
          (f0 k u - f0 k x₀) * v 0 + (f1 k u - f1 k x₀) * v 1 := by
        simp [projCLM_apply, smul_eq_mul]
      rw [hval, Real.norm_eq_abs]
      have h0 := (hlip0 k u (hseg hu)).trans (mul_le_mul_of_nonneg_left hux (hM_nn k))
      have h1 := (hlip1 k u (hseg hu)).trans (mul_le_mul_of_nonneg_left hux (hM_nn k))
      have hv0 : |v 0| ≤ ‖v‖ := norm_coord_le 0 v
      have hv1 : |v 1| ≤ ‖v‖ := norm_coord_le 1 v
      have hm0 := mul_le_mul h0 hv0 (abs_nonneg _) (mul_nonneg (hM_nn k) (norm_nonneg h))
      have hm1 := mul_le_mul h1 hv1 (abs_nonneg _) (mul_nonneg (hM_nn k) (norm_nonneg h))
      calc |(f0 k u - f0 k x₀) * v 0 + (f1 k u - f1 k x₀) * v 1|
          ≤ |(f0 k u - f0 k x₀) * v 0| + |(f1 k u - f1 k x₀) * v 1| := abs_add_le _ _
        _ = |f0 k u - f0 k x₀| * |v 0| + |f1 k u - f1 k x₀| * |v 1| := by simp [abs_mul]
        _ ≤ (M k * ‖h‖) * ‖v‖ + (M k * ‖h‖) * ‖v‖ := add_le_add hm0 hm1
        _ = 2 * M k * ‖h‖ * ‖v‖ := by ring
    have hmv := (convex_segment x₀ (x₀ + h)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun u hu => (hgd u (hseg hu)).hasFDerivWithinAt) hbd
      (left_mem_segment ℝ x₀ (x₀ + h)) (right_mem_segment ℝ x₀ (x₀ + h))
    rw [hgx, sub_zero, add_sub_cancel_left] at hmv
    have hgx' : g (x₀ + h) = f k (x₀ + h) - f k x₀ - (f0 k x₀ * h 0 + f1 k x₀ * h 1) := by
      simp [g, L₀, projCLM_apply, smul_eq_mul]
    rw [hgx', Real.norm_eq_abs] at hmv
    calc |f k (x₀ + h) - f k x₀ - (f0 k x₀ * h 0 + f1 k x₀ * h 1)|
        ≤ 2 * M k * ‖h‖ * ‖h‖ := hmv
      _ = 2 * M k * ‖h‖ ^ 2 := by ring
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set S := 2 * ∑' k, M k
  have hS : 0 ≤ S := mul_nonneg (by norm_num) (tsum_nonneg hM_nn)
  refine Metric.eventually_nhds_iff.mpr ⟨min r (c / (S + 1)),
    lt_min hr (div_pos hc (by linarith)), fun h hh => ?_⟩
  have hhr : ‖h‖ < r := by simpa [dist_zero_right] using lt_of_lt_of_le hh (min_le_left _ _)
  have hhc : ‖h‖ < c / (S + 1) := by
    simpa [dist_zero_right] using lt_of_lt_of_le hh (min_le_right _ _)
  have hxh : x₀ + h ∈ Metric.ball x₀ r := by simpa [Metric.mem_ball, dist_eq_norm] using hhr
  have hLsum : (∑' k, f0 k x₀) * h 0 + (∑' k, f1 k x₀) * h 1 =
      ∑' k, (f0 k x₀ * h 0 + f1 k x₀ * h 1) := by
    rw [← tsum_mul_right, ← tsum_mul_right, ← (hf0_sum.mul_right (h 0)).tsum_add
      (hf1_sum.mul_right (h 1))]
  have hdiff : (∑' k, f k (x₀ + h)) - (∑' k, f k x₀) -
      ((∑' k, f0 k x₀) • projCLM 0 + (∑' k, f1 k x₀) • projCLM 1) h =
      ∑' k, (f k (x₀ + h) - f k x₀ - (f0 k x₀ * h 0 + f1 k x₀ * h 1)) := by
    have hLapp : ((∑' k, f0 k x₀) • projCLM 0 + (∑' k, f1 k x₀) • projCLM 1) h =
        (∑' k, f0 k x₀) * h 0 + (∑' k, f1 k x₀) * h 1 := by
      simp [projCLM_apply, smul_eq_mul]
    rw [hLapp, hLsum]
    have h1 := (hf_sum (x₀ + h) hxh).tsum_sub (hf_sum x₀ (Metric.mem_ball_self hr))
    rw [← h1]
    exact (((hf_sum (x₀ + h) hxh).sub (hf_sum x₀ (Metric.mem_ball_self hr))).tsum_sub
      ((hf0_sum.mul_right (h 0)).add (hf1_sum.mul_right (h 1)))).symm
  rw [hdiff, Real.norm_eq_abs]
  have hsum_rem : Summable fun k => 2 * M k * ‖h‖ ^ 2 :=
    (hM_sum.mul_left 2).mul_right (‖h‖ ^ 2)
  have habs_sum : Summable fun k =>
      |f k (x₀ + h) - f k x₀ - (f0 k x₀ * h 0 + f1 k x₀ * h 1)| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => hrem k h hhr) hsum_rem
  have hle : |∑' k, (f k (x₀ + h) - f k x₀ - (f0 k x₀ * h 0 + f1 k x₀ * h 1))| ≤
      ∑' k, (2 * M k * ‖h‖ ^ 2) := by
    have hns : Summable fun k =>
        ‖f k (x₀ + h) - f k x₀ - (f0 k x₀ * h 0 + f1 k x₀ * h 1)‖ := by
      simpa only [Real.norm_eq_abs] using habs_sum
    have h1 := norm_tsum_le_tsum_norm hns
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans (habs_sum.tsum_le_tsum (fun k => hrem k h hhr) hsum_rem)
  have heqS : ∑' k, (2 * M k * ‖h‖ ^ 2) = S * ‖h‖ ^ 2 := by
    rw [tsum_mul_right, tsum_mul_left]
  rw [heqS] at hle
  have h1 : (S + 1) * ‖h‖ ≤ c := by
    have := (lt_div_iff₀ (show 0 < S + 1 by linarith)).mp hhc
    linarith
  nlinarith [hle, norm_nonneg h, sq_nonneg ‖h‖]

private lemma lip_mul {α β : Plane → ℝ} {S : Set Plane} {A A' B B' : ℝ}
    (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (ha_bd : ∀ x ∈ S, |α x| ≤ A) (hb_bd : ∀ x ∈ S, |β x| ≤ B)
    (ha_lip : ∀ x ∈ S, ∀ y ∈ S, |α x - α y| ≤ A' * ‖x - y‖)
    (hb_lip : ∀ x ∈ S, ∀ y ∈ S, |β x - β y| ≤ B' * ‖x - y‖) :
    ∀ x ∈ S, ∀ y ∈ S, |α x * β x - α y * β y| ≤ (A * B' + A' * B) * ‖x - y‖ := by
  intro x hx y hy
  have h1 : α x * β x - α y * β y = α x * (β x - β y) + (α x - α y) * β y := by ring
  rw [h1]
  calc |α x * (β x - β y) + (α x - α y) * β y|
      ≤ |α x * (β x - β y)| + |(α x - α y) * β y| := abs_add_le _ _
    _ = |α x| * |β x - β y| + |α x - α y| * |β y| := by simp [abs_mul]
    _ ≤ A * (B' * ‖x - y‖) + (A' * ‖x - y‖) * B := by
        have := mul_le_mul (ha_bd x hx) (hb_lip x hx y hy) (abs_nonneg _) hA
        have := mul_le_mul (ha_lip x hx y hy) (hb_bd y hy) (abs_nonneg _)
          (le_trans (abs_nonneg _) (ha_lip x hx y hy))
        linarith
    _ = (A * B' + A' * B) * ‖x - y‖ := by ring

private noncomputable def besselCoeff (n k : ℕ) : ℝ :=
  (4 ^ k * (k.factorial : ℝ) * ((n + k).factorial : ℝ))⁻¹

private lemma besselCoeff_pos (n k : ℕ) : 0 < besselCoeff n k := by
  unfold besselCoeff
  positivity

private lemma besselCoeff_antitone_n {m n : ℕ} (hmn : n ≤ m) (k : ℕ) :
    besselCoeff m k ≤ besselCoeff n k := by
  unfold besselCoeff
  refine inv_anti₀ (by positivity) ?_
  have hf : (n + k).factorial ≤ (m + k).factorial := Nat.factorial_le (by omega)
  have hfr : ((n + k).factorial : ℝ) ≤ ((m + k).factorial : ℝ) := by exact_mod_cast hf
  gcongr

private lemma besselCoeff_le_exp (n k : ℕ) :
    besselCoeff n k ≤ (4 ^ k * (k.factorial : ℝ))⁻¹ := by
  unfold besselCoeff
  refine inv_anti₀ (by positivity) ?_
  have h1 : (1 : ℝ) ≤ ((n + k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + k)
  nlinarith [show (0 : ℝ) < 4 ^ k * (k.factorial : ℝ) by positivity]

private lemma besselCoeff_deriv_rel (n k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * besselCoeff n (k + 1) = (4 : ℝ)⁻¹ * besselCoeff (n + 1) k := by
  unfold besselCoeff
  have hk : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  have hnk : n + (k + 1) = (n + 1) + k := by omega
  rw [hnk, hk, pow_succ]
  have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h3 : (((n + 1) + k).factorial : ℝ) ≠ 0 := by positivity
  field_simp

private lemma besselCoeff_ode_rel (n k : ℕ) :
    (4 : ℝ)⁻¹ * besselCoeff (n + 2) k + ((n + 1 : ℕ) : ℝ) * besselCoeff (n + 1) (k + 1) =
      besselCoeff n (k + 1) := by
  unfold besselCoeff
  have hk : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  have hnk2 : (n + 2) + k = n + (k + 1) + 1 := by omega
  have hnk1 : (n + 1) + (k + 1) = n + (k + 1) + 1 := by omega
  rw [hnk2, hnk1, hk, pow_succ]
  have hf : ((n + (k + 1) + 1).factorial : ℝ) =
      ((n + (k + 1) + 1 : ℕ) : ℝ) * ((n + (k + 1)).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (n + (k + 1))
  rw [hf]
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h3 : ((n + (k + 1)).factorial : ℝ) ≠ 0 := by positivity
  have h4 : ((n + (k + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsum : ((k + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) = ((n + (k + 1) + 1 : ℕ) : ℝ) := by
    push_cast; ring
  field_simp
  linarith

private noncomputable def besselTilde (n : ℕ) (s : ℝ) : ℝ :=
  ∑' k : ℕ, besselCoeff n k * s ^ k

private lemma summable_besselTilde (n : ℕ) (s : ℝ) :
    Summable fun k : ℕ => besselCoeff n k * s ^ k := by
  have hdom : Summable fun k : ℕ => (|s| / 4) ^ k / (k.factorial : ℝ) :=
    Real.summable_pow_div_factorial (|s| / 4)
  refine Summable.of_norm_bounded hdom fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (besselCoeff_pos n k), abs_pow]
  have hle := besselCoeff_le_exp n k
  have hpow : (|s| / 4) ^ k / (k.factorial : ℝ) =
      (4 ^ k * (k.factorial : ℝ))⁻¹ * |s| ^ k := by
    rw [div_pow]; field_simp
  rw [hpow]
  exact mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg s) k)

private lemma besselTilde_pos (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 < besselTilde n s := by
  have h0 : 0 < besselCoeff n 0 * s ^ 0 := by simpa using besselCoeff_pos n 0
  have hnn : ∀ k : ℕ, 0 ≤ besselCoeff n k * s ^ k := fun k =>
    mul_nonneg (besselCoeff_pos n k).le (pow_nonneg hs k)
  exact lt_of_lt_of_le h0 ((summable_besselTilde n s).le_tsum 0 fun k _ => hnn k)

private lemma besselTilde_mono (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    besselTilde n s ≤ besselTilde n t :=
  (summable_besselTilde n s).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst k) (besselCoeff_pos n k).le)
    (summable_besselTilde n t)

private lemma besselTilde_antitone_n {m n : ℕ} (hmn : n ≤ m) {s : ℝ} (hs : 0 ≤ s) :
    besselTilde m s ≤ besselTilde n s :=
  (summable_besselTilde m s).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_right (besselCoeff_antitone_n hmn k) (pow_nonneg hs k))
    (summable_besselTilde n s)

private lemma besselTilde_deriv_term (n : ℕ) (s : ℝ) :
    (∑' k : ℕ, ((k : ℝ) * besselCoeff n k) * s ^ (k - 1)) =
      (4 : ℝ)⁻¹ * besselTilde (n + 1) s := by
  have hsum : Summable fun k : ℕ => ((k : ℝ) * besselCoeff n k) * s ^ (k - 1) := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun k : ℕ => (((k + 1 : ℕ) : ℝ) * besselCoeff n (k + 1)) * s ^ (k + 1 - 1)) =
        fun k => (4 : ℝ)⁻¹ * (besselCoeff (n + 1) k * s ^ k) := by
      ext k; simp only [Nat.add_sub_cancel]; rw [besselCoeff_deriv_rel]; ring
    rw [heq]
    exact (summable_besselTilde (n + 1) s).mul_left (4 : ℝ)⁻¹
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.add_sub_cancel]
  have heq : (fun k : ℕ => (((k + 1 : ℕ) : ℝ) * besselCoeff n (k + 1)) * s ^ k) =
      fun k => (4 : ℝ)⁻¹ * (besselCoeff (n + 1) k * s ^ k) := by
    ext k; rw [besselCoeff_deriv_rel]; ring
  rw [heq, tsum_mul_left]
  rfl

private lemma pow_lip {k : ℕ} {B t s : ℝ} (hB : 0 ≤ B) (ht : |t| ≤ B) (hs : |s| ≤ B) :
    |t ^ k - s ^ k| ≤ (k : ℝ) * B ^ (k - 1) * |t - s| := by
  induction k with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ j =>
      have hsplit : t ^ (j + 2) - s ^ (j + 2) =
          t ^ (j + 1) * (t - s) + (t ^ (j + 1) - s ^ (j + 1)) * s := by ring
      rw [hsplit]
      have htpow : |t ^ (j + 1)| ≤ B ^ (j + 1) := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg t) ht _
      calc |t ^ (j + 1) * (t - s) + (t ^ (j + 1) - s ^ (j + 1)) * s|
          ≤ |t ^ (j + 1)| * |t - s| + |t ^ (j + 1) - s ^ (j + 1)| * |s| := by
              simpa [abs_mul] using abs_add_le (t ^ (j + 1) * (t - s))
                ((t ^ (j + 1) - s ^ (j + 1)) * s)
        _ ≤ B ^ (j + 1) * |t - s| +
              (((j + 1 : ℕ) : ℝ) * B ^ j * |t - s|) * B := by
              have h1 := mul_le_mul_of_nonneg_right htpow (abs_nonneg (t - s))
              have h2 := mul_le_mul ih hs (abs_nonneg s) (by positivity)
              simp only [Nat.add_sub_cancel] at h2
              linarith
        _ = ((j + 2 : ℕ) : ℝ) * B ^ (j + 1) * |t - s| := by
              push_cast; rw [pow_succ]; ring

private lemma besselCoeff_d2_summable (n : ℕ) (B : ℝ) :
    Summable fun k : ℕ =>
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) * besselCoeff n k * B ^ (k - 2) := by
  rw [← summable_nat_add_iff 2]
  have heq : (fun k : ℕ =>
      ((k + 2 : ℕ) : ℝ) * ((k + 2 - 1 : ℕ) : ℝ) * besselCoeff n (k + 2) * B ^ (k + 2 - 2)) =
      fun k => (16 : ℝ)⁻¹ * (besselCoeff (n + 2) k * B ^ k) := by
    ext k
    have h1 := besselCoeff_deriv_rel n (k + 1)
    have h2 := besselCoeff_deriv_rel (n + 1) k
    have hs1 : k + 2 - 1 = k + 1 := by omega
    have hs2 : k + 2 - 2 = k := by omega
    rw [hs1, hs2]
    calc ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * besselCoeff n (k + 2) * B ^ k
        = ((k + 1 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) * besselCoeff n (k + 2)) * B ^ k := by ring
      _ = ((k + 1 : ℕ) : ℝ) * ((4 : ℝ)⁻¹ * besselCoeff (n + 1) (k + 1)) * B ^ k := by rw [h1]
      _ = (4 : ℝ)⁻¹ * (((k + 1 : ℕ) : ℝ) * besselCoeff (n + 1) (k + 1)) * B ^ k := by ring
      _ = (4 : ℝ)⁻¹ * ((4 : ℝ)⁻¹ * besselCoeff (n + 2) k) * B ^ k := by rw [h2]
      _ = (16 : ℝ)⁻¹ * (besselCoeff (n + 2) k * B ^ k) := by ring
  rw [heq]
  exact (summable_besselTilde (n + 2) B).mul_left (16 : ℝ)⁻¹

private lemma besselCoeff_d1_summable (n : ℕ) (s : ℝ) :
    Summable fun k : ℕ => ((k : ℝ) * besselCoeff n k) * s ^ (k - 1) := by
  rw [← summable_nat_add_iff 1]
  have heq : (fun k : ℕ => (((k + 1 : ℕ) : ℝ) * besselCoeff n (k + 1)) * s ^ (k + 1 - 1)) =
      fun k => (4 : ℝ)⁻¹ * (besselCoeff (n + 1) k * s ^ k) := by
    ext k; rw [Nat.add_sub_cancel, besselCoeff_deriv_rel]; ring
  rw [heq]
  exact (summable_besselTilde (n + 1) s).mul_left (4 : ℝ)⁻¹

private lemma bessel_term_hasDerivAt (n k : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => besselCoeff n k * u ^ k)
      (((k : ℝ) * besselCoeff n k) * t ^ (k - 1)) t := by
  have hd : HasDerivAt (fun u : ℝ => besselCoeff n k * u ^ k)
      (besselCoeff n k * ((k : ℝ) * t ^ (k - 1))) t :=
    (hasDerivAt_pow k t).const_mul (besselCoeff n k)
  have heq : besselCoeff n k * ((k : ℝ) * t ^ (k - 1)) =
      ((k : ℝ) * besselCoeff n k) * t ^ (k - 1) := by ring
  exact heq ▸ hd

private lemma bessel_term_d1_lip (n k : ℕ) {B t s : ℝ} (hB : 0 ≤ B)
    (ht : |t| ≤ B) (hs : |s| ≤ B) :
    |((k : ℝ) * besselCoeff n k) * t ^ (k - 1) -
      ((k : ℝ) * besselCoeff n k) * s ^ (k - 1)| ≤
      ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * besselCoeff n k * B ^ (k - 2)) * |t - s| := by
  have hkc : 0 ≤ (k : ℝ) * besselCoeff n k :=
    mul_nonneg (Nat.cast_nonneg k) (besselCoeff_pos n k).le
  have hsub : k - 1 - 1 = k - 2 := by omega
  calc |((k : ℝ) * besselCoeff n k) * t ^ (k - 1) -
          ((k : ℝ) * besselCoeff n k) * s ^ (k - 1)|
      = ((k : ℝ) * besselCoeff n k) * |t ^ (k - 1) - s ^ (k - 1)| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hkc]
    _ ≤ ((k : ℝ) * besselCoeff n k) * (((k - 1 : ℕ) : ℝ) * B ^ (k - 1 - 1) * |t - s|) :=
          mul_le_mul_of_nonneg_left (pow_lip hB ht hs) hkc
    _ = ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * besselCoeff n k * B ^ (k - 2)) * |t - s| := by
          rw [hsub]; ring

private lemma hasDerivAt_besselTilde_aux (n : ℕ) (s B : ℝ) (hB : |s| + 1 ≤ B) :
    HasDerivAt (fun t : ℝ => ∑' k : ℕ, besselCoeff n k * t ^ k)
      (∑' k : ℕ, ((k : ℝ) * besselCoeff n k) * s ^ (k - 1)) s :=
  hasDerivAt_tsum_of_lip
    (f := fun k t => besselCoeff n k * t ^ k)
    (f' := fun k t => ((k : ℝ) * besselCoeff n k) * t ^ (k - 1))
    (M := fun k => (k : ℝ) * ((k - 1 : ℕ) : ℝ) * besselCoeff n k * B ^ (k - 2))
    (r := 1) zero_lt_one
    (fun k => mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg _)) (besselCoeff_pos n k).le)
      (pow_nonneg (le_trans (add_nonneg (abs_nonneg s) zero_le_one) hB) _))
    (besselCoeff_d2_summable n B)
    (fun t _ => summable_besselTilde n t)
    (besselCoeff_d1_summable n s)
    (fun k t _ => bessel_term_hasDerivAt n k t)
    (fun k t ht => bessel_term_d1_lip n k
      (le_trans (add_nonneg (abs_nonneg s) zero_le_one) hB)
      (by
        have h1 : |t - s| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at ht
        linarith [abs_sub_abs_le_abs_sub t s])
      (by linarith))

private lemma hasDerivAt_besselTilde (n : ℕ) (s : ℝ) :
    HasDerivAt (besselTilde n) ((4 : ℝ)⁻¹ * besselTilde (n + 1) s) s := by
  have heq : besselTilde n = fun t => ∑' k : ℕ, besselCoeff n k * t ^ k := rfl
  rw [heq, ← besselTilde_deriv_term n s]
  exact hasDerivAt_besselTilde_aux n s (|s| + 1) le_rfl

private lemma contDiff_besselTilde (n : ℕ) : ContDiff ℝ 2 (besselTilde n) := by
  have hcont : ∀ m, Continuous (besselTilde m) := fun m =>
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_besselTilde m s).continuousAt
  have hd1 : ∀ m, ContDiff ℝ 1 (besselTilde m) := fun m =>
    contDiff_one_iff_deriv.mpr
      ⟨fun s => (hasDerivAt_besselTilde m s).differentiableAt,
       by
         have heq : deriv (besselTilde m) = fun s => (4 : ℝ)⁻¹ * besselTilde (m + 1) s :=
           funext fun s => (hasDerivAt_besselTilde m s).deriv
         rw [heq]
         exact continuous_const.mul (hcont (m + 1))⟩
  have h2eq : (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := rfl
  rw [h2eq, contDiff_succ_iff_deriv]
  refine ⟨fun s => (hasDerivAt_besselTilde n s).differentiableAt, by simp, ?_⟩
  have heq : deriv (besselTilde n) = fun s => (4 : ℝ)⁻¹ * besselTilde (n + 1) s :=
    funext fun s => (hasDerivAt_besselTilde n s).deriv
  rw [heq]
  exact contDiff_const.mul (hd1 (n + 1))

private lemma besselTilde_ode (n : ℕ) (s : ℝ) :
    s * ((4 : ℝ)⁻¹ * besselTilde (n + 2) s) +
      ((n + 1 : ℕ) : ℝ) * besselTilde (n + 1) s = besselTilde n s := by
  have h1 : s * ((4 : ℝ)⁻¹ * besselTilde (n + 2) s) =
      ∑' k : ℕ, ((4 : ℝ)⁻¹ * besselCoeff (n + 2) k) * s ^ (k + 1) := by
    unfold besselTilde
    rw [← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext k; rw [pow_succ]; ring
  have h2 : ((n + 1 : ℕ) : ℝ) * besselTilde (n + 1) s =
      ((n + 1 : ℕ) : ℝ) * besselCoeff (n + 1) 0 +
        ∑' k : ℕ, (((n + 1 : ℕ) : ℝ) * besselCoeff (n + 1) (k + 1)) * s ^ (k + 1) := by
    unfold besselTilde
    rw [(summable_besselTilde (n + 1) s).tsum_eq_zero_add, mul_add, ← tsum_mul_left]
    simp [mul_assoc]
  have h3 : besselTilde n s =
      besselCoeff n 0 + ∑' k : ℕ, besselCoeff n (k + 1) * s ^ (k + 1) := by
    unfold besselTilde
    rw [(summable_besselTilde n s).tsum_eq_zero_add]
    simp
  have h0 : ((n + 1 : ℕ) : ℝ) * besselCoeff (n + 1) 0 = besselCoeff n 0 := by
    unfold besselCoeff
    have hf : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ n
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul, add_zero, hf]
    have h1' : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2' : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hs1 : Summable fun k : ℕ => ((4 : ℝ)⁻¹ * besselCoeff (n + 2) k) * s ^ (k + 1) := by
    have : (fun k : ℕ => ((4 : ℝ)⁻¹ * besselCoeff (n + 2) k) * s ^ (k + 1)) =
        fun k => (s * (4 : ℝ)⁻¹) * (besselCoeff (n + 2) k * s ^ k) := by
      ext k; rw [pow_succ]; ring
    rw [this]; exact (summable_besselTilde (n + 2) s).mul_left _
  have hs2 : Summable fun k : ℕ =>
      (((n + 1 : ℕ) : ℝ) * besselCoeff (n + 1) (k + 1)) * s ^ (k + 1) := by
    have h := (summable_nat_add_iff 1).mpr (summable_besselTilde (n + 1) s)
    simpa [mul_assoc] using h.mul_left ((n + 1 : ℕ) : ℝ)
  rw [h1, h2, h3, h0]
  have hadd := (hs1.tsum_add hs2).symm
  have hcomb : ∀ k : ℕ, ((4 : ℝ)⁻¹ * besselCoeff (n + 2) k) * s ^ (k + 1) +
      (((n + 1 : ℕ) : ℝ) * besselCoeff (n + 1) (k + 1)) * s ^ (k + 1) =
      besselCoeff n (k + 1) * s ^ (k + 1) := fun k => by
    rw [← add_mul, besselCoeff_ode_rel]
  simp_rw [hcomb] at hadd
  linarith

private lemma besselTilde_lip {n m : ℕ} (hnm : n ≤ m) {R r₀ : ℝ} (_hR : 0 ≤ R)
    (hr₀ : 0 ≤ r₀) (hrR : r₀ ≤ R) {x y : Plane}
    (hx : x ∈ Metric.closedBall 0 r₀) (hy : y ∈ Metric.closedBall 0 r₀) :
    |besselTilde m (‖x‖ ^ 2) - besselTilde m (‖y‖ ^ 2)| ≤
      (r₀ / 2) * besselTilde n (R ^ 2) * ‖x - y‖ := by
  have hxn : ‖x‖ ≤ r₀ := by simpa [Metric.mem_closedBall] using hx
  have hyn : ‖y‖ ≤ r₀ := by simpa [Metric.mem_closedBall] using hy
  have hseg : segment ℝ (‖y‖ ^ 2) (‖x‖ ^ 2) ⊆ Set.Icc 0 (R ^ 2) :=
    (convex_Icc 0 (R ^ 2)).segment_subset
      ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (hyn.trans hrR) 2⟩
      ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (hxn.trans hrR) 2⟩
  have hbd : ∀ t ∈ segment ℝ (‖y‖ ^ 2) (‖x‖ ^ 2),
      ‖(4 : ℝ)⁻¹ * besselTilde (m + 1) t‖ ≤ (4 : ℝ)⁻¹ * besselTilde n (R ^ 2) := by
    intro t ht
    have ht' := hseg ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (besselTilde_pos (m + 1) ht'.1).le)]
    exact mul_le_mul_of_nonneg_left
      ((besselTilde_antitone_n (by omega) ht'.1).trans (besselTilde_mono n ht'.1 ht'.2))
      (by positivity)
  have hmv := (convex_segment (‖y‖ ^ 2) (‖x‖ ^ 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hasDerivAt_besselTilde m t).hasDerivWithinAt) hbd
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  simp only [Real.norm_eq_abs] at hmv
  have hsq : |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ 2 * r₀ * ‖x - y‖ := by
    have : ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) := by ring
    rw [this, abs_mul, abs_of_nonneg (by positivity)]
    have hdiff : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
    exact mul_le_mul (by linarith) hdiff (abs_nonneg _) (by positivity)
  calc |besselTilde m (‖x‖ ^ 2) - besselTilde m (‖y‖ ^ 2)|
      ≤ (4 : ℝ)⁻¹ * besselTilde n (R ^ 2) * |‖x‖ ^ 2 - ‖y‖ ^ 2| := hmv
    _ ≤ (4 : ℝ)⁻¹ * besselTilde n (R ^ 2) * (2 * r₀ * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg (by positivity)
          (besselTilde_pos n (sq_nonneg R)).le)
    _ = (r₀ / 2) * besselTilde n (R ^ 2) * ‖x - y‖ := by ring

/-! ### Complex harmonic polynomials `harmRe` and `harmIm` -/

private noncomputable def toC (x : Plane) : ℂ := ⟨x 0, x 1⟩

private lemma norm_toC (x : Plane) : ‖toC x‖ = ‖x‖ := by
  have h1 : ‖toC x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, plane_sq_norm]
    simp [toC, sq]
  nlinarith [norm_nonneg (toC x), norm_nonneg x, sq_nonneg (‖toC x‖ - ‖x‖)]

private noncomputable def harmRe (n : ℕ) (x : Plane) : ℝ := ((toC x) ^ n).re

private noncomputable def harmIm (n : ℕ) (x : Plane) : ℝ := ((toC x) ^ n).im

private lemma harmRe_zero (x : Plane) : harmRe 0 x = 1 := by simp [harmRe]

private lemma harmIm_zero (x : Plane) : harmIm 0 x = 0 := by simp [harmIm]

private lemma harmRe_succ (n : ℕ) (x : Plane) :
    harmRe (n + 1) x = x 0 * harmRe n x - x 1 * harmIm n x := by
  simp [harmRe, harmIm, pow_succ, toC]; ring

private lemma harmIm_succ (n : ℕ) (x : Plane) :
    harmIm (n + 1) x = x 0 * harmIm n x + x 1 * harmRe n x := by
  simp [harmRe, harmIm, pow_succ, toC]; ring

private lemma abs_harmRe_le (n : ℕ) (x : Plane) : |harmRe n x| ≤ ‖x‖ ^ n := by
  have h := Complex.abs_re_le_norm ((toC x) ^ n)
  simpa [harmRe, norm_pow, norm_toC] using h

private lemma abs_harmIm_le (n : ℕ) (x : Plane) : |harmIm n x| ≤ ‖x‖ ^ n := by
  have h := Complex.abs_im_le_norm ((toC x) ^ n)
  simpa [harmIm, norm_pow, norm_toC] using h

private lemma toC_pow_lip (n : ℕ) {r₀ : ℝ} {x y : Plane}
    (hx : ‖x‖ ≤ r₀) (hy : ‖y‖ ≤ r₀) :
    ‖toC x ^ n - toC y ^ n‖ ≤ (n : ℝ) * r₀ ^ (n - 1) * ‖x - y‖ := by
  have hsub : ‖toC x - toC y‖ = ‖x - y‖ := by
    have : toC x - toC y = toC (x - y) := Complex.ext (by simp [toC]) (by simp [toC])
    rw [this, norm_toC]
  have hxr : ‖toC x‖ ≤ r₀ := by rwa [norm_toC]
  have hyr : ‖toC y‖ ≤ r₀ := by rwa [norm_toC]
  have hr₀ : 0 ≤ r₀ := le_trans (norm_nonneg x) hx
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simpa using hsub.le
    | succ j =>
      have hsplit : toC x ^ (j + 2) - toC y ^ (j + 2) =
          toC x ^ (j + 1) * (toC x - toC y) + (toC x ^ (j + 1) - toC y ^ (j + 1)) * toC y := by
        ring
      rw [hsplit]
      calc ‖toC x ^ (j + 1) * (toC x - toC y) +
              (toC x ^ (j + 1) - toC y ^ (j + 1)) * toC y‖
          ≤ ‖toC x ^ (j + 1) * (toC x - toC y)‖ +
              ‖(toC x ^ (j + 1) - toC y ^ (j + 1)) * toC y‖ := norm_add_le _ _
        _ = ‖toC x‖ ^ (j + 1) * ‖x - y‖ +
              ‖toC x ^ (j + 1) - toC y ^ (j + 1)‖ * ‖toC y‖ := by
            simp [norm_pow, hsub]
        _ ≤ r₀ ^ (j + 1) * ‖x - y‖ +
              (((j + 1 : ℕ) : ℝ) * r₀ ^ j * ‖x - y‖) * r₀ := by
            have ih' : ‖toC x ^ (j + 1) - toC y ^ (j + 1)‖ ≤
                ((j + 1 : ℕ) : ℝ) * r₀ ^ j * ‖x - y‖ := by simpa using ih
            gcongr
        _ = ((j + 2 : ℕ) : ℝ) * r₀ ^ (j + 1) * ‖x - y‖ := by
            push_cast; rw [pow_succ]; ring

private lemma harmRe_lip (n : ℕ) {r₀ : ℝ} {x y : Plane}
    (hx : x ∈ Metric.closedBall 0 r₀) (hy : y ∈ Metric.closedBall 0 r₀) :
    |harmRe n x - harmRe n y| ≤ (n : ℝ) * r₀ ^ (n - 1) * ‖x - y‖ := by
  have h1 : |harmRe n x - harmRe n y| = |(toC x ^ n - toC y ^ n).re| := by
    simp [harmRe]
  rw [h1]
  exact (Complex.abs_re_le_norm _).trans (toC_pow_lip n (by simpa using hx) (by simpa using hy))

private lemma harmIm_lip (n : ℕ) {r₀ : ℝ} {x y : Plane}
    (hx : x ∈ Metric.closedBall 0 r₀) (hy : y ∈ Metric.closedBall 0 r₀) :
    |harmIm n x - harmIm n y| ≤ (n : ℝ) * r₀ ^ (n - 1) * ‖x - y‖ := by
  have h1 : |harmIm n x - harmIm n y| = |(toC x ^ n - toC y ^ n).im| := by
    simp [harmIm]
  rw [h1]
  exact (Complex.abs_im_le_norm _).trans (toC_pow_lip n (by simpa using hx) (by simpa using hy))

private lemma contDiff_harmRe_harmIm (n : ℕ) :
    ContDiff ℝ 2 (harmRe n) ∧ ContDiff ℝ 2 (harmIm n) := by
  induction n with
  | zero =>
    exact ⟨by simpa [funext harmRe_zero] using contDiff_const,
           by simpa [funext harmIm_zero] using contDiff_const⟩
  | succ m ih =>
    exact ⟨by
        have h : harmRe (m + 1) = fun x => x 0 * harmRe m x - x 1 * harmIm m x :=
          funext (harmRe_succ m)
        rw [h]
        exact ((contDiff_coord 0).mul ih.1).sub ((contDiff_coord 1).mul ih.2),
      by
        have h : harmIm (m + 1) = fun x => x 0 * harmIm m x + x 1 * harmRe m x :=
          funext (harmIm_succ m)
        rw [h]
        exact ((contDiff_coord 0).mul ih.2).add ((contDiff_coord 1).mul ih.1)⟩

private lemma partialDeriv_harmRe_harmIm (n : ℕ) (x : Plane) :
    partialDeriv 0 (harmRe n) x = (n : ℝ) * harmRe (n - 1) x ∧
    partialDeriv 1 (harmRe n) x = -(n : ℝ) * harmIm (n - 1) x ∧
    partialDeriv 0 (harmIm n) x = (n : ℝ) * harmIm (n - 1) x ∧
    partialDeriv 1 (harmIm n) x = (n : ℝ) * harmRe (n - 1) x := by
  induction n generalizing x with
  | zero =>
    simp [funext harmRe_zero, funext harmIm_zero, partialDeriv_const]
  | succ m ih =>
    have hhr : DifferentiableAt ℝ (harmRe m) x :=
      (contDiff_harmRe_harmIm m).1.contDiffAt.differentiableAt (by norm_num)
    have hhi : DifferentiableAt ℝ (harmIm m) x :=
      (contDiff_harmRe_harmIm m).2.contDiffAt.differentiableAt (by norm_num)
    have hre : harmRe (m + 1) = fun y => y 0 * harmRe m y - y 1 * harmIm m y :=
      funext (harmRe_succ m)
    have him : harmIm (m + 1) = fun y => y 0 * harmIm m y + y 1 * harmRe m y :=
      funext (harmIm_succ m)
    rcases ih x with ⟨h0r, h1r, h0i, h1i⟩
    have h0r_d : DifferentiableAt ℝ (fun y : Plane => y 0 * harmRe m y) x :=
      (differentiableAt_coord 0 x).mul hhr
    have h1i_d : DifferentiableAt ℝ (fun y : Plane => y 1 * harmIm m y) x :=
      (differentiableAt_coord 1 x).mul hhi
    have h0i_d : DifferentiableAt ℝ (fun y : Plane => y 0 * harmIm m y) x :=
      (differentiableAt_coord 0 x).mul hhi
    have h1r_d : DifferentiableAt ℝ (fun y : Plane => y 1 * harmRe m y) x :=
      (differentiableAt_coord 1 x).mul hhr
    cases m with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hre, partialDeriv_sub h0r_d h1i_d 0,
          partialDeriv_mul (differentiableAt_coord 0 x) hhr 0,
          partialDeriv_mul (differentiableAt_coord 1 x) hhi 0,
          partialDeriv_coord, partialDeriv_coord, h0r, h0i, harmRe_zero, harmIm_zero]
        simp
      · rw [hre, partialDeriv_sub h0r_d h1i_d 1,
          partialDeriv_mul (differentiableAt_coord 0 x) hhr 1,
          partialDeriv_mul (differentiableAt_coord 1 x) hhi 1,
          partialDeriv_coord, partialDeriv_coord, h1r, h1i, harmRe_zero, harmIm_zero]
        simp
      · rw [him, partialDeriv_add h0i_d h1r_d 0,
          partialDeriv_mul (differentiableAt_coord 0 x) hhi 0,
          partialDeriv_mul (differentiableAt_coord 1 x) hhr 0,
          partialDeriv_coord, partialDeriv_coord, h0i, h0r, harmRe_zero, harmIm_zero]
        simp
      · rw [him, partialDeriv_add h0i_d h1r_d 1,
          partialDeriv_mul (differentiableAt_coord 0 x) hhi 1,
          partialDeriv_mul (differentiableAt_coord 1 x) hhr 1,
          partialDeriv_coord, partialDeriv_coord, h1i, h1r, harmRe_zero, harmIm_zero]
        simp
    | succ j =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hre, partialDeriv_sub h0r_d h1i_d 0,
          partialDeriv_mul (differentiableAt_coord 0 x) hhr 0,
          partialDeriv_mul (differentiableAt_coord 1 x) hhi 0,
          partialDeriv_coord, partialDeriv_coord, h0r, h0i]
        simp only [ite_true, show (1 : Fin 2) ≠ 0 by omega, ite_false,
          Nat.add_sub_cancel, harmRe_succ]
        push_cast; ring
      · rw [hre, partialDeriv_sub h0r_d h1i_d 1,
          partialDeriv_mul (differentiableAt_coord 0 x) hhr 1,
          partialDeriv_mul (differentiableAt_coord 1 x) hhi 1,
          partialDeriv_coord, partialDeriv_coord, h1r, h1i]
        simp only [ite_true, show (0 : Fin 2) ≠ 1 by omega, ite_false,
          Nat.add_sub_cancel, harmIm_succ]
        push_cast; ring
      · rw [him, partialDeriv_add h0i_d h1r_d 0,
          partialDeriv_mul (differentiableAt_coord 0 x) hhi 0,
          partialDeriv_mul (differentiableAt_coord 1 x) hhr 0,
          partialDeriv_coord, partialDeriv_coord, h0i, h0r]
        simp only [ite_true, show (1 : Fin 2) ≠ 0 by omega, ite_false,
          Nat.add_sub_cancel, harmIm_succ]
        push_cast; ring
      · rw [him, partialDeriv_add h0i_d h1r_d 1,
          partialDeriv_mul (differentiableAt_coord 0 x) hhi 1,
          partialDeriv_mul (differentiableAt_coord 1 x) hhr 1,
          partialDeriv_coord, partialDeriv_coord, h1i, h1r]
        simp only [ite_true, show (0 : Fin 2) ≠ 1 by omega, ite_false,
          Nat.add_sub_cancel, harmRe_succ]
        push_cast; ring

private lemma laplacian_harmRe (n : ℕ) (x : Plane) : laplacian (harmRe n) x = 0 := by
  have h0 : partialDeriv 0 (harmRe n) = fun y => (n : ℝ) * harmRe (n - 1) y :=
    funext fun y => (partialDeriv_harmRe_harmIm n y).1
  have h1 : partialDeriv 1 (harmRe n) = fun y => -(n : ℝ) * harmIm (n - 1) y :=
    funext fun y => (partialDeriv_harmRe_harmIm n y).2.1
  rw [laplacian, h0, h1,
    partialDeriv_const_mul (n : ℝ)
      ((contDiff_harmRe_harmIm (n - 1)).1.contDiffAt.differentiableAt (by norm_num)) 0,
    partialDeriv_const_mul (-(n : ℝ))
      ((contDiff_harmRe_harmIm (n - 1)).2.contDiffAt.differentiableAt (by norm_num)) 1,
    (partialDeriv_harmRe_harmIm (n - 1) x).1, (partialDeriv_harmRe_harmIm (n - 1) x).2.2.2]
  ring

private lemma laplacian_harmIm (n : ℕ) (x : Plane) : laplacian (harmIm n) x = 0 := by
  have h0 : partialDeriv 0 (harmIm n) = fun y => (n : ℝ) * harmIm (n - 1) y :=
    funext fun y => (partialDeriv_harmRe_harmIm n y).2.2.1
  have h1 : partialDeriv 1 (harmIm n) = fun y => (n : ℝ) * harmRe (n - 1) y :=
    funext fun y => (partialDeriv_harmRe_harmIm n y).2.2.2
  rw [laplacian, h0, h1,
    partialDeriv_const_mul (n : ℝ)
      ((contDiff_harmRe_harmIm (n - 1)).2.contDiffAt.differentiableAt (by norm_num)) 0,
    partialDeriv_const_mul (n : ℝ)
      ((contDiff_harmRe_harmIm (n - 1)).1.contDiffAt.differentiableAt (by norm_num)) 1,
    (partialDeriv_harmRe_harmIm (n - 1) x).2.2.1, (partialDeriv_harmRe_harmIm (n - 1) x).2.1]
  ring

private lemma euler_harmRe (n : ℕ) (x : Plane) :
    x 0 * partialDeriv 0 (harmRe n) x + x 1 * partialDeriv 1 (harmRe n) x =
      (n : ℝ) * harmRe n x := by
  rw [(partialDeriv_harmRe_harmIm n x).1, (partialDeriv_harmRe_harmIm n x).2.1]
  cases n with
  | zero => simp
  | succ m => simp [harmRe_succ]; ring

private lemma euler_harmIm (n : ℕ) (x : Plane) :
    x 0 * partialDeriv 0 (harmIm n) x + x 1 * partialDeriv 1 (harmIm n) x =
      (n : ℝ) * harmIm n x := by
  rw [(partialDeriv_harmRe_harmIm n x).2.2.1, (partialDeriv_harmRe_harmIm n x).2.2.2]
  cases n with
  | zero => simp
  | succ m => simp [harmIm_succ]; ring

private noncomputable def radFn (n : ℕ) (x : Plane) : ℝ := besselTilde n (‖x‖ ^ 2)

private lemma contDiff_radFn (n : ℕ) : ContDiff ℝ 2 (radFn n) := by
  have hsq : ContDiff ℝ 2 (fun x : Plane => x 0 ^ 2 + x 1 ^ 2) :=
    ((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)
  have heq : radFn n = fun x => besselTilde n (x 0 ^ 2 + x 1 ^ 2) :=
    funext fun x => by simp [radFn, plane_sq_norm]
  rw [heq]
  exact (contDiff_besselTilde n).comp hsq

private lemma partialDeriv_radFn (n : ℕ) (i : Fin 2) (x : Plane) :
    partialDeriv i (radFn n) x = (2 : ℝ)⁻¹ * x i * radFn (n + 1) x := by
  have heq : radFn n = fun y => besselTilde n (y 0 ^ 2 + y 1 ^ 2) :=
    funext fun y => by simp [radFn, plane_sq_norm]
  have hs : HasFDerivAt (fun y : Plane => y 0 ^ 2 + y 1 ^ 2)
      ((2 * x 0) • projCLM 0 + (2 * x 1) • projCLM 1) x := by
    have h0 : HasFDerivAt (fun y : Plane => y 0 ^ 2) ((2 * x 0) • projCLM 0) x := by
      have h := (projCLM 0).hasFDerivAt (x := x)
      have hm := h.fun_mul h
      have hpow : (fun y : Plane => y 0 ^ 2) = fun y => y 0 * y 0 := funext fun y => sq (y 0)
      rw [hpow]
      have hL : x 0 • projCLM 0 + x 0 • projCLM 0 = (2 * x 0) • projCLM 0 := by
        rw [← add_smul]; ring_nf
      rw [← hL]; exact hm
    have h1 : HasFDerivAt (fun y : Plane => y 1 ^ 2) ((2 * x 1) • projCLM 1) x := by
      have h := (projCLM 1).hasFDerivAt (x := x)
      have hm := h.fun_mul h
      have hpow : (fun y : Plane => y 1 ^ 2) = fun y => y 1 * y 1 := funext fun y => sq (y 1)
      rw [hpow]
      have hL : x 1 • projCLM 1 + x 1 • projCLM 1 = (2 * x 1) • projCLM 1 := by
        rw [← add_smul]; ring_nf
      rw [← hL]; exact hm
    exact h0.fun_add h1
  have hcomp := (hasDerivAt_besselTilde n (x 0 ^ 2 + x 1 ^ 2)).comp_hasFDerivAt x hs
  have hce : (besselTilde n ∘ fun y : Plane => y 0 ^ 2 + y 1 ^ 2) =
      fun y => besselTilde n (y 0 ^ 2 + y 1 ^ 2) := rfl
  rw [hce] at hcomp
  rw [heq, partialDeriv_of_hasFDerivAt hcomp i]
  fin_cases i <;> simp [radFn, plane_sq_norm, projCLM_eVec, smul_eq_mul] <;> ring

private lemma laplacian_radFn (n : ℕ) (x : Plane) :
    laplacian (radFn n) x =
      radFn (n + 1) x + (4 : ℝ)⁻¹ * (‖x‖ ^ 2) * radFn (n + 2) x := by
  have hstep : ∀ i : Fin 2, partialDeriv i (partialDeriv i (radFn n)) x =
      (2 : ℝ)⁻¹ * radFn (n + 1) x + (4 : ℝ)⁻¹ * x i ^ 2 * radFn (n + 2) x := by
    intro i
    have heq : partialDeriv i (radFn n) = fun y => (2 : ℝ)⁻¹ * (y i * radFn (n + 1) y) :=
      funext fun y => by rw [partialDeriv_radFn]; ring
    have hprod_d : DifferentiableAt ℝ (fun y => y i * radFn (n + 1) y) x :=
      (differentiableAt_coord i x).mul
        ((contDiff_radFn (n + 1)).contDiffAt.differentiableAt (by norm_num))
    rw [heq, partialDeriv_const_mul (2 : ℝ)⁻¹ hprod_d i,
      partialDeriv_mul (differentiableAt_coord i x)
        ((contDiff_radFn (n + 1)).contDiffAt.differentiableAt (by norm_num)) i,
      partialDeriv_coord, partialDeriv_radFn]
    simp only [ite_true]
    ring
  rw [laplacian, hstep 0, hstep 1, plane_sq_norm]
  ring

private lemma helmholtz_rad_harm {n : ℕ} {p : Plane → ℝ}
    (hp : ContDiff ℝ 2 p) (hlap : ∀ x, laplacian p x = 0)
    (heul : ∀ x, x 0 * partialDeriv 0 p x + x 1 * partialDeriv 1 p x = (n : ℝ) * p x)
    (x : Plane) :
    laplacian (fun y => radFn n y * p y) x = radFn n x * p x := by
  rw [laplacian_mul (contDiff_radFn n).contDiffAt hp.contDiffAt, hlap x, laplacian_radFn,
    partialDeriv_radFn, partialDeriv_radFn]
  have hode := besselTilde_ode n (‖x‖ ^ 2)
  change ‖x‖ ^ 2 * ((4 : ℝ)⁻¹ * radFn (n + 2) x) +
      ((n + 1 : ℕ) : ℝ) * radFn (n + 1) x = radFn n x at hode
  have hcross : (2 : ℝ)⁻¹ * x 0 * radFn (n + 1) x * partialDeriv 0 p x +
      (2 : ℝ)⁻¹ * x 1 * radFn (n + 1) x * partialDeriv 1 p x =
      (2 : ℝ)⁻¹ * radFn (n + 1) x * ((n : ℝ) * p x) := by
    rw [← heul x]; ring
  push_cast at hode
  calc radFn n x * 0 + p x * (radFn (n + 1) x + 4⁻¹ * ‖x‖ ^ 2 * radFn (n + 2) x) +
        2 * (2⁻¹ * x 0 * radFn (n + 1) x * partialDeriv 0 p x +
             2⁻¹ * x 1 * radFn (n + 1) x * partialDeriv 1 p x)
      = p x * (radFn (n + 1) x + 4⁻¹ * ‖x‖ ^ 2 * radFn (n + 2) x) +
        2 * (2⁻¹ * radFn (n + 1) x * ((n : ℝ) * p x)) := by rw [hcross]; ring
    _ = p x * (‖x‖ ^ 2 * (4⁻¹ * radFn (n + 2) x) + ((n : ℝ) + 1) * radFn (n + 1) x) := by ring
    _ = p x * radFn n x := by rw [hode]
    _ = radFn n x * p x := mul_comm _ _

private noncomputable def uRe (R : ℝ) (n : ℕ) (x : Plane) : ℝ :=
  (R ^ n * besselTilde n (R ^ 2))⁻¹ * (radFn n x * harmRe n x)

private noncomputable def uIm (R : ℝ) (n : ℕ) (x : Plane) : ℝ :=
  (R ^ n * besselTilde n (R ^ 2))⁻¹ * (radFn n x * harmIm n x)

private lemma normDenom_pos {R : ℝ} (hR : 0 < R) (n : ℕ) :
    0 < R ^ n * besselTilde n (R ^ 2) :=
  mul_pos (pow_pos hR n) (besselTilde_pos n (sq_nonneg R))

private lemma contDiff_uRe {R : ℝ} (n : ℕ) : ContDiff ℝ 2 (uRe R n) :=
  contDiff_const.mul ((contDiff_radFn n).mul (contDiff_harmRe_harmIm n).1)

private lemma contDiff_uIm {R : ℝ} (n : ℕ) : ContDiff ℝ 2 (uIm R n) :=
  contDiff_const.mul ((contDiff_radFn n).mul (contDiff_harmRe_harmIm n).2)

private lemma laplacian_uRe (R : ℝ) (n : ℕ) (x : Plane) :
    laplacian (uRe R n) x = uRe R n x := by
  unfold uRe
  rw [laplacian_const_mul _ ((contDiff_radFn n).mul (contDiff_harmRe_harmIm n).1).contDiffAt,
    helmholtz_rad_harm (contDiff_harmRe_harmIm n).1 (laplacian_harmRe n) (euler_harmRe n) x]

private lemma laplacian_uIm (R : ℝ) (n : ℕ) (x : Plane) :
    laplacian (uIm R n) x = uIm R n x := by
  unfold uIm
  rw [laplacian_const_mul _ ((contDiff_radFn n).mul (contDiff_harmRe_harmIm n).2).contDiffAt,
    helmholtz_rad_harm (contDiff_harmRe_harmIm n).2 (laplacian_harmIm n) (euler_harmIm n) x]

/-! ### Uniform bounds and Lipschitz bounds for `uRe`, `uIm` and their 1st/2nd partials -/

private lemma abs_uRe_le {R r₀ : ℝ} (hR : 0 < R) (_hr₀ : 0 ≤ r₀) (hrR : r₀ ≤ R)
    (n : ℕ) {x : Plane} (hx : x ∈ Metric.closedBall 0 r₀) :
    |uRe R n x| ≤ (r₀ / R) ^ n := by
  have hden := normDenom_pos hR n
  have hxn : ‖x‖ ≤ r₀ := by simpa [Metric.mem_closedBall] using hx
  unfold uRe radFn
  rw [abs_mul, abs_of_pos (inv_pos.mpr hden), abs_mul,
    abs_of_pos (besselTilde_pos n (sq_nonneg _)), div_pow]
  have hrad : besselTilde n (‖x‖ ^ 2) ≤ besselTilde n (R ^ 2) :=
    besselTilde_mono n (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hxn.trans hrR) 2)
  have hp : |harmRe n x| ≤ r₀ ^ n :=
    (abs_harmRe_le n x).trans (pow_le_pow_left₀ (norm_nonneg _) hxn n)
  rw [inv_mul_eq_div, div_le_div_iff₀ hden (pow_pos hR n)]
  have hm := mul_le_mul hrad hp (abs_nonneg _) (besselTilde_pos n (sq_nonneg R)).le
  have h1 := mul_le_mul_of_nonneg_right hm (pow_pos hR n).le
  have hden_eq : r₀ ^ n * (R ^ n * besselTilde n (R ^ 2)) =
      besselTilde n (R ^ 2) * r₀ ^ n * R ^ n := by ring
  linarith [h1, hden_eq]

private lemma abs_uIm_le {R r₀ : ℝ} (hR : 0 < R) (_hr₀ : 0 ≤ r₀) (hrR : r₀ ≤ R)
    (n : ℕ) {x : Plane} (hx : x ∈ Metric.closedBall 0 r₀) :
    |uIm R n x| ≤ (r₀ / R) ^ n := by
  have hden := normDenom_pos hR n
  have hxn : ‖x‖ ≤ r₀ := by simpa [Metric.mem_closedBall] using hx
  unfold uIm radFn
  rw [abs_mul, abs_of_pos (inv_pos.mpr hden), abs_mul,
    abs_of_pos (besselTilde_pos n (sq_nonneg _)), div_pow]
  have hrad : besselTilde n (‖x‖ ^ 2) ≤ besselTilde n (R ^ 2) :=
    besselTilde_mono n (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hxn.trans hrR) 2)
  have hp : |harmIm n x| ≤ r₀ ^ n :=
    (abs_harmIm_le n x).trans (pow_le_pow_left₀ (norm_nonneg _) hxn n)
  rw [inv_mul_eq_div, div_le_div_iff₀ hden (pow_pos hR n)]
  have hm := mul_le_mul hrad hp (abs_nonneg _) (besselTilde_pos n (sq_nonneg R)).le
  have h1 := mul_le_mul_of_nonneg_right hm (pow_pos hR n).le
  have hden_eq : r₀ ^ n * (R ^ n * besselTilde n (R ^ 2)) =
      besselTilde n (R ^ 2) * r₀ ^ n * R ^ n := by ring
  linarith [h1, hden_eq]

-- Bound and Lipschitz estimate for radial-harmonic basis products.
private lemma coord_bd_lip {r₀ : ℝ} (i : Fin 2) :
    (∀ x ∈ Metric.closedBall (0 : Plane) r₀, |x i| ≤ r₀) ∧
    (∀ x ∈ Metric.closedBall (0 : Plane) r₀, ∀ y ∈ Metric.closedBall (0 : Plane) r₀,
      |x i - y i| ≤ 1 * ‖x - y‖) :=
  ⟨fun x hx => (norm_coord_le i x).trans (by simpa [Metric.mem_closedBall] using hx),
   fun x _ y _ => by
     rw [one_mul]
     have := norm_coord_le i (x - y)
     rwa [PiLp.sub_apply] at this⟩

private lemma term_bd_lip {R r₀ : ℝ} (hR : 0 < R) (hr₀ : 0 < r₀) (hrR : r₀ ≤ R)
    {n m k : ℕ} (hnm : n ≤ m) (hkn : k ≤ n) (s_re : Bool) :
    let h : Plane → ℝ := fun x =>
      (R ^ n * besselTilde n (R ^ 2))⁻¹ * (radFn m x * if s_re then harmRe k x else harmIm k x)
    (∀ x ∈ Metric.closedBall 0 r₀, |h x| ≤ r₀ ^ (k : ℤ) / R ^ n) ∧
    (∀ x ∈ Metric.closedBall 0 r₀, ∀ y ∈ Metric.closedBall 0 r₀,
      |h x - h y| ≤ ((r₀ / 2) * r₀ ^ (k : ℤ) + (k : ℝ) * r₀ ^ ((k : ℤ) - 1)) /
        R ^ n * ‖x - y‖) := by
  intro h
  set D := R ^ n * besselTilde n (R ^ 2)
  have hD : 0 < D := normDenom_pos hR n
  have hI : 0 < besselTilde n (R ^ 2) := besselTilde_pos n (sq_nonneg R)
  let p : Plane → ℝ := fun x => if s_re then harmRe k x else harmIm k x
  have hp_bd : ∀ x ∈ Metric.closedBall (0 : Plane) r₀, |p x| ≤ r₀ ^ (k : ℤ) := by
    intro x hx
    have hxn : ‖x‖ ≤ r₀ := by simpa [Metric.mem_closedBall] using hx
    rw [zpow_natCast]
    cases s_re <;> dsimp [p]
    · exact (abs_harmIm_le k x).trans (pow_le_pow_left₀ (norm_nonneg _) hxn k)
    · exact (abs_harmRe_le k x).trans (pow_le_pow_left₀ (norm_nonneg _) hxn k)
  have hp_lip : ∀ x ∈ Metric.closedBall (0 : Plane) r₀, ∀ y ∈ Metric.closedBall (0 : Plane) r₀,
      |p x - p y| ≤ (k : ℝ) * r₀ ^ ((k : ℤ) - 1) * ‖x - y‖ := by
    intro x hx y hy
    have hpow : (k : ℝ) * r₀ ^ (k - 1) = (k : ℝ) * r₀ ^ ((k : ℤ) - 1) := by
      cases k with
      | zero => simp
      | succ j => simp [zpow_natCast]
    rw [← hpow]
    cases s_re <;> dsimp [p]
    · exact harmIm_lip k hx hy
    · exact harmRe_lip k hx hy
  have hr_bd : ∀ x ∈ Metric.closedBall (0 : Plane) r₀, |radFn m x| ≤ besselTilde n (R ^ 2) := by
    intro x hx
    have hxn : ‖x‖ ≤ r₀ := by simpa [Metric.mem_closedBall] using hx
    unfold radFn
    rw [abs_of_pos (besselTilde_pos m (sq_nonneg _))]
    exact (besselTilde_antitone_n hnm (sq_nonneg _)).trans
      (besselTilde_mono n (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hxn.trans hrR) 2))
  have hr_lip : ∀ x ∈ Metric.closedBall (0 : Plane) r₀, ∀ y ∈ Metric.closedBall (0 : Plane) r₀,
      |radFn m x - radFn m y| ≤ (r₀ / 2) * besselTilde n (R ^ 2) * ‖x - y‖ :=
    fun x hx y hy => besselTilde_lip hnm hR.le hr₀.le hrR hx hy
  constructor
  · intro x hx
    dsimp only [h]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hD), abs_mul]
    have hm := mul_le_mul (hr_bd x hx) (hp_bd x hx) (abs_nonneg _) hI.le
    calc D⁻¹ * (|radFn m x| * |p x|)
        ≤ D⁻¹ * (besselTilde n (R ^ 2) * r₀ ^ (k : ℤ)) :=
          mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hD.le)
      _ = r₀ ^ (k : ℤ) / R ^ n := by
          dsimp only [D]; field_simp
  · intro x hx y hy
    dsimp only [h]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hD)]
    have hml := lip_mul hI.le (by positivity) hr_bd hp_bd hr_lip hp_lip x hx y hy
    calc D⁻¹ * |radFn m x * p x - radFn m y * p y|
        ≤ D⁻¹ * ((besselTilde n (R ^ 2) * ((k : ℝ) * r₀ ^ ((k : ℤ) - 1)) +
            (r₀ / 2) * besselTilde n (R ^ 2) * r₀ ^ (k : ℤ)) * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left hml (inv_nonneg.mpr hD.le)
      _ = ((r₀ / 2) * r₀ ^ (k : ℤ) + (k : ℝ) * r₀ ^ ((k : ℤ) - 1)) / R ^ n * ‖x - y‖ := by
          dsimp only [D]; field_simp; ring

private lemma mono_kp_le {K P : ℝ} {n a b : ℕ} (hK : 1 ≤ K) (hP : 0 ≤ P)
    (ha : a ≤ 6) (hb : b ≤ 3) :
    K ^ a * ((n + 1 : ℕ) : ℝ) ^ b * P ≤ K ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * P := by
  have hN : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos n)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_right₀ hK ha) (pow_le_pow_right₀ hN hb)
      (pow_nonneg (Nat.cast_nonneg _) b) (pow_nonneg (zero_le_one.trans hK) 6)) hP

private lemma lip2_sum_le {K P d : ℝ} {n : ℕ} (hK : 1 ≤ K) (hP : 0 ≤ P) (hd : 0 ≤ d) :
    (2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) * P +
      4 * K ^ 6 * ((n + 1 : ℕ) : ℝ) * P +
      3 * K ^ 5 * ((n + 1 : ℕ) : ℝ) ^ 2 * P +
      3 * K ^ 5 * ((n + 1 : ℕ) : ℝ) ^ 2 * P +
      2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) ^ 3 * P) * d ≤
      32 * K ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * P * d := by
  apply mul_le_mul_of_nonneg_right _ hd
  have m1 : K ^ 4 * ((n + 1 : ℕ) : ℝ) * P ≤ K ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * P := by
    simpa only [pow_one] using mono_kp_le hK hP (n := n) (a := 4) (b := 1) (by omega) (by omega)
  have m2 : K ^ 6 * ((n + 1 : ℕ) : ℝ) * P ≤ K ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * P := by
    simpa only [pow_one] using mono_kp_le hK hP (n := n) (a := 6) (b := 1) (by omega) (by omega)
  have m3 : K ^ 5 * ((n + 1 : ℕ) : ℝ) ^ 2 * P ≤ K ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * P :=
    mono_kp_le hK hP (n := n) (a := 5) (b := 2) (by omega) (by omega)
  have m4 : K ^ 4 * ((n + 1 : ℕ) : ℝ) ^ 3 * P ≤ K ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * P :=
    mono_kp_le hK hP (n := n) (a := 4) (b := 3) (by omega) (by omega)
  have hnn : 0 ≤ K ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * P :=
    mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hK) 6)
      (pow_nonneg (Nat.cast_nonneg _) 3)) hP
  linarith

private lemma bd2_sum_le {K P : ℝ} {n : ℕ} (hK : 1 ≤ K) (hP : 0 ≤ P) :
    K ^ 3 * P + K ^ 5 * P + K ^ 4 * ((n + 1 : ℕ) : ℝ) * P +
      K ^ 4 * ((n + 1 : ℕ) : ℝ) * P + K ^ 3 * ((n + 1 : ℕ) : ℝ) ^ 2 * P ≤
      32 * K ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * P := by
  have m3 : K ^ 3 * P ≤ K ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * P := by
    simpa only [pow_zero, mul_one] using
      mono_kp_le hK hP (n := n) (a := 3) (b := 0) (by omega) (by omega)
  have m5 : K ^ 5 * P ≤ K ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * P := by
    simpa only [pow_zero, mul_one] using
      mono_kp_le hK hP (n := n) (a := 5) (b := 0) (by omega) (by omega)
  have m4 : K ^ 4 * ((n + 1 : ℕ) : ℝ) * P ≤ K ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * P := by
    simpa only [pow_one] using mono_kp_le hK hP (n := n) (a := 4) (b := 1) (by omega) (by omega)
  have m32 : K ^ 3 * ((n + 1 : ℕ) : ℝ) ^ 2 * P ≤ K ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * P :=
    mono_kp_le hK hP (n := n) (a := 3) (b := 2) (by omega) (by omega)
  have hnn : 0 ≤ K ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * P :=
    mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hK) 6)
      (pow_nonneg (Nat.cast_nonneg _) 3)) hP
  linarith

private lemma uRe_uIm_deriv_bounds {R r₀ : ℝ} (hR : 0 < R) (hr₀ : 0 < r₀) (hrR : r₀ ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (b : Bool) (i j : Fin 2),
      let u : Plane → ℝ := if b then uRe R n else uIm R n
      (∀ x ∈ Metric.closedBall 0 r₀,
        |partialDeriv i u x| ≤ C * ((n + 1 : ℕ) : ℝ) ^ 3 * (r₀ / R) ^ n) ∧
      (∀ x ∈ Metric.closedBall 0 r₀,
        |partialDeriv j (partialDeriv i u) x| ≤ C * ((n + 1 : ℕ) : ℝ) ^ 3 * (r₀ / R) ^ n) ∧
      (∀ x ∈ Metric.closedBall 0 r₀, ∀ y ∈ Metric.closedBall 0 r₀,
        |partialDeriv i u x - partialDeriv i u y| ≤
          C * ((n + 1 : ℕ) : ℝ) ^ 3 * (r₀ / R) ^ n * ‖x - y‖) ∧
      (∀ x ∈ Metric.closedBall 0 r₀, ∀ y ∈ Metric.closedBall 0 r₀,
        |partialDeriv j (partialDeriv i u) x - partialDeriv j (partialDeriv i u) y| ≤
          C * ((n + 1 : ℕ) : ℝ) ^ 3 * (r₀ / R) ^ n * ‖x - y‖) := by
  -- Use explicit C polynomial in r₀ and r₀⁻¹; bound each of the ≤ 4 subterms of ∂ᵢ u and ∂ⱼ∂ᵢ u.
  set K := max (1 : ℝ) (max r₀ r₀⁻¹)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKr : r₀ ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKi : r₀⁻¹ ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hzpow : ∀ (n d : ℕ), d ≤ 3 → r₀ ^ ((n - d : ℕ) : ℤ) / R ^ n ≤ K ^ 3 * (r₀ / R) ^ n := by
    intro n d hd
    rw [zpow_natCast, div_pow]
    have hmul : r₀ ^ (n - d) ≤ K ^ 3 * r₀ ^ n := by
      have : r₀ ^ n = r₀ ^ (n - d) * r₀ ^ (min n d) := by
        rw [← pow_add]; congr 1; omega
      rw [this]
      have h1 : 1 ≤ K ^ 3 * r₀ ^ (min n d) := by
        have hmin : min n d ≤ 3 := by omega
        calc (1 : ℝ) = (r₀⁻¹ * r₀) ^ (min n d) := by rw [inv_mul_cancel₀ hr₀.ne', one_pow]
          _ = (r₀⁻¹) ^ (min n d) * r₀ ^ (min n d) := mul_pow _ _ _
          _ ≤ K ^ (min n d) * r₀ ^ (min n d) := by gcongr
          _ ≤ K ^ 3 * r₀ ^ (min n d) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 hmin) (pow_nonneg hr₀.le _)
      nlinarith [pow_pos hr₀ (n - d)]
    have hRn : 0 < R ^ n := pow_pos hR n
    rw [mul_div_assoc', div_le_div_iff₀ hRn hRn]
    nlinarith
  have hsub_bd_lip : ∀ (n m k : ℕ) (hnm : n ≤ m) (hkn : k ≤ n) (hnd : n - k ≤ 2) (s_re : Bool),
      let h : Plane → ℝ := fun x =>
        (R ^ n * besselTilde n (R ^ 2))⁻¹ * (radFn m x * if s_re then harmRe k x else harmIm k x)
      (∀ x ∈ Metric.closedBall 0 r₀, |h x| ≤ K ^ 3 * (r₀ / R) ^ n) ∧
      (∀ x ∈ Metric.closedBall 0 r₀, ∀ y ∈ Metric.closedBall 0 r₀,
        |h x - h y| ≤ 2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) * (r₀ / R) ^ n * ‖x - y‖) := by
    intro n m k hnm hkn hnd s_re
    rcases term_bd_lip hR hr₀ hrR hnm hkn s_re with ⟨hbd, hlip⟩
    have hk_eq : k = n - (n - k) := by omega
    constructor
    · intro x hx
      refine (hbd x hx).trans ?_
      rw [hk_eq]; exact hzpow n (n - k) (by omega)
    · intro x hx y hy
      refine (hlip x hx y hy).trans ?_
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have h1 : (r₀ / 2) * r₀ ^ (k : ℤ) / R ^ n ≤ K ^ 4 * (r₀ / R) ^ n := by
        rw [mul_div_assoc, hk_eq]
        have := hzpow n (n - k) (by omega)
        calc (r₀ / 2) * (r₀ ^ ((n - (n - k) : ℕ) : ℤ) / R ^ n)
            ≤ K * (K ^ 3 * (r₀ / R) ^ n) := by
              apply mul_le_mul (by linarith) this (by positivity) hKpos.le
          _ = K ^ 4 * (r₀ / R) ^ n := by ring
      have h2 : (k : ℝ) * r₀ ^ ((k : ℤ) - 1) / R ^ n ≤
          K ^ 4 * ((n + 1 : ℕ) : ℝ) * (r₀ / R) ^ n := by
        cases k with
        | zero => simp; positivity
        | succ k' =>
          have hk' : k' = n - (n - k') := by omega
          have hsub_le : n - k' ≤ 3 := by omega
          have hz := hzpow n (n - k') hsub_le
          rw [show ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) by omega, mul_div_assoc]
          conv_lhs => rhs; rw [hk']
          have hkn' : ((k' + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (by omega : k' + 1 ≤ n + 1)
          have hK34 : K ^ 3 ≤ K ^ 4 := by
            calc K ^ 3 = K ^ 3 * 1 := (mul_one _).symm
              _ ≤ K ^ 3 * K := mul_le_mul_of_nonneg_left hK1 (by positivity)
              _ = K ^ 4 := by ring
          calc ((k' + 1 : ℕ) : ℝ) * (r₀ ^ ((n - (n - k') : ℕ) : ℤ) / R ^ n)
              ≤ ((n + 1 : ℕ) : ℝ) * (K ^ 3 * (r₀ / R) ^ n) :=
                mul_le_mul hkn' hz (by positivity) (by positivity)
            _ ≤ ((n + 1 : ℕ) : ℝ) * (K ^ 4 * (r₀ / R) ^ n) := by gcongr
            _ = K ^ 4 * ((n + 1 : ℕ) : ℝ) * (r₀ / R) ^ n := by ring
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      rw [add_div]
      calc (r₀ / 2) * r₀ ^ (k : ℤ) / R ^ n + (k : ℝ) * r₀ ^ ((k : ℤ) - 1) / R ^ n
          ≤ K ^ 4 * (r₀ / R) ^ n + K ^ 4 * ((n + 1 : ℕ) : ℝ) * (r₀ / R) ^ n := by linarith
        _ ≤ K ^ 4 * ((n + 1 : ℕ) : ℝ) * (r₀ / R) ^ n +
              K ^ 4 * ((n + 1 : ℕ) : ℝ) * (r₀ / R) ^ n := by
            gcongr; nlinarith [pow_nonneg (div_nonneg hr₀.le hR.le) n, pow_pos hKpos 4]
        _ = 2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) * (r₀ / R) ^ n := by ring
  -- Helper: multiplying by `x i` keeps bounds up to `K` and adds `K^3` to Lipschitz constant
  have hmul_x : ∀ (f : Plane → ℝ) (A A' : ℝ) (i : Fin 2), 0 ≤ A → 0 ≤ A' →
      (∀ x ∈ Metric.closedBall 0 r₀, |f x| ≤ A) →
      (∀ x ∈ Metric.closedBall 0 r₀, ∀ y ∈ Metric.closedBall 0 r₀, |f x - f y| ≤ A' * ‖x - y‖) →
      (∀ x ∈ Metric.closedBall 0 r₀, |x i * f x| ≤ K * A) ∧
      (∀ x ∈ Metric.closedBall 0 r₀, ∀ y ∈ Metric.closedBall 0 r₀,
        |x i * f x - y i * f y| ≤ (K * A' + A) * ‖x - y‖) := by
    intro f A A' i hA hA' hbd hlip
    rcases coord_bd_lip (r₀ := r₀) i with ⟨hxbd, hxlip⟩
    refine ⟨fun x hx => by
        rw [abs_mul]; exact mul_le_mul ((hxbd x hx).trans hKr) (hbd x hx) (abs_nonneg _) hKpos.le,
      fun x hx y hy => ?_⟩
    have := lip_mul hr₀.le hA hxbd hbd hxlip hlip x hx y hy
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    nlinarith [hKr, hA']
  refine ⟨32 * K ^ 6, by positivity, fun n b i j => ?_⟩
  set P := (r₀ / R) ^ n
  have hP : 0 ≤ P := pow_nonneg (div_nonneg hr₀.le hR.le) n
  have hN : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hN2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hN3 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 3 := by nlinarith
  have hKp : ∀ a c : ℕ, a ≤ c → K ^ a ≤ K ^ c := fun a c hac => pow_le_pow_right₀ hK1 hac
  -- For any sign `c` (`|c| ≤ n+1`), `m ≥ n`, `k ≤ n`, `n - k ≤ 2`, write `H m k s`.
  let H : ℕ → ℕ → Bool → Plane → ℝ := fun m k s x =>
    (R ^ n * besselTilde n (R ^ 2))⁻¹ * (radFn m x * if s then harmRe k x else harmIm k x)
  have hH_c2 : ∀ m k s, ContDiff ℝ 2 (H m k s) := fun m k s => by
    cases s <;> dsimp [H]
    · exact contDiff_const.mul ((contDiff_radFn m).mul (contDiff_harmRe_harmIm k).2)
    · exact contDiff_const.mul ((contDiff_radFn m).mul (contDiff_harmRe_harmIm k).1)
  -- Key explicit derivative of `H m k s` in direction `i`:
  have hdH : ∀ (m k : ℕ) (s : Bool) (i : Fin 2),
      ∃ (s' : Bool) (σ : ℝ), |σ| ≤ (k : ℝ) ∧
        partialDeriv i (H m k s) = fun y =>
          (2 : ℝ)⁻¹ * (y i * H (m + 1) k s y) + σ * H m (k - 1) s' y := by
    intro m k s i
    have hpd : ∀ (s : Bool) (i : Fin 2), ∃ (s' : Bool) (σ : ℝ), |σ| ≤ (k : ℝ) ∧
        ∀ y, partialDeriv i (fun z => if s then harmRe k z else harmIm k z) y =
          σ * (if s' then harmRe (k - 1) y else harmIm (k - 1) y) := by
      intro s i
      cases s <;> fin_cases i
      · exact ⟨false, (k : ℝ), by rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)],
          fun y => (partialDeriv_harmRe_harmIm k y).2.2.1⟩
      · exact ⟨true, (k : ℝ), by rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)],
          fun y => (partialDeriv_harmRe_harmIm k y).2.2.2⟩
      · exact ⟨true, (k : ℝ), by rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)],
          fun y => (partialDeriv_harmRe_harmIm k y).1⟩
      · exact ⟨false, -(k : ℝ), by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)],
          fun y => (partialDeriv_harmRe_harmIm k y).2.1⟩
    rcases hpd s i with ⟨s', σ, hσ, hpeq⟩
    refine ⟨s', σ, hσ, funext fun y => ?_⟩
    have hrad_d : DifferentiableAt ℝ (radFn m) y :=
      (contDiff_radFn m).contDiffAt.differentiableAt (by norm_num)
    have hp_d : DifferentiableAt ℝ (fun z => if s then harmRe k z else harmIm k z) y := by
      cases s
      · exact (contDiff_harmRe_harmIm k).2.contDiffAt.differentiableAt (by norm_num)
      · exact (contDiff_harmRe_harmIm k).1.contDiffAt.differentiableAt (by norm_num)
    dsimp only [H]
    have hprod_d : DifferentiableAt ℝ
        (fun y => radFn m y * if s then harmRe k y else harmIm k y) y := hrad_d.mul hp_d
    rw [partialDeriv_const_mul _ hprod_d i,
      partialDeriv_mul hrad_d hp_d i, partialDeriv_radFn m i y, hpeq y]
    ring
  have hH_eq : (if b then uRe R n else uIm R n) = H n n b := by
    cases b <;> rfl
  rw [hH_eq]
  rcases hdH n n b i with ⟨s1, σ1, hσ1, h1eq⟩
  have hσ1_le : |σ1| ≤ ((n + 1 : ℕ) : ℝ) := hσ1.trans (by exact_mod_cast Nat.le_succ n)
  rcases hsub_bd_lip n (n + 1) n (by omega) le_rfl (by omega) b with ⟨hb_1a, hl_1a⟩
  rcases hmul_x (H (n + 1) n b) (K ^ 3 * P) (2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) * P) i
    (by positivity) (by positivity) hb_1a hl_1a with ⟨hb_1ax, hl_1ax⟩
  rcases hsub_bd_lip n n (n - 1) le_rfl (by omega) (by omega) s1 with ⟨hb_1b, hl_1b⟩
  have h1_bd : ∀ x ∈ Metric.closedBall 0 r₀,
      |partialDeriv i (H n n b) x| ≤ 32 * K ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * P := by
    intro x hx
    rw [h1eq]
    calc |(2 : ℝ)⁻¹ * (x i * H (n + 1) n b x) + σ1 * H n (n - 1) s1 x|
        ≤ (2 : ℝ)⁻¹ * |x i * H (n + 1) n b x| + |σ1| * |H n (n - 1) s1 x| := by
            simpa [abs_mul] using abs_add_le ((2 : ℝ)⁻¹ * (x i * H (n + 1) n b x))
              (σ1 * H n (n - 1) s1 x)
      _ ≤ (2 : ℝ)⁻¹ * (K * (K ^ 3 * P)) + ((n + 1 : ℕ) : ℝ) * (K ^ 3 * P) := by
            have := mul_le_mul_of_nonneg_left (hb_1ax x hx) (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
            have := mul_le_mul hσ1_le (hb_1b x hx) (abs_nonneg _) (by positivity)
            linarith
      _ ≤ 32 * K ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * P := by
            have hK46 : K ^ 4 ≤ K ^ 6 := hKp 4 6 (by omega)
            have hK36 : K ^ 3 ≤ K ^ 6 := hKp 3 6 (by omega)
            set N3 := ((n + 1 : ℕ) : ℝ) ^ 3
            have h1N3 : (1 : ℝ) ≤ N3 := hN.trans (hN2.trans hN3)
            have hN13 : ((n + 1 : ℕ) : ℝ) ≤ N3 := hN2.trans hN3
            have m1 : K * (K ^ 3 * P) ≤ K ^ 6 * N3 * P := by
              rw [show K * (K ^ 3 * P) = K ^ 4 * 1 * P by ring]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hK46 h1N3 zero_le_one (pow_nonneg hKpos.le 6)) hP
            have m2 : ((n + 1 : ℕ) : ℝ) * (K ^ 3 * P) ≤ K ^ 6 * N3 * P := by
              rw [show ((n + 1 : ℕ) : ℝ) * (K ^ 3 * P) = K ^ 3 * ((n + 1 : ℕ) : ℝ) * P by ring]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hK36 hN13 (Nat.cast_nonneg _) (pow_nonneg hKpos.le 6)) hP
            have hnn : 0 ≤ K ^ 6 * N3 * P := by positivity
            linarith
  have h1_lip : ∀ x ∈ Metric.closedBall 0 r₀, ∀ y ∈ Metric.closedBall 0 r₀,
      |partialDeriv i (H n n b) x - partialDeriv i (H n n b) y| ≤
        32 * K ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * P * ‖x - y‖ := by
    intro x hx y hy
    rw [h1eq]
    have hsplit : ((2 : ℝ)⁻¹ * (x i * H (n + 1) n b x) + σ1 * H n (n - 1) s1 x) -
        ((2 : ℝ)⁻¹ * (y i * H (n + 1) n b y) + σ1 * H n (n - 1) s1 y) =
        (2 : ℝ)⁻¹ * (x i * H (n + 1) n b x - y i * H (n + 1) n b y) +
        σ1 * (H n (n - 1) s1 x - H n (n - 1) s1 y) := by ring
    rw [hsplit]
    calc |(2 : ℝ)⁻¹ * (x i * H (n + 1) n b x - y i * H (n + 1) n b y) +
            σ1 * (H n (n - 1) s1 x - H n (n - 1) s1 y)|
        ≤ (2 : ℝ)⁻¹ * |x i * H (n + 1) n b x - y i * H (n + 1) n b y| +
            |σ1| * |H n (n - 1) s1 x - H n (n - 1) s1 y| := by
            simpa [abs_mul] using abs_add_le
              ((2 : ℝ)⁻¹ * (x i * H (n + 1) n b x - y i * H (n + 1) n b y))
              (σ1 * (H n (n - 1) s1 x - H n (n - 1) s1 y))
      _ ≤ (2 : ℝ)⁻¹ * ((K * (2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) * P) + K ^ 3 * P) * ‖x - y‖) +
            ((n + 1 : ℕ) : ℝ) * ((2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) * P) * ‖x - y‖) := by
            have := mul_le_mul_of_nonneg_left (hl_1ax x hx y hy)
              (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
            have := mul_le_mul hσ1_le (hl_1b x hx y hy) (abs_nonneg _) (by positivity)
            linarith
      _ ≤ 32 * K ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * P * ‖x - y‖ := by
            have hfact : (2 : ℝ)⁻¹ * ((K * (2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) * P) + K ^ 3 * P) *
                  ‖x - y‖) +
                ((n + 1 : ℕ) : ℝ) * (2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) * P * ‖x - y‖) =
                ((2 : ℝ)⁻¹ * (K * (2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) * P) + K ^ 3 * P) +
                  ((n + 1 : ℕ) : ℝ) * (2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) * P)) * ‖x - y‖ := by ring
            rw [hfact]
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            have hK56 : K ^ 5 ≤ K ^ 6 := hKp 5 6 (by omega)
            have hK46 : K ^ 4 ≤ K ^ 6 := hKp 4 6 (by omega)
            have hK36 : K ^ 3 ≤ K ^ 6 := hKp 3 6 (by omega)
            set N3 := ((n + 1 : ℕ) : ℝ) ^ 3
            have h1N3 : (1 : ℝ) ≤ N3 := hN.trans (hN2.trans hN3)
            have hN13 : ((n + 1 : ℕ) : ℝ) ≤ N3 := hN2.trans hN3
            have hN23 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ N3 := hN3
            have m1 : K ^ 5 * ((n + 1 : ℕ) : ℝ) * P ≤ K ^ 6 * N3 * P :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hK56 hN13 (Nat.cast_nonneg _) (pow_nonneg hKpos.le 6)) hP
            have m2 : K ^ 3 * P ≤ K ^ 6 * N3 * P := by
              rw [show K ^ 3 * P = K ^ 3 * 1 * P by ring]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hK36 h1N3 zero_le_one (pow_nonneg hKpos.le 6)) hP
            have m3 : K ^ 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * P ≤ K ^ 6 * N3 * P :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hK46 hN23 (sq_nonneg _) (pow_nonneg hKpos.le 6)) hP
            have eA : (2 : ℝ)⁻¹ * (K * (2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) * P) + K ^ 3 * P) =
                K ^ 5 * ((n + 1 : ℕ) : ℝ) * P + (2 : ℝ)⁻¹ * (K ^ 3 * P) := by ring
            have eB : ((n + 1 : ℕ) : ℝ) * (2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) * P) =
                2 * (K ^ 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * P) := by ring
            have hnn : 0 ≤ K ^ 6 * N3 * P := by positivity
            linarith [eA, eB]
  -- Second partial derivative ∂ⱼ (∂ᵢ (H n n b))
  rcases hdH (n + 1) n b j with ⟨s2, σ2, hσ2, h2aeq⟩
  rcases hdH n (n - 1) s1 j with ⟨s3, σ3, hσ3, h2beq⟩
  have hσ2_le : |σ2| ≤ ((n + 1 : ℕ) : ℝ) := hσ2.trans (by exact_mod_cast Nat.le_succ n)
  have hσ3_le : |σ3| ≤ ((n + 1 : ℕ) : ℝ) :=
    hσ3.trans (Nat.cast_le.mpr (by omega : n - 1 ≤ n + 1))
  have h2eq : partialDeriv j (partialDeriv i (H n n b)) = fun y =>
      (2 : ℝ)⁻¹ * ((if i = j then (1 : ℝ) else 0) * H (n + 1) n b y) +
      (4 : ℝ)⁻¹ * (y i * (y j * H (n + 2) n b y)) +
      ((2 : ℝ)⁻¹ * σ2) * (y i * H (n + 1) (n - 1) s2 y) +
      ((2 : ℝ)⁻¹ * σ1) * (y j * H (n + 1) (n - 1) s1 y) +
      (σ1 * σ3) * H n (n - 1 - 1) s3 y := by
    ext y
    rw [h1eq]
    have hd_a : DifferentiableAt ℝ (fun z => (2 : ℝ)⁻¹ * (z i * H (n + 1) n b z)) y :=
      ((differentiableAt_coord i y).mul
        ((hH_c2 (n + 1) n b).contDiffAt.differentiableAt (by norm_num))).const_mul _
    have hd_b : DifferentiableAt ℝ (fun z => σ1 * H n (n - 1) s1 z) y :=
      ((hH_c2 n (n - 1) s1).contDiffAt.differentiableAt (by norm_num)).const_mul _
    rw [partialDeriv_add hd_a hd_b j,
      partialDeriv_const_mul (2 : ℝ)⁻¹
        (show DifferentiableAt ℝ (fun z => z i * H (n + 1) n b z) y from
          (differentiableAt_coord i y).mul
            ((hH_c2 (n + 1) n b).contDiffAt.differentiableAt (by norm_num))) j,
      partialDeriv_mul (differentiableAt_coord i y)
        ((hH_c2 (n + 1) n b).contDiffAt.differentiableAt (by norm_num)) j,
      partialDeriv_coord i j y,
      partialDeriv_const_mul σ1
        ((hH_c2 n (n - 1) s1).contDiffAt.differentiableAt (by norm_num)) j,
      h2aeq, h2beq]
    ring
  rcases hsub_bd_lip n (n + 2) n (by omega) le_rfl (by omega) b with ⟨hb_c, hl_c⟩
  rcases hmul_x (H (n + 2) n b) (K ^ 3 * P) (2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) * P) j
    (by positivity) (by positivity) hb_c hl_c with ⟨hb_cj, hl_cj⟩
  rcases hmul_x (fun z => z j * H (n + 2) n b z) (K * (K ^ 3 * P))
    (K * (2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) * P) + K ^ 3 * P) i
    (by positivity) (by positivity) hb_cj hl_cj with ⟨hb_cij, hl_cij⟩
  rcases hsub_bd_lip n (n + 1) (n - 1) (by omega) (by omega) (by omega) s2 with ⟨hb_d, hl_d⟩
  rcases hmul_x (H (n + 1) (n - 1) s2) (K ^ 3 * P) (2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) * P) i
    (by positivity) (by positivity) hb_d hl_d with ⟨hb_di, hl_di⟩
  rcases hsub_bd_lip n (n + 1) (n - 1) (by omega) (by omega) (by omega) s1 with ⟨hb_e, hl_e⟩
  rcases hmul_x (H (n + 1) (n - 1) s1) (K ^ 3 * P) (2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) * P) j
    (by positivity) (by positivity) hb_e hl_e with ⟨hb_ej, hl_ej⟩
  rcases hsub_bd_lip n n (n - 1 - 1) le_rfl (by omega) (by omega) s3 with ⟨hb_f, hl_f⟩
  have hδ_le : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  have hK46 : K ^ 4 ≤ K ^ 6 := hKp 4 6 (by omega)
  have h2_bd : ∀ x ∈ Metric.closedBall 0 r₀,
      |partialDeriv j (partialDeriv i (H n n b)) x| ≤
        32 * K ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * P := by
    intro x hx
    rw [h2eq]
    have t1 : |(2 : ℝ)⁻¹ * ((if i = j then (1 : ℝ) else 0) * H (n + 1) n b x)| ≤ K ^ 3 * P := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹)]
      have := mul_le_mul hδ_le (hb_1a x hx) (abs_nonneg _) zero_le_one
      nlinarith [pow_pos hKpos 3]
    have t2 : |(4 : ℝ)⁻¹ * (x i * (x j * H (n + 2) n b x))| ≤ K ^ 5 * P := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹)]
      have := hb_cij x hx
      nlinarith [show K * (K * (K ^ 3 * P)) = K ^ 5 * P by ring, pow_pos hKpos 5]
    have t3 : |((2 : ℝ)⁻¹ * σ2) * (x i * H (n + 1) (n - 1) s2 x)| ≤
        K ^ 4 * ((n + 1 : ℕ) : ℝ) * P := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹)]
      have hm := mul_le_mul hσ2_le (hb_di x hx) (abs_nonneg _) (by positivity)
      have heq : ((n + 1 : ℕ) : ℝ) * (K * (K ^ 3 * P)) = K ^ 4 * ((n + 1 : ℕ) : ℝ) * P := by ring
      rw [heq] at hm
      have hnn : 0 ≤ K ^ 4 * ((n + 1 : ℕ) : ℝ) * P := by positivity
      linarith [mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    have t4 : |((2 : ℝ)⁻¹ * σ1) * (x j * H (n + 1) (n - 1) s1 x)| ≤
        K ^ 4 * ((n + 1 : ℕ) : ℝ) * P := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹)]
      have hm := mul_le_mul hσ1_le (hb_ej x hx) (abs_nonneg _) (by positivity)
      have heq : ((n + 1 : ℕ) : ℝ) * (K * (K ^ 3 * P)) = K ^ 4 * ((n + 1 : ℕ) : ℝ) * P := by ring
      rw [heq] at hm
      have hnn : 0 ≤ K ^ 4 * ((n + 1 : ℕ) : ℝ) * P := by positivity
      linarith [mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    have t5 : |(σ1 * σ3) * H n (n - 1 - 1) s3 x| ≤
        K ^ 3 * ((n + 1 : ℕ) : ℝ) ^ 2 * P := by
      rw [abs_mul, abs_mul]
      have hss : |σ1| * |σ3| ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul hσ1_le hσ3_le (abs_nonneg _) (by positivity)
      have := mul_le_mul hss (hb_f x hx) (abs_nonneg _) (by positivity)
      nlinarith [show ((n + 1 : ℕ) : ℝ) ^ 2 * (K ^ 3 * P) =
        K ^ 3 * ((n + 1 : ℕ) : ℝ) ^ 2 * P by ring]

    exact abs_add5_le t1 t2 t3 t4 t5 (bd2_sum_le hK1 hP)
  have h2_lip : ∀ x ∈ Metric.closedBall 0 r₀, ∀ y ∈ Metric.closedBall 0 r₀,
      |partialDeriv j (partialDeriv i (H n n b)) x -
        partialDeriv j (partialDeriv i (H n n b)) y| ≤
        32 * K ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * P * ‖x - y‖ := by
    intro x hx y hy
    rw [h2eq]
    set a1 := (2 : ℝ)⁻¹ * (if i = j then (1 : ℝ) else 0)
    set a2 := (4 : ℝ)⁻¹
    set a3 := (2 : ℝ)⁻¹ * σ2
    set a4 := (2 : ℝ)⁻¹ * σ1
    set a5 := σ1 * σ3
    have hsplit : (a1 * H (n + 1) n b x + a2 * (x i * (x j * H (n + 2) n b x)) +
        a3 * (x i * H (n + 1) (n - 1) s2 x) + a4 * (x j * H (n + 1) (n - 1) s1 x) +
        a5 * H n (n - 1 - 1) s3 x) -
      (a1 * H (n + 1) n b y + a2 * (y i * (y j * H (n + 2) n b y)) +
        a3 * (y i * H (n + 1) (n - 1) s2 y) + a4 * (y j * H (n + 1) (n - 1) s1 y) +
        a5 * H n (n - 1 - 1) s3 y) =
      a1 * (H (n + 1) n b x - H (n + 1) n b y) +
      a2 * (x i * (x j * H (n + 2) n b x) - y i * (y j * H (n + 2) n b y)) +
      a3 * (x i * H (n + 1) (n - 1) s2 x - y i * H (n + 1) (n - 1) s2 y) +
      a4 * (x j * H (n + 1) (n - 1) s1 x - y j * H (n + 1) (n - 1) s1 y) +
      a5 * (H n (n - 1 - 1) s3 x - H n (n - 1 - 1) s3 y) := by ring
    have ha_rew : ∀ z : Plane, (2 : ℝ)⁻¹ * ((if i = j then (1 : ℝ) else 0) * H (n + 1) n b z) =
        a1 * H (n + 1) n b z := fun z => by dsimp only [a1]; ring
    simp_rw [ha_rew]
    change |(a1 * H (n + 1) n b x + a2 * (x i * (x j * H (n + 2) n b x)) +
        a3 * (x i * H (n + 1) (n - 1) s2 x) + a4 * (x j * H (n + 1) (n - 1) s1 x) +
        a5 * H n (n - 1 - 1) s3 x) - _| ≤ _
    rw [hsplit]
    have e1 : |a1 * (H (n + 1) n b x - H (n + 1) n b y)| ≤
        2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) * P * ‖x - y‖ := by
      rw [abs_mul]
      have ha1 : |a1| ≤ 1 := by
        dsimp only [a1]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]; linarith
      exact (mul_le_mul ha1 (hl_1a x hx y hy) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have e2 : |a2 * (x i * (x j * H (n + 2) n b x) - y i * (y j * H (n + 2) n b y))| ≤
        4 * K ^ 6 * ((n + 1 : ℕ) : ℝ) * P * ‖x - y‖ := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < a2)]
      refine (mul_le_mul_of_nonneg_left (hl_cij x hx y hy) (by positivity)).trans ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hsimp : K * (K * (2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) * P) + K ^ 3 * P) + K * (K ^ 3 * P) =
          2 * K ^ 6 * ((n + 1 : ℕ) : ℝ) * P + 2 * K ^ 4 * P := by ring
      rw [hsimp]
      have h1 : K ^ 4 * P ≤ K ^ 6 * ((n + 1 : ℕ) : ℝ) * P := by
        have := mul_le_mul_of_nonneg_right hK46 hP
        have h2 := mul_le_mul_of_nonneg_left hN (mul_nonneg (pow_nonneg hKpos.le 6) hP)
        linarith
      have hnn : 0 ≤ K ^ 6 * ((n + 1 : ℕ) : ℝ) * P := by positivity
      dsimp only [a2]; linarith
    have e3 : |a3 * (x i * H (n + 1) (n - 1) s2 x - y i * H (n + 1) (n - 1) s2 y)| ≤
        3 * K ^ 5 * ((n + 1 : ℕ) : ℝ) ^ 2 * P * ‖x - y‖ := by
      rw [abs_mul]
      have ha3 : |a3| ≤ ((n + 1 : ℕ) : ℝ) := by
        dsimp only [a3]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]; linarith
      refine (mul_le_mul ha3 (hl_di x hx y hy) (abs_nonneg _) (by positivity)).trans ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hsimp : ((n + 1 : ℕ) : ℝ) * (K * (2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) * P) + K ^ 3 * P) =
          2 * K ^ 5 * ((n + 1 : ℕ) : ℝ) ^ 2 * P + K ^ 3 * ((n + 1 : ℕ) : ℝ) * P := by ring
      rw [hsimp]
      have h1 : K ^ 3 * ((n + 1 : ℕ) : ℝ) * P ≤ K ^ 5 * ((n + 1 : ℕ) : ℝ) ^ 2 * P :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (hKp 3 5 (by omega)) hN2 (Nat.cast_nonneg _) (pow_nonneg hKpos.le 5)) hP
      linarith
    have e4 : |a4 * (x j * H (n + 1) (n - 1) s1 x - y j * H (n + 1) (n - 1) s1 y)| ≤
        3 * K ^ 5 * ((n + 1 : ℕ) : ℝ) ^ 2 * P * ‖x - y‖ := by
      rw [abs_mul]
      have ha4 : |a4| ≤ ((n + 1 : ℕ) : ℝ) := by
        dsimp only [a4]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]; linarith
      refine (mul_le_mul ha4 (hl_ej x hx y hy) (abs_nonneg _) (by positivity)).trans ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hsimp : ((n + 1 : ℕ) : ℝ) * (K * (2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) * P) + K ^ 3 * P) =
          2 * K ^ 5 * ((n + 1 : ℕ) : ℝ) ^ 2 * P + K ^ 3 * ((n + 1 : ℕ) : ℝ) * P := by ring
      rw [hsimp]
      have h1 : K ^ 3 * ((n + 1 : ℕ) : ℝ) * P ≤ K ^ 5 * ((n + 1 : ℕ) : ℝ) ^ 2 * P :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (hKp 3 5 (by omega)) hN2 (Nat.cast_nonneg _) (pow_nonneg hKpos.le 5)) hP
      linarith
    have e5 : |a5 * (H n (n - 1 - 1) s3 x - H n (n - 1 - 1) s3 y)| ≤
        2 * K ^ 4 * ((n + 1 : ℕ) : ℝ) ^ 3 * P * ‖x - y‖ := by
      rw [abs_mul]
      have ha5 : |a5| ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
        dsimp only [a5]; rw [abs_mul, sq]
        exact mul_le_mul hσ1_le hσ3_le (abs_nonneg _) (Nat.cast_nonneg _)
      refine (mul_le_mul ha5 (hl_f x hx y hy) (abs_nonneg _) (sq_nonneg _)).trans ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact le_of_eq (by ring)
    refine abs_add5_le e1 e2 e3 e4 e5 ?_
    have hsum := lip2_sum_le hK1 hP (norm_nonneg (x - y)) (n := n)
    linarith [hsum]
  exact ⟨h1_bd, h2_bd, h1_lip, h2_lip⟩

private lemma summable_cube_geom {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 3 * ρ ^ n := by
  have h1 : Summable fun n : ℕ => (n : ℝ) ^ 3 * ρ ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one 3 (by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0])
  have h2 : Summable fun n : ℕ => (n : ℝ) ^ 2 * ρ ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0])
  have h3 : Summable fun n : ℕ => (n : ℝ) * ρ ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0])
  have h4 : Summable fun n : ℕ => ρ ^ n := summable_geometric_of_lt_one hρ0 hρ1
  have heq : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 3 * ρ ^ n) =
      fun n : ℕ => (n : ℝ) ^ 3 * ρ ^ n + 3 * ((n : ℝ) ^ 2 * ρ ^ n) +
        3 * ((n : ℝ) * ρ ^ n) + ρ ^ n := by
    ext n; push_cast; ring
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ 3 * ρ ^ n + 3 * ((n : ℝ) ^ 2 * ρ ^ n) +
      3 * ((n : ℝ) * ρ ^ n) + ρ ^ n) :=
    ((h1.add (h2.mul_left 3)).add (h3.mul_left 3)).add h4
  rwa [heq]

private lemma helmholtz_series_c2_and_pde {R A : ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    {a b : ℕ → ℝ} (ha : ∀ n, |a n| ≤ A) (hb : ∀ n, |b n| ≤ A) :
    let v : Plane → ℝ := fun x => ∑' n : ℕ, (a n * uRe R n x + b n * uIm R n x)
    ContDiffOn ℝ 2 v (Metric.ball 0 R) ∧ ∀ x ∈ Metric.ball 0 R, laplacian v x = v x := by
  intro v
  let g : ℕ → Plane → ℝ := fun n x => a n * uRe R n x + b n * uIm R n x
  have hg_c2 : ∀ n, ContDiff ℝ 2 (g n) := fun n =>
    (contDiff_const.mul (contDiff_uRe n)).add (contDiff_const.mul (contDiff_uIm n))
  have hg_lap : ∀ n x, laplacian (g n) x = g n x := fun n x => by
    dsimp only [g]
    rw [laplacian_add (contDiff_const.mul (contDiff_uRe n)).contDiffAt
        (contDiff_const.mul (contDiff_uIm n)).contDiffAt,
      laplacian_const_mul _ (contDiff_uRe n).contDiffAt,
      laplacian_const_mul _ (contDiff_uIm n).contDiffAt,
      laplacian_uRe, laplacian_uIm]
  suffices hloc : ∀ x₀ ∈ Metric.ball (0 : Plane) R,
      ContDiffAt ℝ 2 v x₀ ∧ laplacian v x₀ = v x₀ by
    exact ⟨fun x hx => (hloc x hx).1.contDiffWithinAt, fun x hx => (hloc x hx).2⟩
  intro x₀ hx₀
  have hx₀n : ‖x₀‖ < R := by simpa [Metric.mem_ball] using hx₀
  let r₀ := (‖x₀‖ + R) / 2
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith [norm_nonneg x₀]
  have hr₀_lt : r₀ < R := by dsimp only [r₀]; linarith
  let δ := r₀ - ‖x₀‖
  have hδ : 0 < δ := by dsimp only [δ, r₀]; linarith
  have hsub_ball : Metric.ball x₀ δ ⊆ Metric.closedBall 0 r₀ := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have : ‖x - x₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have htr : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - x₀) x₀
    linarith
  rcases uRe_uIm_deriv_bounds hR hr₀_pos hr₀_lt.le with ⟨C, hC, hbd⟩
  let M : ℕ → ℝ := fun n => 2 * A * (C + 1) * ((n + 1 : ℕ) : ℝ) ^ 3 * (r₀ / R) ^ n
  have hM_nn : ∀ n, 0 ≤ M n := fun n => by
    have := pow_nonneg (div_nonneg hr₀_pos.le hR.le) n; positivity
  have hM_sum : Summable M := by
    have : M = fun n => (2 * A * (C + 1)) * (((n + 1 : ℕ) : ℝ) ^ 3 * (r₀ / R) ^ n) := by
      ext n; dsimp only [M]; ring
    rw [this]
    exact (summable_cube_geom (div_nonneg hr₀_pos.le hR.le)
      ((div_lt_one hR).mpr hr₀_lt)).mul_left _
  have hg_bd : ∀ n, ∀ x ∈ Metric.closedBall 0 r₀, |g n x| ≤ M n := fun n x hx => by
    have hN : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 3 := by
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact one_le_pow₀ h1
    have hP : 0 ≤ (r₀ / R) ^ n := pow_nonneg (div_nonneg hr₀_pos.le hR.le) n
    dsimp only [g, M]
    calc |a n * uRe R n x + b n * uIm R n x|
        ≤ |a n| * |uRe R n x| + |b n| * |uIm R n x| := by
            simpa [abs_mul] using abs_add_le (a n * uRe R n x) (b n * uIm R n x)
      _ ≤ A * (r₀ / R) ^ n + A * (r₀ / R) ^ n := by
            have := mul_le_mul (ha n) (abs_uRe_le hR hr₀_pos.le hr₀_lt.le n hx) (abs_nonneg _) hA
            have := mul_le_mul (hb n) (abs_uIm_le hR hr₀_pos.le hr₀_lt.le n hx) (abs_nonneg _) hA
            linarith
      _ ≤ 2 * A * (C + 1) * ((n + 1 : ℕ) : ℝ) ^ 3 * (r₀ / R) ^ n := by
            have h1 : 2 * A ≤ 2 * A * (C + 1) := by nlinarith
            have h2 : 2 * A * (C + 1) ≤ 2 * A * (C + 1) * ((n + 1 : ℕ) : ℝ) ^ 3 :=
              le_mul_of_one_le_right (by positivity) hN
            have := mul_le_mul_of_nonneg_right (h1.trans h2) hP
            linarith
  have hd1_eq : ∀ n i x, partialDeriv i (g n) x =
      a n * partialDeriv i (uRe R n) x + b n * partialDeriv i (uIm R n) x := fun n i x => by
    dsimp only [g]
    rw [partialDeriv_add
        ((contDiff_uRe n).contDiffAt.differentiableAt (by norm_num) |>.const_mul _)
        ((contDiff_uIm n).contDiffAt.differentiableAt (by norm_num) |>.const_mul _) i,
      partialDeriv_const_mul _ ((contDiff_uRe n).contDiffAt.differentiableAt (by norm_num)) i,
      partialDeriv_const_mul _ ((contDiff_uIm n).contDiffAt.differentiableAt (by norm_num)) i]
  have hd2_eq : ∀ n i j x, partialDeriv j (partialDeriv i (g n)) x =
      a n * partialDeriv j (partialDeriv i (uRe R n)) x +
        b n * partialDeriv j (partialDeriv i (uIm R n)) x := fun n i j x => by
    rw [show partialDeriv i (g n) = _ from funext (hd1_eq n i)]
    rw [partialDeriv_add
        ((partialDeriv_differentiableAt (contDiff_uRe n).contDiffAt i).const_mul _)
        ((partialDeriv_differentiableAt (contDiff_uIm n).contDiffAt i).const_mul _) j,
      partialDeriv_const_mul _ (partialDeriv_differentiableAt (contDiff_uRe n).contDiffAt i) j,
      partialDeriv_const_mul _ (partialDeriv_differentiableAt (contDiff_uIm n).contDiffAt i) j]
  have hd1_bd : ∀ n i, ∀ x ∈ Metric.closedBall 0 r₀, |partialDeriv i (g n) x| ≤ M n := by
    intro n i x hx
    rw [hd1_eq]
    have hre := (hbd n true i 0).1 x hx
    have him := (hbd n false i 0).1 x hx
    have hP : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * (r₀ / R) ^ n := by
      have := pow_nonneg (div_nonneg hr₀_pos.le hR.le) n; positivity
    calc |a n * partialDeriv i (uRe R n) x + b n * partialDeriv i (uIm R n) x|
        ≤ |a n| * |partialDeriv i (uRe R n) x| + |b n| * |partialDeriv i (uIm R n) x| :=
            abs_add_mul_le _ _ _ _
      _ ≤ A * (C * ((n + 1 : ℕ) : ℝ) ^ 3 * (r₀ / R) ^ n) +
            A * (C * ((n + 1 : ℕ) : ℝ) ^ 3 * (r₀ / R) ^ n) := by
            exact add_le_add (mul_le_mul (ha n) hre (abs_nonneg _) hA)
              (mul_le_mul (hb n) him (abs_nonneg _) hA)
      _ ≤ M n := by dsimp only [M]; nlinarith
  have hd1_lip : ∀ n i, ∀ x ∈ Metric.closedBall 0 r₀, ∀ y ∈ Metric.closedBall 0 r₀,
      |partialDeriv i (g n) x - partialDeriv i (g n) y| ≤ M n * ‖x - y‖ := by
    intro n i x hx y hy
    rw [hd1_eq, hd1_eq]
    have hre := (hbd n true i 0).2.2.1 x hx y hy
    have him := (hbd n false i 0).2.2.1 x hx y hy
    have hsplit : (a n * partialDeriv i (uRe R n) x + b n * partialDeriv i (uIm R n) x) -
        (a n * partialDeriv i (uRe R n) y + b n * partialDeriv i (uIm R n) y) =
        a n * (partialDeriv i (uRe R n) x - partialDeriv i (uRe R n) y) +
        b n * (partialDeriv i (uIm R n) x - partialDeriv i (uIm R n) y) := by ring
    rw [hsplit]
    have hP : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * (r₀ / R) ^ n * ‖x - y‖ := by
      have := pow_nonneg (div_nonneg hr₀_pos.le hR.le) n; positivity
    calc _ ≤ |a n| * |partialDeriv i (uRe R n) x - partialDeriv i (uRe R n) y| +
              |b n| * |partialDeriv i (uIm R n) x - partialDeriv i (uIm R n) y| :=
            abs_add_mul_le _ _ _ _
      _ ≤ A * (C * ((n + 1 : ℕ) : ℝ) ^ 3 * (r₀ / R) ^ n * ‖x - y‖) +
            A * (C * ((n + 1 : ℕ) : ℝ) ^ 3 * (r₀ / R) ^ n * ‖x - y‖) := by
            exact add_le_add (mul_le_mul (ha n) hre (abs_nonneg _) hA)
              (mul_le_mul (hb n) him (abs_nonneg _) hA)
      _ ≤ M n * ‖x - y‖ := by dsimp only [M]; nlinarith
  have hd2_bd : ∀ n i j, ∀ x ∈ Metric.closedBall 0 r₀,
      |partialDeriv j (partialDeriv i (g n)) x| ≤ M n := by
    intro n i j x hx
    rw [hd2_eq]
    have hre := (hbd n true i j).2.1 x hx
    have him := (hbd n false i j).2.1 x hx
    have hP : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * (r₀ / R) ^ n := by
      have := pow_nonneg (div_nonneg hr₀_pos.le hR.le) n; positivity
    calc _ ≤ |a n| * |partialDeriv j (partialDeriv i (uRe R n)) x| +
              |b n| * |partialDeriv j (partialDeriv i (uIm R n)) x| :=
            abs_add_mul_le _ _ _ _
      _ ≤ A * (C * ((n + 1 : ℕ) : ℝ) ^ 3 * (r₀ / R) ^ n) +
            A * (C * ((n + 1 : ℕ) : ℝ) ^ 3 * (r₀ / R) ^ n) := by
            exact add_le_add (mul_le_mul (ha n) hre (abs_nonneg _) hA)
              (mul_le_mul (hb n) him (abs_nonneg _) hA)
      _ ≤ M n := by dsimp only [M]; nlinarith
  have hd2_lip : ∀ n i j, ∀ x ∈ Metric.closedBall 0 r₀, ∀ y ∈ Metric.closedBall 0 r₀,
      |partialDeriv j (partialDeriv i (g n)) x - partialDeriv j (partialDeriv i (g n)) y| ≤
        M n * ‖x - y‖ := by
    intro n i j x hx y hy
    rw [hd2_eq, hd2_eq]
    have hre := (hbd n true i j).2.2.2 x hx y hy
    have him := (hbd n false i j).2.2.2 x hx y hy
    have hsplit : (a n * partialDeriv j (partialDeriv i (uRe R n)) x +
        b n * partialDeriv j (partialDeriv i (uIm R n)) x) -
      (a n * partialDeriv j (partialDeriv i (uRe R n)) y +
        b n * partialDeriv j (partialDeriv i (uIm R n)) y) =
      a n * (partialDeriv j (partialDeriv i (uRe R n)) x -
        partialDeriv j (partialDeriv i (uRe R n)) y) +
      b n * (partialDeriv j (partialDeriv i (uIm R n)) x -
        partialDeriv j (partialDeriv i (uIm R n)) y) := by ring
    rw [hsplit]
    have hP : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * (r₀ / R) ^ n * ‖x - y‖ := by
      have := pow_nonneg (div_nonneg hr₀_pos.le hR.le) n; positivity
    calc _ ≤ |a n| * |partialDeriv j (partialDeriv i (uRe R n)) x -
                partialDeriv j (partialDeriv i (uRe R n)) y| +
              |b n| * |partialDeriv j (partialDeriv i (uIm R n)) x -
                partialDeriv j (partialDeriv i (uIm R n)) y| :=
            abs_add_mul_le _ _ _ _
      _ ≤ A * (C * ((n + 1 : ℕ) : ℝ) ^ 3 * (r₀ / R) ^ n * ‖x - y‖) +
            A * (C * ((n + 1 : ℕ) : ℝ) ^ 3 * (r₀ / R) ^ n * ‖x - y‖) := by
            exact add_le_add (mul_le_mul (ha n) hre (abs_nonneg _) hA)
              (mul_le_mul (hb n) him (abs_nonneg _) hA)
      _ ≤ M n * ‖x - y‖ := by dsimp only [M]; nlinarith
  have hsum_g : ∀ x ∈ Metric.closedBall 0 r₀, Summable fun n => g n x := fun x hx =>
    Summable.of_norm_bounded hM_sum fun n => by
      simpa [Real.norm_eq_abs] using hg_bd n x hx
  have hsum_d1 : ∀ i, ∀ x ∈ Metric.closedBall 0 r₀, Summable fun n => partialDeriv i (g n) x :=
    fun i x hx => Summable.of_norm_bounded hM_sum fun n => by
      simpa [Real.norm_eq_abs] using hd1_bd n i x hx
  have hsum_d2 : ∀ i j, ∀ x ∈ Metric.closedBall 0 r₀,
      Summable fun n => partialDeriv j (partialDeriv i (g n)) x :=
    fun i j x hx => Summable.of_norm_bounded hM_sum fun n => by
      simpa [Real.norm_eq_abs] using hd2_bd n i j x hx
  let v1 : Fin 2 → Plane → ℝ := fun i x => ∑' n, partialDeriv i (g n) x
  let v2 : Fin 2 → Fin 2 → Plane → ℝ := fun i j x => ∑' n, partialDeriv j (partialDeriv i (g n)) x
  have hv_fderiv : ∀ x ∈ Metric.ball x₀ δ,
      HasFDerivAt v (v1 0 x • projCLM 0 + v1 1 x • projCLM 1) x := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hx)
    refine hasFDerivAt_tsum_plane hε hM_nn hM_sum
      (fun y hy => hsum_g y (hsub_ball (hball hy)))
      (hsum_d1 0 x (hsub_ball hx)) (hsum_d1 1 x (hsub_ball hx))
      (fun n y _ => by
        have hd := (hg_c2 n).contDiffAt.differentiableAt
          (by norm_num : (2 : WithTop ℕ∞) ≠ 0) (x := y)
        rw [← fderiv_eq_partialDerivs hd]
        exact hd.hasFDerivAt)
      (fun n y hy => hd1_lip n 0 y (hsub_ball (hball hy)) x (hsub_ball hx))
      (fun n y hy => hd1_lip n 1 y (hsub_ball (hball hy)) x (hsub_ball hx))
  have hv1_fderiv : ∀ i, ∀ x ∈ Metric.ball x₀ δ,
      HasFDerivAt (v1 i) (v2 i 0 x • projCLM 0 + v2 i 1 x • projCLM 1) x := by
    intro i x hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hx)
    refine hasFDerivAt_tsum_plane hε hM_nn hM_sum
      (fun y hy => hsum_d1 i y (hsub_ball (hball hy)))
      (hsum_d2 i 0 x (hsub_ball hx)) (hsum_d2 i 1 x (hsub_ball hx))
      (fun n y _ => by
        have hd := partialDeriv_differentiableAt ((hg_c2 n).contDiffAt (x := y)) i
        rw [← fderiv_eq_partialDerivs hd]
        exact hd.hasFDerivAt)
      (fun n y hy => hd2_lip n i 0 y (hsub_ball (hball hy)) x (hsub_ball hx))
      (fun n y hy => hd2_lip n i 1 y (hsub_ball (hball hy)) x (hsub_ball hx))
  have hv2_cont : ∀ i j, ContinuousOn (v2 i j) (Metric.ball x₀ δ) := by
    intro i j
    rw [Metric.continuousOn_iff]
    intro y hy ε hε
    let S := ∑' n, M n
    have hS : 0 ≤ S := tsum_nonneg hM_nn
    refine ⟨ε / (S + 1), div_pos hε (by linarith), fun x hx hxy => ?_⟩
    have hxe : ‖x - y‖ < ε / (S + 1) := by rwa [dist_eq_norm] at hxy
    rw [Real.dist_eq]
    have hdiff : v2 i j x - v2 i j y =
        ∑' n, (partialDeriv j (partialDeriv i (g n)) x -
          partialDeriv j (partialDeriv i (g n)) y) :=
      ((hsum_d2 i j x (hsub_ball hx)).tsum_sub (hsum_d2 i j y (hsub_ball hy))).symm
    rw [hdiff]
    have hrem : ∀ n, |partialDeriv j (partialDeriv i (g n)) x -
        partialDeriv j (partialDeriv i (g n)) y| ≤ M n * ‖x - y‖ := fun n =>
      hd2_lip n i j x (hsub_ball hx) y (hsub_ball hy)
    have habs_s : Summable fun n => |partialDeriv j (partialDeriv i (g n)) x -
        partialDeriv j (partialDeriv i (g n)) y| :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hrem (hM_sum.mul_right _)
    have hns : Summable fun n =>
        ‖partialDeriv j (partialDeriv i (g n)) x -
          partialDeriv j (partialDeriv i (g n)) y‖ := by
      simpa only [Real.norm_eq_abs] using habs_s
    have h1 := norm_tsum_le_tsum_norm hns
    simp only [Real.norm_eq_abs] at h1
    have h2 : |∑' n, (partialDeriv j (partialDeriv i (g n)) x -
        partialDeriv j (partialDeriv i (g n)) y)| ≤ S * ‖x - y‖ := by
      calc _ ≤ ∑' n, |partialDeriv j (partialDeriv i (g n)) x -
                partialDeriv j (partialDeriv i (g n)) y| := h1
        _ ≤ ∑' n, (M n * ‖x - y‖) := habs_s.tsum_le_tsum hrem (hM_sum.mul_right _)
        _ = S * ‖x - y‖ := tsum_mul_right
    have h3 : (S + 1) * ‖x - y‖ < ε := by
      have := (lt_div_iff₀ (show 0 < S + 1 by linarith)).mp hxe
      linarith
    nlinarith [norm_nonneg (x - y)]
  have hv1_c1 : ∀ i, ContDiffAt ℝ 1 (v1 i) x₀ := by
    intro i
    have h1eq : (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 := rfl
    rw [h1eq, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun x => v2 i 0 x • projCLM 0 + v2 i 1 x • projCLM 1,
      ⟨Metric.ball x₀ δ, Metric.ball_mem_nhds x₀ hδ, hv1_fderiv i⟩,
      contDiffAt_zero.mpr ⟨Metric.ball x₀ δ, Metric.ball_mem_nhds x₀ hδ,
        ((hv2_cont i 0).smul continuousOn_const).add ((hv2_cont i 1).smul continuousOn_const)⟩⟩
  have hv_c2 : ContDiffAt ℝ 2 v x₀ := by
    have h2eq : (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := rfl
    rw [h2eq, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun x => v1 0 x • projCLM 0 + v1 1 x • projCLM 1,
      ⟨Metric.ball x₀ δ, Metric.ball_mem_nhds x₀ hδ, hv_fderiv⟩,
      ((hv1_c1 0).smul contDiffAt_const).add ((hv1_c1 1).smul contDiffAt_const)⟩
  have hpd_v : ∀ i, partialDeriv i v =ᶠ[nhds x₀] v1 i := fun i =>
    Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hδ) fun x hx => by
      rw [partialDeriv_of_hasFDerivAt (hv_fderiv x hx) i]
      fin_cases i <;> simp [projCLM_eVec, smul_eq_mul]
  have hpd2_v : ∀ i, partialDeriv i (partialDeriv i v) x₀ = v2 i i x₀ := fun i => by
    rw [partialDeriv_congr (hpd_v i) i,
      partialDeriv_of_hasFDerivAt (hv1_fderiv i x₀ (Metric.mem_ball_self hδ)) i]
    fin_cases i <;> simp [projCLM_eVec, smul_eq_mul]
  refine ⟨hv_c2, ?_⟩
  rw [laplacian, hpd2_v 0, hpd2_v 1]
  have hx₀c : x₀ ∈ Metric.closedBall 0 r₀ := hsub_ball (Metric.mem_ball_self hδ)
  dsimp only [v2, v]
  rw [← (hsum_d2 0 0 x₀ hx₀c).tsum_add (hsum_d2 1 1 x₀ hx₀c)]
  congr 1; ext n
  exact hg_lap n x₀

/-! ### Section 4: Helmholtz Poisson kernel and explicit elliptic measure on `ball 0 R` -/

private noncomputable def circPt (R φ : ℝ) : Plane :=
  (R * Real.cos φ) • eVec 0 + (R * Real.sin φ) • eVec 1

private lemma circPt_apply_zero (R φ : ℝ) : circPt R φ 0 = R * Real.cos φ := by
  simp [circPt, eVec]

private lemma circPt_apply_one (R φ : ℝ) : circPt R φ 1 = R * Real.sin φ := by
  simp [circPt, eVec]

private lemma continuous_circPt (R : ℝ) : Continuous (circPt R) :=
  ((continuous_const.mul Real.continuous_cos).smul continuous_const).add
    ((continuous_const.mul Real.continuous_sin).smul continuous_const)

private lemma circPt_mem_sphere {R : ℝ} (hR : 0 ≤ R) (φ : ℝ) :
    circPt R φ ∈ Metric.sphere (0 : Plane) R := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖circPt R φ‖ ^ 2 = R ^ 2 := by
    rw [plane_sq_norm, circPt_apply_zero, circPt_apply_one]
    have := Real.cos_sq_add_sin_sq φ
    nlinarith
  nlinarith [norm_nonneg (circPt R φ), sq_nonneg (‖circPt R φ‖ - R)]

private lemma exists_circPt_of_mem_sphere {R : ℝ} (hR : 0 < R) {y : Plane}
    (hy : y ∈ Metric.sphere (0 : Plane) R) : ∃ φ ∈ Set.Ioc 0 (2 * Real.pi), circPt R φ = y := by
  have hyn : ‖y‖ = R := by simpa [Metric.mem_sphere] using hy
  let w : ℂ := ⟨y 0 / R, y 1 / R⟩
  have hw : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp only [w]
      have := plane_sq_norm y
      rw [hyn] at this
      field_simp
      linarith
    nlinarith [norm_nonneg w, sq_nonneg (‖w‖ - 1)]
  let θ0 := Complex.arg w
  have hcos : Real.cos θ0 = y 0 / R := by
    have := Complex.cos_arg (show w ≠ 0 by intro h; simp [h] at hw)
    simpa [θ0, hw, w] using this
  have hsin : Real.sin θ0 = y 1 / R := by
    have := Complex.sin_arg w
    simpa [θ0, hw, w] using this
  let φ := if 0 < θ0 then θ0 else θ0 + 2 * Real.pi
  have hθ_lo : -Real.pi < θ0 := Complex.neg_pi_lt_arg w
  have hθ_hi : θ0 ≤ Real.pi := Complex.arg_le_pi w
  refine ⟨φ, ?_, ?_⟩
  · dsimp only [φ]; split_ifs with h
    · exact ⟨h, by linarith [Real.pi_pos]⟩
    · push Not at h; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · ext i; fin_cases i
    · change circPt R φ 0 = y 0; rw [circPt_apply_zero]
      have hc : Real.cos φ = y 0 / R := by
        dsimp only [φ]; split_ifs
        · exact hcos
        · rw [Real.cos_add_two_pi]; exact hcos
      rw [hc]; field_simp
    · change circPt R φ 1 = y 1; rw [circPt_apply_one]
      have hs : Real.sin φ = y 1 / R := by
        dsimp only [φ]; split_ifs
        · exact hsin
        · rw [Real.sin_add_two_pi]; exact hsin
      rw [hs]; field_simp

private lemma toC_circPt (R φ : ℝ) : toC (circPt R φ) = (R : ℂ) * Complex.exp (φ * Complex.I) :=
  Complex.ext
    (by simp [toC, circPt_apply_zero, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin])
    (by simp [toC, circPt_apply_one, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin])

private lemma harmRe_circPt (R φ : ℝ) (n : ℕ) :
    harmRe n (circPt R φ) = R ^ n * Real.cos (n * φ) := by
  unfold harmRe
  rw [toC_circPt, mul_pow, ← Complex.exp_nat_mul]
  have : ((n : ℂ) * (φ * Complex.I)) = ((n * φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_mul_I]
  have hpow : (R : ℂ) ^ n = ((R ^ n : ℝ) : ℂ) := by norm_cast
  have hc : Complex.cos ((n * φ : ℝ) : ℂ) = ((Real.cos (n * φ) : ℝ) : ℂ) :=
    (Complex.ofReal_cos _).symm
  have hs : Complex.sin ((n * φ : ℝ) : ℂ) = ((Real.sin (n * φ) : ℝ) : ℂ) :=
    (Complex.ofReal_sin _).symm
  rw [hpow, hc, hs]
  simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma harmIm_circPt (R φ : ℝ) (n : ℕ) :
    harmIm n (circPt R φ) = R ^ n * Real.sin (n * φ) := by
  unfold harmIm
  rw [toC_circPt, mul_pow, ← Complex.exp_nat_mul]
  have : ((n : ℂ) * (φ * Complex.I)) = ((n * φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_mul_I]
  have hpow : (R : ℂ) ^ n = ((R ^ n : ℝ) : ℂ) := by norm_cast
  have hc : Complex.cos ((n * φ : ℝ) : ℂ) = ((Real.cos (n * φ) : ℝ) : ℂ) :=
    (Complex.ofReal_cos _).symm
  have hs : Complex.sin ((n * φ : ℝ) : ℂ) = ((Real.sin (n * φ) : ℝ) : ℂ) :=
    (Complex.ofReal_sin _).symm
  rw [hpow, hc, hs]
  simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma uRe_circPt {R : ℝ} (hR : 0 < R) (φ : ℝ) (n : ℕ) :
    uRe R n (circPt R φ) = Real.cos (n * φ) := by
  have hnorm : ‖circPt R φ‖ = R := by
    simpa [Metric.mem_sphere] using circPt_mem_sphere hR.le φ
  unfold uRe radFn
  rw [hnorm, harmRe_circPt]
  have h1 : R ^ n ≠ 0 := (pow_pos hR n).ne'
  have h2 : besselTilde n (R ^ 2) ≠ 0 := (besselTilde_pos n (sq_nonneg R)).ne'
  field_simp

private lemma uIm_circPt {R : ℝ} (hR : 0 < R) (φ : ℝ) (n : ℕ) :
    uIm R n (circPt R φ) = Real.sin (n * φ) := by
  have hnorm : ‖circPt R φ‖ = R := by
    simpa [Metric.mem_sphere] using circPt_mem_sphere hR.le φ
  unfold uIm radFn
  rw [hnorm, harmIm_circPt]
  have h1 : R ^ n ≠ 0 := (pow_pos hR n).ne'
  have h2 : besselTilde n (R ^ 2) ≠ 0 := (besselTilde_pos n (sq_nonneg R)).ne'
  field_simp

/-! ### Orthogonality of `cos(n φ)` and `sin(n φ)` on `[0, 2π]` -/

private lemma integral_cos_nat_mul (k : ℕ) (hk : k ≠ 0) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (k * φ) = 0 := by
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t => Real.sin (k * t) / k) (Real.cos (k * φ)) φ := fun φ _ => by
    have h1 : HasDerivAt (fun t => (k : ℝ) * t) (k : ℝ) φ := by
      simpa using (hasDerivAt_id φ).const_mul (k : ℝ)
    have h2 := (Real.hasDerivAt_sin ((k : ℝ) * φ)).comp φ h1
    simpa [mul_div_cancel_right₀ _ hkr] using h2.div_const (k : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hs : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * k)
  simp [hs]

private lemma integral_sin_nat_mul (k : ℕ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin (k * φ) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t => -Real.cos (k * t) / k) (Real.sin (k * φ)) φ := fun φ _ => by
    have h1 : HasDerivAt (fun t => (k : ℝ) * t) (k : ℝ) φ := by
      simpa using (hasDerivAt_id φ).const_mul (k : ℝ)
    have h2 : HasDerivAt (fun t => -Real.cos ((k : ℝ) * t))
        (-(-Real.sin ((k : ℝ) * φ) * (k : ℝ))) φ :=
      ((Real.hasDerivAt_cos ((k : ℝ) * φ)).comp φ h1).fun_neg
    have h3 : HasDerivAt (fun t => -Real.cos ((k : ℝ) * t) / (k : ℝ))
        (-(-Real.sin ((k : ℝ) * φ) * (k : ℝ)) / (k : ℝ)) φ := h2.div_const (k : ℝ)
    have hval : -(-Real.sin ((k : ℝ) * φ) * (k : ℝ)) / (k : ℝ) = Real.sin ((k : ℝ) * φ) := by
      field_simp
    rwa [hval] at h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hc : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
    rw [show (k : ℝ) * (2 * Real.pi) = ((k : ℤ) : ℝ) * (2 * Real.pi) by norm_cast]
    simp
  simp [hc]

private lemma integral_cos_int_mul (k : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (k * φ) = if k = 0 then 2 * Real.pi else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hnat : ∃ m : ℕ, m ≠ 0 ∧ ∀ φ : ℝ, Real.cos ((k : ℝ) * φ) = Real.cos ((m : ℝ) * φ) := by
      refine ⟨k.natAbs, Int.natAbs_ne_zero.mpr hk, fun φ => ?_⟩
      cases Int.natAbs_eq k with
      | inl h =>
        have hk' : (k : ℝ) = (k.natAbs : ℝ) := by
          have := congrArg (Int.cast (R := ℝ)) h
          simpa only [Int.cast_natCast] using this
        rw [hk']
      | inr h =>
        have hk' : (k : ℝ) = -(k.natAbs : ℝ) := by
          have := congrArg (Int.cast (R := ℝ)) h
          simpa only [Int.cast_neg, Int.cast_natCast] using this
        rw [hk', neg_mul, Real.cos_neg]
    rcases hnat with ⟨m, hm, heq⟩
    simp_rw [heq]; exact integral_cos_nat_mul m hm

private lemma integral_sin_int_mul (k : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin (k * φ) = 0 := by
  cases Int.natAbs_eq k with
  | inl h =>
    have heq : ∀ φ : ℝ, Real.sin ((k : ℝ) * φ) = Real.sin ((k.natAbs : ℝ) * φ) := fun φ => by
      have hk' : (k : ℝ) = (k.natAbs : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) h
        simpa only [Int.cast_natCast] using this
      rw [hk']
    simp_rw [heq]; exact integral_sin_nat_mul k.natAbs
  | inr h =>
    have heq : ∀ φ : ℝ, Real.sin ((k : ℝ) * φ) = -Real.sin ((k.natAbs : ℝ) * φ) := fun φ => by
      have hk' : (k : ℝ) = -(k.natAbs : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) h
        simpa only [Int.cast_neg, Int.cast_natCast] using this
      rw [hk', neg_mul, Real.sin_neg]
    simp_rw [heq, intervalIntegral.integral_neg, integral_sin_nat_mul, neg_zero]

private noncomputable def fWt (n : ℕ) : ℝ :=
  if n = 0 then (2 * Real.pi)⁻¹ else Real.pi⁻¹

private lemma fWt_pos (n : ℕ) : 0 < fWt n := by
  unfold fWt; split_ifs <;> positivity [Real.pi_pos]

private lemma fWt_le (n : ℕ) : fWt n ≤ Real.pi⁻¹ := by
  unfold fWt; split_ifs
  · exact inv_anti₀ Real.pi_pos (by linarith [Real.pi_pos])
  · exact le_rfl

private lemma ortho_cos_cos (m n : ℕ) :
    fWt n * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (m * φ) * Real.cos (n * φ) =
      if m = n then 1 else 0 := by
  have heq : ∀ φ : ℝ, Real.cos (m * φ) * Real.cos (n * φ) =
      (2 : ℝ)⁻¹ * (Real.cos (((m + n : ℤ) : ℝ) * φ) + Real.cos (((m - n : ℤ) : ℝ) * φ)) := by
    intro φ
    have h1 := Real.cos_add ((m : ℝ) * φ) ((n : ℝ) * φ)
    have h2 := Real.cos_sub ((m : ℝ) * φ) ((n : ℝ) * φ)
    push_cast; rw [add_mul, sub_mul]; linarith
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_int_mul, integral_cos_int_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  by_cases hmn : m = n
  · subst hmn
    by_cases hm : m = 0
    · subst hm; simp only [ite_true, Nat.cast_zero, add_zero, sub_self, fWt]; field_simp; ring
    · simp only [ite_true, show ((m : ℤ) + (m : ℤ)) ≠ 0 by omega, sub_self, ite_false,
        zero_add, fWt, hm]
      field_simp
  · simp only [hmn, ite_false, show ((m : ℤ) + (n : ℤ)) ≠ 0 by omega,
      show ((m : ℤ) - (n : ℤ)) ≠ 0 by omega, add_zero, mul_zero]

private lemma ortho_sin_sin (m n : ℕ) :
    fWt n * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin (m * φ) * Real.sin (n * φ) =
      if m = n ∧ n ≠ 0 then 1 else 0 := by
  have heq : ∀ φ : ℝ, Real.sin (m * φ) * Real.sin (n * φ) =
      (2 : ℝ)⁻¹ * (Real.cos (((m - n : ℤ) : ℝ) * φ) - Real.cos (((m + n : ℤ) : ℝ) * φ)) := by
    intro φ
    have h1 := Real.cos_add ((m : ℝ) * φ) ((n : ℝ) * φ)
    have h2 := Real.cos_sub ((m : ℝ) * φ) ((n : ℝ) * φ)
    push_cast; rw [add_mul, sub_mul]; linarith
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_int_mul, integral_cos_int_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  by_cases hmn : m = n
  · subst hmn
    by_cases hm : m = 0
    · subst hm; simp
    · have hne : ((m : ℤ) + (m : ℤ)) ≠ 0 := by omega
      simp [hm, hne, fWt]
  · simp only [hmn, false_and, ite_false, show ((m : ℤ) + (n : ℤ)) ≠ 0 by omega,
      show ((m : ℤ) - (n : ℤ)) ≠ 0 by omega, sub_self, mul_zero]

private lemma ortho_sin_cos (m n : ℕ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin (m * φ) * Real.cos (n * φ) = 0 := by
  have heq : ∀ φ : ℝ, Real.sin (m * φ) * Real.cos (n * φ) =
      (2 : ℝ)⁻¹ * (Real.sin (((m + n : ℤ) : ℝ) * φ) + Real.sin (((m - n : ℤ) : ℝ) * φ)) := by
    intro φ
    have h1 := Real.sin_add ((m : ℝ) * φ) ((n : ℝ) * φ)
    have h2 := Real.sin_sub ((m : ℝ) * φ) ((n : ℝ) * φ)
    push_cast; rw [add_mul, sub_mul]; linarith
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_sin_int_mul, integral_sin_int_mul]
  simp

/-! ### Helmholtz Poisson kernel `helmKernel` and extension `helmExt` -/

private noncomputable def helmTerm (R : ℝ) (n : ℕ) (x : Plane) (φ : ℝ) : ℝ :=
  fWt n * (Real.cos (n * φ) * uRe R n x + Real.sin (n * φ) * uIm R n x)

private noncomputable def helmKernel (R : ℝ) (x : Plane) (φ : ℝ) : ℝ :=
  ∑' n : ℕ, helmTerm R n x φ

private lemma abs_helmTerm_le {R r₀ : ℝ} (hR : 0 < R) (hr₀ : 0 ≤ r₀) (hrR : r₀ ≤ R)
    (n : ℕ) {x : Plane} (hx : x ∈ Metric.closedBall 0 r₀) (φ : ℝ) :
    |helmTerm R n x φ| ≤ (2 * Real.pi⁻¹) * (r₀ / R) ^ n := by
  unfold helmTerm
  rw [abs_mul, abs_of_pos (fWt_pos n)]
  have h1 : |Real.cos (n * φ) * uRe R n x + Real.sin (n * φ) * uIm R n x| ≤
      2 * (r₀ / R) ^ n := by
    calc _ ≤ |Real.cos (n * φ)| * |uRe R n x| + |Real.sin (n * φ)| * |uIm R n x| :=
            abs_add_mul_le _ _ _ _
      _ ≤ 1 * (r₀ / R) ^ n + 1 * (r₀ / R) ^ n := by
            exact add_le_add
              (mul_le_mul (Real.abs_cos_le_one ((n : ℝ) * φ))
                (abs_uRe_le hR hr₀ hrR n hx) (abs_nonneg _) zero_le_one)
              (mul_le_mul (Real.abs_sin_le_one ((n : ℝ) * φ))
                (abs_uIm_le hR hr₀ hrR n hx) (abs_nonneg _) zero_le_one)
      _ = 2 * (r₀ / R) ^ n := by ring
  calc fWt n * |Real.cos (n * φ) * uRe R n x + Real.sin (n * φ) * uIm R n x|
      ≤ Real.pi⁻¹ * (2 * (r₀ / R) ^ n) :=
        mul_le_mul (fWt_le n) h1 (abs_nonneg _) (by positivity [Real.pi_pos])
    _ = 2 * Real.pi⁻¹ * (r₀ / R) ^ n := by ring

private lemma summable_helmTerm {R : ℝ} (hR : 0 < R) {x : Plane}
    (hx : x ∈ Metric.ball 0 R) (φ : ℝ) :
    Summable fun n : ℕ => helmTerm R n x φ := by
  have hxn : ‖x‖ < R := by simpa [Metric.mem_ball] using hx
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg x) hR.le)
      ((div_lt_one hR).mpr hxn)).mul_left (2 * Real.pi⁻¹)) fun n => ?_
  simpa [Real.norm_eq_abs] using abs_helmTerm_le hR (norm_nonneg x) hxn.le n
    (by simp [Metric.mem_closedBall]) φ

private lemma continuous_helmKernel_phi {R : ℝ} (hR : 0 < R) {x : Plane}
    (hx : x ∈ Metric.ball 0 R) : Continuous (helmKernel R x) := by
  have hxn : ‖x‖ < R := by simpa [Metric.mem_ball] using hx
  have hxc : x ∈ Metric.closedBall 0 ‖x‖ := by simp [Metric.mem_closedBall]
  refine continuous_tsum (fun n => by
    unfold helmTerm
    exact continuous_const.mul
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul continuous_const).add
       ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul continuous_const)))
    ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg x) hR.le)
      ((div_lt_one hR).mpr hxn)).mul_left (2 * Real.pi⁻¹))
    (fun n φ => by
      simpa [Real.norm_eq_abs] using abs_helmTerm_le hR (norm_nonneg x) hxn.le n hxc φ)

private lemma intervalIntegral_tsum_of_bound {f : ℕ → ℝ → ℝ} {M : ℕ → ℝ}
    (hM_sum : Summable M)
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hf_bd : ∀ n, ∀ φ ∈ Set.Ioc 0 (2 * Real.pi), |f n φ| ≤ M n) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), (∑' n, f n φ) =
      ∑' n, ∫ φ in (0 : ℝ)..(2 * Real.pi), f n φ := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity [Real.pi_pos]
  simp_rw [intervalIntegral.integral_of_le h2pi]
  let μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have hvol_fin : μ Set.univ < ⊤ := by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure μ := ⟨hvol_fin⟩
  have hM_nn : ∀ n, 0 ≤ M n := fun n =>
    le_trans (abs_nonneg _) (hf_bd n Real.pi ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩)
  let S : ℕ → ℝ → ℝ := fun N φ => ∑ n ∈ Finset.range N, f n φ
  have hS_meas : ∀ N, AEStronglyMeasurable (S N) μ := fun N =>
    Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun n _ => hf_meas n
  have hS_lim : ∀ᵐ φ ∂μ, Filter.Tendsto (fun N => S N φ) Filter.atTop (nhds (∑' n, f n φ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
    have hsum : Summable fun n => f n φ :=
      Summable.of_norm_bounded hM_sum fun n => by simpa [Real.norm_eq_abs] using hf_bd n φ hφ
    exact hsum.hasSum.tendsto_sum_nat
  have hS_bd : ∀ N, ∀ᵐ φ ∂μ, ‖S N φ‖ ≤ ∑' n, M n := fun N => by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
    calc ‖∑ n ∈ Finset.range N, f n φ‖
        ≤ ∑ n ∈ Finset.range N, ‖f n φ‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, M n :=
          Finset.sum_le_sum fun n _ => by simpa [Real.norm_eq_abs] using hf_bd n φ hφ
      _ ≤ ∑' n, M n := hM_sum.sum_le_tsum _ fun n _ => hM_nn n
  have hten := tendsto_integral_of_dominated_convergence (fun _ => ∑' n, M n)
    hS_meas (integrable_const _) hS_bd hS_lim
  have hterm : ∀ N, ∫ φ, S N φ ∂μ = ∑ n ∈ Finset.range N, ∫ φ, f n φ ∂μ := fun N =>
    integral_finsetSum _ fun n _ =>
      (integrable_const (M n)).mono' (hf_meas n)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
            simpa [Real.norm_eq_abs] using hf_bd n φ hφ)
  simp_rw [hterm] at hten
  have hsum_int : Summable fun n => ∫ φ, f n φ ∂μ := by
    refine Summable.of_norm_bounded (hM_sum.mul_left (2 * Real.pi)) fun n => ?_
    calc ‖∫ φ, f n φ ∂μ‖
        ≤ ∫ φ, ‖f n φ‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _, M n ∂μ := integral_mono_ae
          ((integrable_const (M n)).mono' (hf_meas n).norm
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
                simpa [Real.norm_eq_abs] using hf_bd n φ hφ))
          (integrable_const _)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
              simpa [Real.norm_eq_abs] using hf_bd n φ hφ)
      _ = 2 * Real.pi * M n := by
          simp [μ, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal Real.pi_pos.le]
  exact tendsto_nhds_unique hten hsum_int.hasSum.tendsto_sum_nat

private noncomputable def helmExt (R : ℝ) (h : ℝ → ℝ) (x : Plane) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi), h φ * helmKernel R x φ

private lemma helmExt_eq_series {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B) {h : ℝ → ℝ}
    (hm : AEStronglyMeasurable h (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hbd : ∀ φ ∈ Set.Ioc 0 (2 * Real.pi), |h φ| ≤ B)
    {x : Plane} (hx : x ∈ Metric.ball 0 R) :
    helmExt R h x =
      ∑' n : ℕ, ((fWt n * ∫ φ in (0 : ℝ)..(2 * Real.pi), h φ * Real.cos (n * φ)) * uRe R n x +
        (fWt n * ∫ φ in (0 : ℝ)..(2 * Real.pi), h φ * Real.sin (n * φ)) * uIm R n x) := by
  have hxn : ‖x‖ < R := by simpa [Metric.mem_ball] using hx
  have hxc : x ∈ Metric.closedBall 0 ‖x‖ := by simp [Metric.mem_closedBall]
  have hsum_bd : Summable fun n : ℕ => B * (2 * Real.pi⁻¹) * (‖x‖ / R) ^ n := by
    simpa [mul_assoc] using (summable_geometric_of_lt_one (div_nonneg (norm_nonneg x) hR.le)
      ((div_lt_one hR).mpr hxn)).mul_left (B * (2 * Real.pi⁻¹))
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity [Real.pi_pos]
  unfold helmExt helmKernel
  have hm_term : ∀ n, AEStronglyMeasurable (fun φ => h φ * helmTerm R n x φ)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun n =>
    hm.mul (by
      unfold helmTerm
      exact (continuous_const.mul
        (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul continuous_const).add
         ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
           continuous_const))).aestronglyMeasurable)
  simp_rw [← tsum_mul_left]
  rw [intervalIntegral_tsum_of_bound hsum_bd hm_term (fun n φ hφ => by
    rw [abs_mul]
    exact (mul_le_mul (hbd φ hφ)
      (abs_helmTerm_le hR (norm_nonneg x) hxn.le n hxc φ) (abs_nonneg _) hB).trans_eq
      (by ring))]
  congr 1; ext n
  have hint_c : IntervalIntegrable (fun φ => h φ * Real.cos (n * φ)) volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi]
    exact (integrable_const B).mono'
      (hm.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
          rw [Real.norm_eq_abs, abs_mul]
          simpa using mul_le_mul (hbd φ hφ) (Real.abs_cos_le_one _) (abs_nonneg _) hB)
  have hint_s : IntervalIntegrable (fun φ => h φ * Real.sin (n * φ)) volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi]
    exact (integrable_const B).mono'
      (hm.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
          rw [Real.norm_eq_abs, abs_mul]
          simpa using mul_le_mul (hbd φ hφ) (Real.abs_sin_le_one _) (abs_nonneg _) hB)
  have heq : (fun φ => h φ * helmTerm R n x φ) = fun φ =>
      (fWt n * uRe R n x) * (h φ * Real.cos (n * φ)) +
      (fWt n * uIm R n x) * (h φ * Real.sin (n * φ)) := by
    ext φ; unfold helmTerm; ring
  rw [heq, intervalIntegral.integral_add (hint_c.const_mul _) (hint_s.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private lemma helmExt_c2_and_pde {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B) {h : ℝ → ℝ}
    (hm : AEStronglyMeasurable h (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hbd : ∀ φ ∈ Set.Ioc 0 (2 * Real.pi), |h φ| ≤ B) :
    ContDiffOn ℝ 2 (helmExt R h) (Metric.ball 0 R) ∧
    ∀ x ∈ Metric.ball 0 R, laplacian (helmExt R h) x = helmExt R h x := by
  let a : ℕ → ℝ := fun n => fWt n * ∫ φ in (0 : ℝ)..(2 * Real.pi), h φ * Real.cos (n * φ)
  let b : ℕ → ℝ := fun n => fWt n * ∫ φ in (0 : ℝ)..(2 * Real.pi), h φ * Real.sin (n * φ)
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity [Real.pi_pos]
  have hab : ∀ n, |a n| ≤ 2 * B ∧ |b n| ≤ 2 * B := fun n => by
    have haux : ∀ (trig : ℝ → ℝ), Continuous trig → (∀ t, |trig t| ≤ 1) →
        |fWt n * ∫ φ in (0 : ℝ)..(2 * Real.pi), h φ * trig (n * φ)| ≤ 2 * B := by
      intro trig htc ht1
      rw [abs_mul, abs_of_pos (fWt_pos n), intervalIntegral.integral_of_le h2pi]
      have hle : |∫ φ in Set.Ioc 0 (2 * Real.pi), h φ * trig (n * φ)| ≤ 2 * Real.pi * B := by
        have hIoc_fin : volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) ≠ ⊤ := by
          rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_ne_top
        have htm : AEStronglyMeasurable (fun φ => h φ * trig (n * φ))
            (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
          hm.mul (htc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        calc |∫ φ in Set.Ioc 0 (2 * Real.pi), h φ * trig (n * φ)|
            ≤ ∫ φ in Set.Ioc 0 (2 * Real.pi), ‖h φ * trig (n * φ)‖ := by
              have := norm_integral_le_integral_norm
                (f := fun φ => h φ * trig (n * φ)) (μ := volume.restrict (Set.Ioc 0 (2 * Real.pi)))
              rwa [Real.norm_eq_abs] at this
          _ ≤ ∫ _ in Set.Ioc 0 (2 * Real.pi), B :=
              integral_mono_ae
                ((integrableOn_const (C := B) (hs := hIoc_fin)).mono' htm.norm
                  (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
                      simp only [Real.norm_eq_abs, abs_abs, abs_mul]
                      simpa using mul_le_mul (hbd φ hφ) (ht1 ((n : ℝ) * φ)) (abs_nonneg _) hB))
                (integrableOn_const (hs := hIoc_fin))
                (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
                    rw [Real.norm_eq_abs, abs_mul]
                    simpa using mul_le_mul (hbd φ hφ) (ht1 ((n : ℝ) * φ)) (abs_nonneg _) hB)
          _ = 2 * Real.pi * B := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
                ENNReal.toReal_ofReal h2pi]
      calc fWt n * |∫ φ in Set.Ioc 0 (2 * Real.pi), h φ * trig (n * φ)|
          ≤ Real.pi⁻¹ * (2 * Real.pi * B) :=
            mul_le_mul (fWt_le n) hle (abs_nonneg _) (by positivity [Real.pi_pos])
        _ = 2 * B := by field_simp [Real.pi_pos.ne']
    exact ⟨haux Real.cos Real.continuous_cos Real.abs_cos_le_one,
           haux Real.sin Real.continuous_sin Real.abs_sin_le_one⟩
  have hs := helmholtz_series_c2_and_pde hR (mul_nonneg zero_le_two hB)
    (fun n => (hab n).1) (fun n => (hab n).2)
  have heq : Set.EqOn (helmExt R h)
      (fun x => ∑' n, (a n * uRe R n x + b n * uIm R n x)) (Metric.ball 0 R) :=
    fun x hx => helmExt_eq_series hR hB hm hbd hx
  refine ⟨hs.1.congr heq, fun x hx => ?_⟩
  have hev : helmExt R h =ᶠ[nhds x] fun y => ∑' n, (a n * uRe R n y + b n * uIm R n y) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 R, Metric.isOpen_ball.mem_nhds hx, heq⟩
  rw [laplacian_congr hev, heq hx]
  exact hs.2 x hx

private lemma helmExt_cos {R : ℝ} (hR : 0 < R) (m : ℕ) {x : Plane} (hx : x ∈ Metric.ball 0 R) :
    helmExt R (fun φ => Real.cos (m * φ)) x = uRe R m x := by
  have hcm : AEStronglyMeasurable (fun φ : ℝ => Real.cos (m * φ))
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by fun_prop
  rw [helmExt_eq_series hR zero_le_one hcm (fun φ _ => Real.abs_cos_le_one _) hx]
  have hterm : ∀ n : ℕ,
      (fWt n * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (m * φ) * Real.cos (n * φ)) * uRe R n x +
      (fWt n * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (m * φ) * Real.sin (n * φ)) * uIm R n x =
      if n = m then uRe R m x else 0 := by
    intro n
    have hsc : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (m * φ) * Real.sin (n * φ) = 0 := by
      simpa [mul_comm] using ortho_sin_cos n m
    rw [ortho_cos_cos, hsc]
    by_cases h : n = m
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm, tsum_ite_eq]

private lemma helmExt_sin {R : ℝ} (hR : 0 < R) (m : ℕ) {x : Plane} (hx : x ∈ Metric.ball 0 R) :
    helmExt R (fun φ => Real.sin (m * φ)) x = uIm R m x := by
  have hsm : AEStronglyMeasurable (fun φ : ℝ => Real.sin (m * φ))
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by fun_prop
  rw [helmExt_eq_series hR zero_le_one hsm (fun φ _ => Real.abs_sin_le_one _) hx]
  have hterm : ∀ n : ℕ,
      (fWt n * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin (m * φ) * Real.cos (n * φ)) * uRe R n x +
      (fWt n * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin (m * φ) * Real.sin (n * φ)) * uIm R n x =
      if n = m then uIm R m x else 0 := by
    intro n
    rw [ortho_sin_cos, ortho_sin_sin]
    by_cases h : n = m
    · subst h
      by_cases hm : n = 0
      · subst hm; simp [uIm, harmIm_zero]
      · simp [hm]
    · simp [h, Ne.symm h]
  simp_rw [hterm, tsum_ite_eq]

/-! ### Trigonometric polynomial approximation via Stone-Weierstrass on `sphere 0 R` -/

private lemma exists_trig_approx {R : ℝ} (hR : 0 < R)
    (g : C(Metric.sphere (0 : Plane) R, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (a b : ℕ → ℝ),
      ∀ y : Metric.sphere (0 : Plane) R,
        |g y - ∑ n ∈ Finset.range N, (a n * uRe R n y + b n * uIm R n y)| < ε := by
  let p0 : C(Metric.sphere (0 : Plane) R, ℝ) :=
    ⟨fun y => (y : Plane) 0, (contDiff_coord 0).continuous.comp continuous_subtype_val⟩
  let p1 : C(Metric.sphere (0 : Plane) R, ℝ) :=
    ⟨fun y => (y : Plane) 1, (contDiff_coord 1).continuous.comp continuous_subtype_val⟩
  let A : Subalgebra ℝ C(Metric.sphere (0 : Plane) R, ℝ) := Algebra.adjoin ℝ {p0, p1}
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    by_cases h0 : (x : Plane) 0 = (y : Plane) 0
    · refine ⟨p1, ⟨p1, Algebra.subset_adjoin (by simp), rfl⟩, fun h1 => hxy ?_⟩
      ext1; ext i; fin_cases i
      · exact h0
      · exact h1
    · exact ⟨p0, ⟨p0, Algebra.subset_adjoin (by simp), rfl⟩, h0⟩
  have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hg_mem : g ∈ A.topologicalClosure := by rw [hdense]; trivial
  change g ∈ closure (A : Set C(Metric.sphere (0 : Plane) R, ℝ)) at hg_mem
  obtain ⟨q, hqA, hqdist⟩ := Metric.mem_closure_iff.mp hg_mem ε hε
  -- Show every element of A is a finite linear combination of uRe R n and uIm R n
  let IsTrig : C(Metric.sphere (0 : Plane) R, ℝ) → Prop := fun q =>
    ∃ (N : ℕ) (a b : ℕ → ℝ),
      ∀ y : Metric.sphere (0 : Plane) R,
        q y = ∑ n ∈ Finset.range N, (a n * uRe R n y + b n * uIm R n y)
  have hconst : ∀ c : ℝ, IsTrig (algebraMap ℝ _ c) := fun c => by
    refine ⟨1, fun _ => c, fun _ => 0, fun y => ?_⟩
    obtain ⟨φ, _, hφ⟩ := exists_circPt_of_mem_sphere hR y.2
    rw [← hφ]
    simp [uRe_circPt hR, uIm_circPt hR]
  have hadd : ∀ f₁ f₂, IsTrig f₁ → IsTrig f₂ → IsTrig (f₁ + f₂) := by
    rintro f₁ f₂ ⟨N₁, a₁, b₁, h₁⟩ ⟨N₂, a₂, b₂, h₂⟩
    refine ⟨max N₁ N₂,
      fun n => (if n < N₁ then a₁ n else 0) + (if n < N₂ then a₂ n else 0),
      fun n => (if n < N₁ then b₁ n else 0) + (if n < N₂ then b₂ n else 0),
      fun y => ?_⟩
    have e1 : ∑ n ∈ Finset.range N₁, (a₁ n * uRe R n y + b₁ n * uIm R n y) =
        ∑ n ∈ Finset.range (max N₁ N₂),
          ((if n < N₁ then a₁ n else 0) * uRe R n y +
           (if n < N₁ then b₁ n else 0) * uIm R n y) := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_left N₁ N₂))]
      · refine Finset.sum_congr rfl fun n hn => by
          rw [Finset.mem_range] at hn; simp [hn]
      · intro n _ hn; rw [Finset.mem_range] at hn; simp [hn]
    have e2 : ∑ n ∈ Finset.range N₂, (a₂ n * uRe R n y + b₂ n * uIm R n y) =
        ∑ n ∈ Finset.range (max N₁ N₂),
          ((if n < N₂ then a₂ n else 0) * uRe R n y +
           (if n < N₂ then b₂ n else 0) * uIm R n y) := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_right N₁ N₂))]
      · refine Finset.sum_congr rfl fun n hn => by
          rw [Finset.mem_range] at hn; simp [hn]
      · intro n _ hn; rw [Finset.mem_range] at hn; simp [hn]
    simp only [ContinuousMap.add_apply, h₁ y, h₂ y, e1, e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hsingle_re : ∀ n : ℕ, ∀ c : ℝ,
      IsTrig ⟨fun y => c * uRe R n y,
        continuous_const.mul ((contDiff_uRe n).continuous.comp continuous_subtype_val)⟩ :=
    fun n c => ⟨n + 1, fun k => if k = n then c else 0, fun _ => 0, fun y => by
      simp [Finset.mem_range]⟩
  have hsingle_im : ∀ n : ℕ, ∀ c : ℝ,
      IsTrig ⟨fun y => c * uIm R n y,
        continuous_const.mul ((contDiff_uIm n).continuous.comp continuous_subtype_val)⟩ :=
    fun n c => ⟨n + 1, fun _ => 0, fun k => if k = n then c else 0, fun y => by
      simp [Finset.mem_range]⟩
  have hsmul : ∀ (c : ℝ) f, IsTrig f → IsTrig (c • f) := by
    rintro c f ⟨N, a, b, hf⟩
    refine ⟨N, fun n => c * a n, fun n => c * b n, fun y => ?_⟩
    simp only [ContinuousMap.smul_apply, smul_eq_mul, hf y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hmul : ∀ f₁ f₂, IsTrig f₁ → IsTrig f₂ → IsTrig (f₁ * f₂) := by
    have hcc : ∀ m n : ℕ, IsTrig ⟨fun y => uRe R m y * uRe R n y,
        ((contDiff_uRe m).continuous.comp continuous_subtype_val).mul
          ((contDiff_uRe n).continuous.comp continuous_subtype_val)⟩ := fun m n => by
      wlog hle : n ≤ m generalizing m n
      · convert this n m (by omega) using 1; ext y; simp [mul_comm]
      have h := hadd _ _ (hsingle_re (m + n) (2 : ℝ)⁻¹) (hsingle_re (m - n) (2 : ℝ)⁻¹)
      convert h using 1; ext y
      obtain ⟨φ, _, hφ⟩ := exists_circPt_of_mem_sphere hR y.2
      simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, ← hφ, uRe_circPt hR]
      have h1 := Real.cos_add ((m : ℝ) * φ) ((n : ℝ) * φ)
      have h2 := Real.cos_sub ((m : ℝ) * φ) ((n : ℝ) * φ)
      rw [Nat.cast_add, Nat.cast_sub hle, add_mul, sub_mul]; linarith
    have hss : ∀ m n : ℕ, IsTrig ⟨fun y => uIm R m y * uIm R n y,
        ((contDiff_uIm m).continuous.comp continuous_subtype_val).mul
          ((contDiff_uIm n).continuous.comp continuous_subtype_val)⟩ := fun m n => by
      wlog hle : n ≤ m generalizing m n
      · convert this n m (by omega) using 1; ext y; simp [mul_comm]
      have h := hadd _ _ (hsingle_re (m - n) (2 : ℝ)⁻¹) (hsingle_re (m + n) (-(2 : ℝ)⁻¹))
      convert h using 1; ext y
      obtain ⟨φ, _, hφ⟩ := exists_circPt_of_mem_sphere hR y.2
      simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, ← hφ, uRe_circPt hR, uIm_circPt hR]
      have h1 := Real.cos_add ((m : ℝ) * φ) ((n : ℝ) * φ)
      have h2 := Real.cos_sub ((m : ℝ) * φ) ((n : ℝ) * φ)
      rw [Nat.cast_add, Nat.cast_sub hle, add_mul, sub_mul]; linarith
    have hsc : ∀ m n : ℕ, IsTrig ⟨fun y => uIm R m y * uRe R n y,
        ((contDiff_uIm m).continuous.comp continuous_subtype_val).mul
          ((contDiff_uRe n).continuous.comp continuous_subtype_val)⟩ := fun m n => by
      by_cases hle : n ≤ m
      · have h := hadd _ _ (hsingle_im (m + n) (2 : ℝ)⁻¹) (hsingle_im (m - n) (2 : ℝ)⁻¹)
        convert h using 1; ext y
        obtain ⟨φ, _, hφ⟩ := exists_circPt_of_mem_sphere hR y.2
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, ← hφ,
          uRe_circPt hR, uIm_circPt hR]
        have h1 := Real.sin_add ((m : ℝ) * φ) ((n : ℝ) * φ)
        have h2 := Real.sin_sub ((m : ℝ) * φ) ((n : ℝ) * φ)
        rw [Nat.cast_add, Nat.cast_sub hle, add_mul, sub_mul]; linarith
      · have hlt : m ≤ n := by omega
        have h := hadd _ _ (hsingle_im (n + m) (2 : ℝ)⁻¹) (hsingle_im (n - m) (-(2 : ℝ)⁻¹))
        convert h using 1; ext y
        obtain ⟨φ, _, hφ⟩ := exists_circPt_of_mem_sphere hR y.2
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, ← hφ,
          uRe_circPt hR, uIm_circPt hR]
        have h1 := Real.sin_add ((n : ℝ) * φ) ((m : ℝ) * φ)
        have h2 := Real.sin_sub ((n : ℝ) * φ) ((m : ℝ) * φ)
        rw [Nat.cast_add, Nat.cast_sub hlt, add_mul, sub_mul]; linarith
    have hfin : ∀ (s : Finset ℕ) (F : ℕ → C(Metric.sphere (0 : Plane) R, ℝ)),
        (∀ k ∈ s, IsTrig (F k)) → IsTrig (∑ k ∈ s, F k) := by
      intro s F hF
      classical
      induction s using Finset.induction_on with
      | empty => simpa using hconst 0
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact hadd _ _ (hF a (Finset.mem_insert_self a s))
          (ih fun k hk => hF k (Finset.mem_insert_of_mem hk))
    rintro f₁ f₂ ⟨N₁, a₁, b₁, h₁⟩ ⟨N₂, a₂, b₂, h₂⟩
    have hdecomp : f₁ * f₂ = ∑ m ∈ Finset.range N₁, ∑ n ∈ Finset.range N₂,
        ((a₁ m * a₂ n) • ⟨fun y => uRe R m y * uRe R n y,
          ((contDiff_uRe m).continuous.comp continuous_subtype_val).mul
            ((contDiff_uRe n).continuous.comp continuous_subtype_val)⟩ +
         (a₁ m * b₂ n) • ⟨fun y => uIm R n y * uRe R m y,
          ((contDiff_uIm n).continuous.comp continuous_subtype_val).mul
            ((contDiff_uRe m).continuous.comp continuous_subtype_val)⟩ +
         (b₁ m * a₂ n) • ⟨fun y => uIm R m y * uRe R n y,
          ((contDiff_uIm m).continuous.comp continuous_subtype_val).mul
            ((contDiff_uRe n).continuous.comp continuous_subtype_val)⟩ +
         (b₁ m * b₂ n) • ⟨fun y => uIm R m y * uIm R n y,
          ((contDiff_uIm m).continuous.comp continuous_subtype_val).mul
            ((contDiff_uIm n).continuous.comp continuous_subtype_val)⟩) := by
      ext y
      simp only [ContinuousMap.mul_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk,
        smul_eq_mul, h₁ y, h₂ y]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hdecomp]
    exact hfin _ _ fun m _ => hfin _ _ fun n _ =>
      hadd _ _ (hadd _ _ (hadd _ _
        (hsmul _ _ (hcc m n)) (hsmul _ _ (hsc n m)))
        (hsmul _ _ (hsc m n))) (hsmul _ _ (hss m n))
  have hgen : ∀ x ∈ ({p0, p1} : Set _), IsTrig x := by
    intro x hx
    rcases hx with rfl | rfl
    · refine ⟨2, fun k => if k = 1 then R else 0, fun _ => 0, fun y => ?_⟩
      obtain ⟨φ, _, hφ⟩ := exists_circPt_of_mem_sphere hR y.2
      simp only [p0, ContinuousMap.coe_mk, ← hφ, circPt_apply_zero,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, uRe_circPt hR]
      simp
    · refine ⟨2, fun _ => 0, fun k => if k = 1 then R else 0, fun y => ?_⟩
      obtain ⟨φ, _, hφ⟩ := exists_circPt_of_mem_sphere hR y.2
      simp only [p1, ContinuousMap.coe_mk, ← hφ, circPt_apply_one,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, uIm_circPt hR]
      simp
  have hq_trig : IsTrig q :=
    Algebra.adjoin_induction hgen hconst (fun x y _ _ => hadd x y) (fun x y _ _ => hmul x y) hqA
  rcases hq_trig with ⟨N, a, b, hqeq⟩
  refine ⟨N, a, b, fun y => ?_⟩
  rw [← hqeq y]
  have hd : dist (g y) (q y) ≤ dist g q := ContinuousMap.dist_apply_le_dist y
  rw [Real.dist_eq] at hd
  exact lt_of_le_of_lt hd hqdist

private lemma helmKernel_nonneg {R : ℝ} (hR : 0 < R) {x : Plane}
    (hx : x ∈ Metric.ball 0 R) (φ₀ : ℝ) : 0 ≤ helmKernel R x φ₀ := by
  by_contra hneg
  push Not at hneg
  -- Build nonnegative continuous bump function on `sphere 0 R` centered at `y₀ = circPt R φ₀`
  let y₀ : Plane := circPt R φ₀
  have hcont_k : Continuous (helmKernel R x) := continuous_helmKernel_phi hR hx

  -- Actually define bump directly on `sphere 0 R`: b(y) = max 0 (r - ‖y - y₀‖)
  -- For small r > 0, `‖circPt R φ - y₀‖ < r` implies `helmKernel R x φ < 0`!
  have hsmall : ∃ r : ℝ, 0 < r ∧ ∀ φ : ℝ, ‖circPt R φ - y₀‖ < r →
      helmKernel R x φ < helmKernel R x φ₀ / 2 := by
    -- By compactness of {φ ∈ [0, 2π] | helmKernel R x φ ≥ helmKernel R x φ₀ / 2}
    let K : Set ℝ := {φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
      helmKernel R x φ₀ / 2 ≤ helmKernel R x φ}
    have hKc : IsCompact K := isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.inter (isClosed_le continuous_const hcont_k))
      (fun _ h => h.1)
    by_cases hKne : K.Nonempty
    · obtain ⟨φm, hφmK, hφm_min⟩ := hKc.exists_isMinOn hKne
        (((continuous_circPt R).sub continuous_const).norm).continuousOn
      have hpos : 0 < ‖circPt R φm - y₀‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro heq
        have hcos : Real.cos φm = Real.cos φ₀ := by
          have := congrArg (fun p : Plane => p 0) heq
          simp only [y₀, circPt_apply_zero] at this
          exact mul_left_cancel₀ hR.ne' this
        have hsin : Real.sin φm = Real.sin φ₀ := by
          have := congrArg (fun p : Plane => p 1) heq
          simp only [y₀, circPt_apply_one] at this
          exact mul_left_cancel₀ hR.ne' this
        have hkeq : helmKernel R x φm = helmKernel R x φ₀ := by
          unfold helmKernel helmTerm
          congr 1; ext n
          have he : Complex.exp (φm * Complex.I) = Complex.exp (φ₀ * Complex.I) :=
            Complex.ext
              (by simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos])
              (by simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin])
          have hpn : Complex.exp ((n * φm : ℝ) * Complex.I) =
              Complex.exp ((n * φ₀ : ℝ) * Complex.I) := by
            have e1 : ((n * φm : ℝ) : ℂ) * Complex.I = (n : ℕ) * (φm * Complex.I) := by
              push_cast; ring
            have e2 : ((n * φ₀ : ℝ) : ℂ) * Complex.I = (n : ℕ) * (φ₀ * Complex.I) := by
              push_cast; ring
            rw [e1, e2, Complex.exp_nat_mul, Complex.exp_nat_mul, he]
          have hre_exp : ∀ t : ℝ, (Complex.exp ((t : ℂ) * Complex.I)).re = Real.cos t := by
            intro t
            rw [Complex.exp_mul_I, show Complex.cos t = (Real.cos t : ℂ) from
              (Complex.ofReal_cos t).symm, show Complex.sin t = (Real.sin t : ℂ) from
              (Complex.ofReal_sin t).symm]
            simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im]
            ring
          have him_exp : ∀ t : ℝ, (Complex.exp ((t : ℂ) * Complex.I)).im = Real.sin t := by
            intro t
            rw [Complex.exp_mul_I, show Complex.cos t = (Real.cos t : ℂ) from
              (Complex.ofReal_cos t).symm, show Complex.sin t = (Real.sin t : ℂ) from
              (Complex.ofReal_sin t).symm]
            simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im]
            ring
          have hcn : Real.cos (n * φm) = Real.cos (n * φ₀) := by
            rw [← hre_exp, ← hre_exp, hpn]
          have hsn : Real.sin (n * φm) = Real.sin (n * φ₀) := by
            rw [← him_exp, ← him_exp, hpn]
          rw [hcn, hsn]
        linarith [hφmK.2]
      refine ⟨‖circPt R φm - y₀‖, hpos, fun φ hlt => ?_⟩
      by_contra hge; push Not at hge
      have h2pi_pos : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
      let k : ℤ := Int.floor (φ / (2 * Real.pi))
      let ψ : ℝ := φ - (k : ℝ) * (2 * Real.pi)
      have hψ_mem : ψ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        have hfl := Int.floor_le (φ / (2 * Real.pi))
        have hlt' := Int.lt_floor_add_one (φ / (2 * Real.pi))
        have h1 : (k : ℝ) * (2 * Real.pi) ≤ φ := (le_div_iff₀ h2pi_pos).mp hfl
        have h2 : φ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp hlt'
        exact ⟨by linarith, by linarith⟩
      have hper_int : ∀ (m : ℤ) (t : ℝ), helmKernel R x (t + m * (2 * Real.pi)) =
          helmKernel R x t := fun m t => by
        unfold helmKernel helmTerm
        congr 1; ext n
        have hc : Real.cos ((n : ℝ) * (t + m * (2 * Real.pi))) = Real.cos ((n : ℝ) * t) := by
          rw [mul_add, show (n : ℝ) * ((m : ℝ) * (2 * Real.pi)) =
            (((n : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
          exact Real.cos_add_int_mul_two_pi _ _
        have hs : Real.sin ((n : ℝ) * (t + m * (2 * Real.pi))) = Real.sin ((n : ℝ) * t) := by
          rw [mul_add, show (n : ℝ) * ((m : ℝ) * (2 * Real.pi)) =
            (((n : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
          exact Real.sin_add_int_mul_two_pi _ _
        rw [hc, hs]
      have hcpt : circPt R ψ = circPt R φ := by
        ext i; fin_cases i
        · change circPt R ψ 0 = circPt R φ 0
          rw [circPt_apply_zero, circPt_apply_zero,
            show ψ = φ + ((-k : ℤ) : ℝ) * (2 * Real.pi) by dsimp only [ψ]; push_cast; ring,
            Real.cos_add_int_mul_two_pi]
        · change circPt R ψ 1 = circPt R φ 1
          rw [circPt_apply_one, circPt_apply_one,
            show ψ = φ + ((-k : ℤ) : ℝ) * (2 * Real.pi) by dsimp only [ψ]; push_cast; ring,
            Real.sin_add_int_mul_two_pi]
      have hkψ : helmKernel R x ψ = helmKernel R x φ := by
        have := hper_int (-k) φ
        simpa [ψ, sub_eq_add_neg] using this
      have hmin : ‖circPt R φm - y₀‖ ≤ ‖circPt R ψ - y₀‖ :=
        hφm_min ⟨hψ_mem, by rw [hkψ]; exact hge⟩
      rw [hcpt] at hmin
      linarith
    · refine ⟨1, zero_lt_one, fun φ _ => ?_⟩
      by_contra hge; push Not at hge
      have h2pi_pos : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
      let k : ℤ := Int.floor (φ / (2 * Real.pi))
      let ψ : ℝ := φ - (k : ℝ) * (2 * Real.pi)
      have hψ_mem : ψ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        have hfl := Int.floor_le (φ / (2 * Real.pi))
        have hlt' := Int.lt_floor_add_one (φ / (2 * Real.pi))
        exact ⟨by linarith [(le_div_iff₀ h2pi_pos).mp hfl],
               by linarith [(div_lt_iff₀ h2pi_pos).mp hlt']⟩
      have hkψ : helmKernel R x ψ = helmKernel R x φ := by
        unfold helmKernel helmTerm
        congr 1; ext n
        have heq : (n : ℝ) * ψ = (n : ℝ) * φ + (((-(n : ℤ) * k) : ℤ) : ℝ) * (2 * Real.pi) := by
          dsimp only [ψ]; push_cast; ring
        rw [heq, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      exact hKne ⟨ψ, hψ_mem, by rw [hkψ]; exact hge⟩
  rcases hsmall with ⟨r, hr_pos, hr_neg⟩
  let bump : C(Metric.sphere (0 : Plane) R, ℝ) :=
    ⟨fun y => max 0 (r - ‖(y : Plane) - y₀‖),
     continuous_const.max (continuous_const.sub (continuous_subtype_val.sub continuous_const).norm)⟩
  have hbump_nn : ∀ φ, 0 ≤ bump ⟨circPt R φ, circPt_mem_sphere hR.le φ⟩ := fun _ => le_max_left _ _
  have hcont_b : Continuous (fun φ => bump ⟨circPt R φ, circPt_mem_sphere hR.le φ⟩) :=
    bump.continuous.comp ((continuous_circPt R).subtype_mk _)
  have hint_neg : helmExt R (fun φ => bump ⟨circPt R φ, circPt_mem_sphere hR.le φ⟩) x < 0 := by
    unfold helmExt
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity [Real.pi_pos]
    have hle0 : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        bump ⟨circPt R φ, circPt_mem_sphere hR.le φ⟩ * helmKernel R x φ ≤ 0 := fun φ _ => by
      by_cases hlt : ‖circPt R φ - y₀‖ < r
      · exact mul_nonpos_of_nonneg_of_nonpos (hbump_nn φ) (by linarith [hr_neg φ hlt])
      · push Not at hlt
        have : bump ⟨circPt R φ, circPt_mem_sphere hR.le φ⟩ = 0 :=
          max_eq_left (by linarith)
        simp [this]
    obtain ⟨φ₁, hφ₁_mem, hφ₁_eq⟩ :=
      exists_circPt_of_mem_sphere hR (circPt_mem_sphere hR.le φ₀)
    have hφ₁_strict : bump ⟨circPt R φ₁, circPt_mem_sphere hR.le φ₁⟩ * helmKernel R x φ₁ < 0 := by
      have hb : bump ⟨circPt R φ₁, circPt_mem_sphere hR.le φ₁⟩ = r := by
        simp [bump, y₀, hφ₁_eq, max_eq_right hr_pos.le]
      rw [hb]
      have hk : helmKernel R x φ₁ < helmKernel R x φ₀ / 2 :=
        hr_neg φ₁ (by simp [y₀, hφ₁_eq, hr_pos])
      nlinarith
    have hneg_int : 0 < ∫ φ in (0 : ℝ)..(2 * Real.pi),
        -(bump ⟨circPt R φ, circPt_mem_sphere hR.le φ⟩ * helmKernel R x φ) := by
      refine intervalIntegral.integral_pos h2pi (hcont_b.mul hcont_k).neg.continuousOn
        (fun φ hφ => neg_nonneg.mpr (hle0 φ ⟨hφ.1.le, hφ.2⟩))
        ⟨φ₁, ⟨hφ₁_mem.1.le, hφ₁_mem.2⟩, neg_pos.mpr hφ₁_strict⟩
    rw [intervalIntegral.integral_neg] at hneg_int
    linarith
  -- Approximate bump uniformly by a nonnegative trig polynomial using Stone-Weierstrass
  have h2pi_pos : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  obtain ⟨Mk, hMk⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
      hcont_k.continuousOn
  set M := max 1 Mk
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set I := helmExt R (fun φ => bump ⟨circPt R φ, circPt_mem_sphere hR.le φ⟩) x
  set ε := -I / (4 * (2 * Real.pi * M))
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨N, a, b, happrox⟩ := exists_trig_approx hR bump hε
  let a' : ℕ → ℝ := fun n => if n = 0 then a 0 + ε else a n
  let N' := max N 1
  let trig : Plane → ℝ := fun z =>
    ∑ n ∈ Finset.range N', ((if n < N then a n else 0) * uRe R n z +
      (if n < N then b n else 0) * uIm R n z) + ε * uRe R 0 z
  have htrig_val : ∀ y : Metric.sphere (0 : Plane) R,
      trig y = (∑ n ∈ Finset.range N, (a n * uRe R n y + b n * uIm R n y)) + ε := by
    intro y
    have hu0 : uRe R 0 y = 1 := by
      obtain ⟨φ, _, hφ⟩ := exists_circPt_of_mem_sphere hR y.2
      rw [← hφ, uRe_circPt hR]; simp
    have hsum_eq : ∑ n ∈ Finset.range N',
        ((if n < N then a n else 0) * uRe R n y +
         (if n < N then b n else 0) * uIm R n y) =
        ∑ n ∈ Finset.range N, (a n * uRe R n y + b n * uIm R n y) := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_left N 1))]
      · refine Finset.sum_congr rfl fun n hn => by rw [Finset.mem_range] at hn; simp [hn]
      · intro n _ hn; rw [Finset.mem_range] at hn; simp [hn]
    change (∑ n ∈ Finset.range N', ((if n < N then a n else 0) * uRe R n y +
      (if n < N then b n else 0) * uIm R n y)) + ε * uRe R 0 y = _
    rw [hsum_eq, hu0, mul_one]
  have htrig_nn : ∀ y ∈ Metric.sphere (0 : Plane) R, 0 ≤ trig y := by
    intro y hy
    have ha := abs_lt.mp (happrox ⟨y, hy⟩)
    have hbn : 0 ≤ bump ⟨y, hy⟩ := le_max_left _ _
    rw [htrig_val ⟨y, hy⟩]; linarith
  have htrig_c2 : ContDiff ℝ 2 trig := by
    refine ContDiff.add ?_ (contDiff_const.mul (contDiff_uRe 0))
    refine ContDiff.sum fun n _ =>
      (contDiff_const.mul (contDiff_uRe n)).add (contDiff_const.mul (contDiff_uIm n))
  have htrig_pde : ∀ z ∈ Metric.ball (0 : Plane) R, laplacian trig z - trig z ≤ 0 := by
    intro z _
    have hsum_lap : ∀ (s : Finset ℕ) (F : ℕ → Plane → ℝ),
        (∀ n ∈ s, ContDiff ℝ 2 (F n)) →
        (∀ n ∈ s, laplacian (F n) z = F n z) →
        laplacian (fun w => ∑ n ∈ s, F n w) z = ∑ n ∈ s, F n z := by
      classical
      intro s F hFc hFl
      induction s using Finset.induction_on with
      | empty => simpa using laplacian_const 0 z
      | insert k s hk ih =>
        simp_rw [Finset.sum_insert hk]
        rw [laplacian_add (hFc k (Finset.mem_insert_self k s)).contDiffAt
          (ContDiff.sum fun n hn => hFc n (Finset.mem_insert_of_mem hn)).contDiffAt,
          hFl k (Finset.mem_insert_self k s),
          ih (fun n hn => hFc n (Finset.mem_insert_of_mem hn))
             (fun n hn => hFl n (Finset.mem_insert_of_mem hn))]
    have h1 : laplacian trig z = trig z := by
      dsimp only [trig]
      rw [laplacian_add
          (ContDiff.sum fun n _ => (contDiff_const.mul (contDiff_uRe n)).add
            (contDiff_const.mul (contDiff_uIm n))).contDiffAt
          (contDiff_const.mul (contDiff_uRe 0)).contDiffAt,
        laplacian_const_mul _ (contDiff_uRe 0).contDiffAt, laplacian_uRe,
        hsum_lap (Finset.range N') _
          (fun n _ => (contDiff_const.mul (contDiff_uRe n)).add
            (contDiff_const.mul (contDiff_uIm n)))
          (fun n _ => by
            rw [laplacian_add (contDiff_const.mul (contDiff_uRe n)).contDiffAt
                (contDiff_const.mul (contDiff_uIm n)).contDiffAt,
              laplacian_const_mul _ (contDiff_uRe n).contDiffAt,
              laplacian_const_mul _ (contDiff_uIm n).contDiffAt,
              laplacian_uRe, laplacian_uIm])]
    linarith
  have htrig_x_nn : 0 ≤ trig x :=
    helmholtz_min_principle hR htrig_c2.continuous.continuousOn htrig_c2.contDiffOn
      htrig_pde htrig_nn x (Metric.ball_subset_closedBall hx)
  -- On the other hand, helmExt of `trig ∘ circPt R` equals `trig x`
  have htrig_ext : helmExt R (fun φ => trig (circPt R φ)) x = trig x := by
    have hcb : ∀ φ, trig (circPt R φ) =
        (∑ n ∈ Finset.range N', ((if n < N then a n else 0) * Real.cos (n * φ) +
          (if n < N then b n else 0) * Real.sin (n * φ))) + ε * Real.cos ((0 : ℕ) * φ) := by
      intro φ; simp [trig, uRe_circPt hR, uIm_circPt hR]
    unfold helmExt
    simp_rw [hcb, add_mul, Finset.sum_mul]
    have hterm_int : ∀ n : ℕ, IntervalIntegrable
        (fun φ => ((if n < N then a n else 0) * Real.cos (n * φ) +
          (if n < N then b n else 0) * Real.sin (n * φ)) * helmKernel R x φ)
        volume 0 (2 * Real.pi) := fun n => Continuous.intervalIntegrable (by fun_prop) _ _
    have hsum_int : IntervalIntegrable
        (fun φ => ∑ n ∈ Finset.range N', ((if n < N then a n else 0) * Real.cos (n * φ) +
          (if n < N then b n else 0) * Real.sin (n * φ)) * helmKernel R x φ)
        volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (continuous_finsetSum (Finset.range N') fun n _ =>
        by fun_prop) _ _
    have h0_int : IntervalIntegrable
        (fun φ => ε * Real.cos ((0 : ℕ) * φ) * helmKernel R x φ) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add hsum_int h0_int,
      intervalIntegral.integral_finsetSum (fun n _ => hterm_int n)]
    have h0 : ∫ φ in (0 : ℝ)..(2 * Real.pi), ε * Real.cos ((0 : ℕ) * φ) * helmKernel R x φ =
        ε * uRe R 0 x := by
      simp_rw [mul_assoc]
      rw [intervalIntegral.integral_const_mul]
      exact congrArg (ε * ·) (helmExt_cos hR 0 hx)
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    simp_rw [add_mul, mul_assoc]
    have hc_int : IntervalIntegrable
        (fun φ => (if n < N then a n else 0) * (Real.cos (n * φ) * helmKernel R x φ))
        volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
    have hs_int : IntervalIntegrable
        (fun φ => (if n < N then b n else 0) * (Real.sin (n * φ) * helmKernel R x φ))
        volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add hc_int hs_int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [show ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (n * φ) * helmKernel R x φ = uRe R n x
          from helmExt_cos hR n hx,
        show ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin (n * φ) * helmKernel R x φ = uIm R n x
          from helmExt_sin hR n hx]
  -- Compare `trig x = helmExt (trig ∘ circPt)` with `I = helmExt (bump ∘ circPt)`
  have hdiff_le : |trig x - I| ≤ 2 * ε * (2 * Real.pi * M) := by
    rw [← htrig_ext]
    dsimp only [I, helmExt]
    have hi1 : IntervalIntegrable (fun φ => trig (circPt R φ) * helmKernel R x φ)
        volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable
        ((htrig_c2.continuous.comp (continuous_circPt R)).mul hcont_k) _ _
    have hi2 : IntervalIntegrable
        (fun φ => bump ⟨circPt R φ, circPt_mem_sphere hR.le φ⟩ * helmKernel R x φ)
        volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (hcont_b.mul hcont_k) _ _
    rw [← intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_of_le h2pi_pos.le]
    calc |∫ φ in Set.Ioc 0 (2 * Real.pi),
            (trig (circPt R φ) * helmKernel R x φ -
             bump ⟨circPt R φ, circPt_mem_sphere hR.le φ⟩ * helmKernel R x φ)|
        ≤ ∫ φ in Set.Ioc 0 (2 * Real.pi),
            ‖trig (circPt R φ) * helmKernel R x φ -
             bump ⟨circPt R φ, circPt_mem_sphere hR.le φ⟩ * helmKernel R x φ‖ := by
          have := norm_integral_le_integral_norm
            (f := fun φ => trig (circPt R φ) * helmKernel R x φ -
              bump ⟨circPt R φ, circPt_mem_sphere hR.le φ⟩ * helmKernel R x φ)
            (μ := volume.restrict (Set.Ioc 0 (2 * Real.pi)))
          rwa [Real.norm_eq_abs] at this
      _ ≤ ∫ _ in Set.Ioc 0 (2 * Real.pi), (2 * ε * M) := by
          refine integral_mono_ae ?_
            (integrableOn_const (hs := by
              rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_ne_top)) ?_
          · exact (((htrig_c2.continuous.comp (continuous_circPt R)).mul hcont_k).sub
              (hcont_b.mul hcont_k)).norm.continuousOn.integrableOn_Icc.mono_set
              Set.Ioc_subset_Icc_self
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
            rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
            have h1 : |trig (circPt R φ) -
                bump ⟨circPt R φ, circPt_mem_sphere hR.le φ⟩| ≤ 2 * ε := by
              rw [htrig_val ⟨circPt R φ, circPt_mem_sphere hR.le φ⟩]
              have ha := abs_lt.mp (happrox ⟨circPt R φ, circPt_mem_sphere hR.le φ⟩)
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            have h2 : |helmKernel R x φ| ≤ M :=
              (show |helmKernel R x φ| ≤ Mk by
                simpa [Real.norm_eq_abs] using hMk φ ⟨hφ.1.le, hφ.2⟩).trans (le_max_right _ _)
            exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      _ = 2 * ε * (2 * Real.pi * M) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal h2pi_pos.le]
          ring
  have hval : 2 * ε * (2 * Real.pi * M) = -I / 2 := by
    dsimp only [ε]; field_simp [show (2 * Real.pi * M) ≠ 0 by positivity]; ring
  rw [hval] at hdiff_le
  have := (abs_le.mp hdiff_le).2
  linarith

private lemma helmExt_const_one {R : ℝ} (hR : 0 < R) {x : Plane} (hx : x ∈ Metric.ball 0 R) :
    helmExt R (fun _ => 1) x = uRe R 0 x := by
  simpa using helmExt_cos hR 0 hx

private lemma helmExt_abs_le {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B) {h : ℝ → ℝ}
    (hm : AEStronglyMeasurable h (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hbd : ∀ φ ∈ Set.Ioc 0 (2 * Real.pi), |h φ| ≤ B)
    {x : Plane} (hx : x ∈ Metric.ball 0 R) :
    |helmExt R h x| ≤ B := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity [Real.pi_pos]
  have hcont_k : Continuous (helmKernel R x) := continuous_helmKernel_phi hR hx
  unfold helmExt
  rw [intervalIntegral.integral_of_le h2pi]
  have hint_k : IntegrableOn (helmKernel R x) (Set.Ioc 0 (2 * Real.pi)) volume :=
    hcont_k.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  calc |∫ φ in Set.Ioc 0 (2 * Real.pi), h φ * helmKernel R x φ|
      ≤ ∫ φ in Set.Ioc 0 (2 * Real.pi), ‖h φ * helmKernel R x φ‖ := by
        have := norm_integral_le_integral_norm
          (f := fun φ => h φ * helmKernel R x φ) (μ := volume.restrict (Set.Ioc 0 (2 * Real.pi)))
        rwa [Real.norm_eq_abs] at this
    _ ≤ ∫ φ in Set.Ioc 0 (2 * Real.pi), B * helmKernel R x φ := by
        refine integral_mono_ae ?_ (hint_k.const_mul B) ?_
        · exact (hint_k.const_mul B).mono' (hm.mul hcont_k.aestronglyMeasurable).norm
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
                simp only [Real.norm_eq_abs, abs_abs, abs_mul,
                  abs_of_nonneg (helmKernel_nonneg hR hx φ)]
                exact mul_le_mul_of_nonneg_right (hbd φ hφ) (helmKernel_nonneg hR hx φ))
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (helmKernel_nonneg hR hx φ)]
          exact mul_le_mul_of_nonneg_right (hbd φ hφ) (helmKernel_nonneg hR hx φ)
    _ = B * helmExt R (fun _ => 1) x := by
        rw [integral_const_mul]; simp [helmExt, intervalIntegral.integral_of_le h2pi]
    _ = B * uRe R 0 x := by rw [helmExt_const_one hR hx]
    _ ≤ B * 1 := by
        apply mul_le_mul_of_nonneg_left _ hB
        have hxn : ‖x‖ < R := by simpa [Metric.mem_ball] using hx
        have hxc : x ∈ Metric.closedBall (0 : Plane) ‖x‖ := by simp [Metric.mem_closedBall]
        have := (abs_le.mp (abs_uRe_le hR (norm_nonneg x) hxn.le 0 hxc)).2
        simpa [pow_zero] using this
    _ = B := mul_one B

private lemma helmExt_continuousOn_closedBall {R : ℝ} (hR : 0 < R) {g : Plane → ℝ}
    (hg : ContinuousOn g (Metric.sphere 0 R)) :
    letI : DecidablePred (· ∈ Metric.ball (0 : Plane) R) := Classical.decPred _
    let v : Plane → ℝ := fun x =>
      if x ∈ Metric.ball 0 R then helmExt R (fun φ => g (circPt R φ)) x else g x
    ContinuousOn v (Metric.closedBall 0 R) := by
  classical
  intro v
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  let gc : C(Metric.sphere (0 : Plane) R, ℝ) :=
    ⟨fun y => g y, hg.comp_continuous continuous_subtype_val fun y => y.2⟩
  obtain ⟨N, a, b, happrox⟩ := exists_trig_approx hR gc (show 0 < ε / 3 by linarith)
  let trig : Plane → ℝ := fun z =>
    ∑ n ∈ Finset.range N, (a n * uRe R n z + b n * uIm R n z)
  have htrig_cont : Continuous trig :=
    continuous_finsetSum _ fun n _ =>
      (continuous_const.mul (contDiff_uRe n).continuous).add
        (continuous_const.mul (contDiff_uIm n).continuous)
  have htrig_diff : ∀ x ∈ Metric.closedBall (0 : Plane) R, |v x - trig x| ≤ ε / 3 := by
    intro x hx
    by_cases hxb : x ∈ Metric.ball (0 : Plane) R
    · simp only [v, hxb, if_true]
      have hte : helmExt R (fun φ => trig (circPt R φ)) x = trig x := by
        have hcont_k := continuous_helmKernel_phi hR hxb
        have hcb : ∀ φ, trig (circPt R φ) =
            ∑ n ∈ Finset.range N, (a n * Real.cos (n * φ) + b n * Real.sin (n * φ)) := by
          intro φ; simp [trig, uRe_circPt hR, uIm_circPt hR]
        unfold helmExt
        simp_rw [hcb, Finset.sum_mul]
        rw [intervalIntegral.integral_finsetSum (s := Finset.range N)
          (f := fun n φ => (a n * Real.cos (n * φ) + b n * Real.sin (n * φ)) * helmKernel R x φ)
          (fun n _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp_rw [add_mul, mul_assoc]
        have hci : IntervalIntegrable
            (fun φ => a n * (Real.cos (n * φ) * helmKernel R x φ)) volume 0 (2 * Real.pi) :=
          Continuous.intervalIntegrable (by fun_prop) _ _
        have hsi : IntervalIntegrable
            (fun φ => b n * (Real.sin (n * φ) * helmKernel R x φ)) volume 0 (2 * Real.pi) :=
          Continuous.intervalIntegrable (by fun_prop) _ _
        rw [intervalIntegral.integral_add hci hsi,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          show ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (n * φ) * helmKernel R x φ = uRe R n x
            from helmExt_cos hR n hxb,
          show ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin (n * φ) * helmKernel R x φ = uIm R n x
            from helmExt_sin hR n hxb]
      rw [← hte]
      have hcont_k := continuous_helmKernel_phi hR hxb
      have hcont_g : Continuous (fun φ => g (circPt R φ)) :=
        hg.comp_continuous (continuous_circPt R) (circPt_mem_sphere hR.le)
      have hsub : helmExt R (fun φ => g (circPt R φ)) x -
          helmExt R (fun φ => trig (circPt R φ)) x =
          helmExt R (fun φ => g (circPt R φ) - trig (circPt R φ)) x := by
        unfold helmExt
        have hi1 : IntervalIntegrable (fun φ => g (circPt R φ) * helmKernel R x φ)
            volume 0 (2 * Real.pi) :=
          Continuous.intervalIntegrable (hcont_g.mul hcont_k) _ _
        have hi2 : IntervalIntegrable (fun φ => trig (circPt R φ) * helmKernel R x φ)
            volume 0 (2 * Real.pi) :=
          Continuous.intervalIntegrable ((htrig_cont.comp (continuous_circPt R)).mul hcont_k) _ _
        rw [← intervalIntegral.integral_sub hi1 hi2]
        congr 1; ext φ; ring
      rw [hsub]
      exact helmExt_abs_le hR (by linarith)
        (hcont_g.sub (htrig_cont.comp (continuous_circPt R))).aestronglyMeasurable
        (fun φ _ => (happrox ⟨circPt R φ, circPt_mem_sphere hR.le φ⟩).le) hxb
    · simp only [v, hxb, if_false]
      have hxs : x ∈ Metric.sphere (0 : Plane) R := by
        rw [Metric.mem_sphere]
        have h1 : dist x 0 ≤ R := Metric.mem_closedBall.mp hx
        have h2 : ¬ dist x 0 < R := fun h => hxb (Metric.mem_ball.mpr h)
        linarith
      exact (happrox ⟨x, hxs⟩).le
  obtain ⟨δ, hδ, htd⟩ :=
    Metric.continuousAt_iff.mp (htrig_cont.continuousAt (x := x₀)) (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun x hx hdx => ?_⟩
  rw [Real.dist_eq]
  have h1 := htrig_diff x hx
  have h2 := htrig_diff x₀ hx₀
  have h3 : |trig x - trig x₀| < ε / 3 := by simpa [Real.dist_eq] using htd hdx
  have heq : v x - v x₀ = (v x - trig x) + (trig x - trig x₀) + (trig x₀ - v x₀) := by ring
  rw [heq]
  have ta := abs_add_le ((v x - trig x) + (trig x - trig x₀)) (trig x₀ - v x₀)
  have tb := abs_add_le (v x - trig x) (trig x - trig x₀)
  have tc : |trig x₀ - v x₀| = |v x₀ - trig x₀| := abs_sub_comm _ _
  linarith

/-! ### Explicit `L`-elliptic measure `ellipticMeas R` on `ball 0 R` -/

private noncomputable def driftKernel (R : ℝ) (x : Plane) (φ : ℝ) : ℝ :=
  Real.exp (circPt R φ 0 - x 0) * helmKernel R x φ

private lemma driftKernel_nonneg {R : ℝ} (hR : 0 < R) {x : Plane}
    (hx : x ∈ Metric.ball 0 R) (φ : ℝ) : 0 ≤ driftKernel R x φ :=
  mul_nonneg (Real.exp_pos _).le (helmKernel_nonneg hR hx φ)

private lemma continuous_driftKernel {R : ℝ} (hR : 0 < R) {x : Plane}
    (hx : x ∈ Metric.ball 0 R) : Continuous (driftKernel R x) :=
  (Real.continuous_exp.comp (((contDiff_coord 0).continuous.comp (continuous_circPt R)).sub
    continuous_const)).mul (continuous_helmKernel_phi hR hx)

private noncomputable def ellipticMeas (R : ℝ) (x : Plane) : Measure Plane :=
  letI : Decidable (x ∈ Metric.ball (0 : Plane) R) := Classical.propDecidable _
  if x ∈ Metric.ball (0 : Plane) R then
    ((volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).withDensity
      (fun φ => ENNReal.ofReal (driftKernel R x φ))).map (circPt R)
  else
    Measure.dirac x

private lemma integral_ellipticMeas_ball {R B : ℝ} (hR : 0 < R) (_hB : 0 ≤ B)
    {x : Plane} (hx : x ∈ Metric.ball 0 R) {h : Plane → ℝ}
    (hm : AEStronglyMeasurable h (ellipticMeas R x))
    (_hbd : ∀ y ∈ Metric.sphere 0 R, |h y| ≤ B) :
    ∫ y, h y ∂(ellipticMeas R x) =
      Real.exp (-x 0) * helmExt R (fun φ => Real.exp (circPt R φ 0) * h (circPt R φ)) x := by
  classical
  have hdef : ellipticMeas R x =
      ((volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).withDensity
        (fun φ => ENNReal.ofReal (driftKernel R x φ))).map (circPt R) := by
    simp [ellipticMeas, hx]
  rw [hdef, integral_map (continuous_circPt R).measurable.aemeasurable (by rwa [← hdef])]
  have hdk_nn : ∀ φ, 0 ≤ driftKernel R x φ := driftKernel_nonneg hR hx
  have hdk_cont : Continuous (driftKernel R x) := continuous_driftKernel hR hx
  rw [integral_withDensity_eq_integral_toReal_smul hdk_cont.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity [Real.pi_pos]
  unfold helmExt
  rw [intervalIntegral.integral_of_le h2pi, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun φ _ => ?_
  rw [ENNReal.toReal_ofReal (hdk_nn φ), smul_eq_mul]
  unfold driftKernel
  rw [sub_eq_add_neg, Real.exp_add]
  ring

private lemma isLHarmonic_exp_helmExt {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B) {h : ℝ → ℝ}
    (hm : AEStronglyMeasurable h (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hbd : ∀ φ ∈ Set.Ioc 0 (2 * Real.pi), |h φ| ≤ B) :
    IsLHarmonic alpha0 (Metric.ball 0 R) (fun x => Real.exp (-x 0) * helmExt R h x) := by
  have hhe := helmExt_c2_and_pde hR hB hm hbd
  refine ⟨((contDiff_coord 0).neg.exp.contDiffOn).mul hhe.1, fun x hx => ?_⟩
  rw [driftLaplacian_alpha0_gauge (hhe.1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)),
    hhe.2 x hx, sub_self, mul_zero]

private lemma isEllipticMeasure_ball {R : ℝ} (hR : 0 < R) :
    IsEllipticMeasure alpha0 (Metric.ball (0 : Plane) R) (ellipticMeas R) := by
  have hcl : closure (Metric.ball (0 : Plane) R) = Metric.closedBall 0 R :=
    closure_ball (0 : Plane) hR.ne'
  have hfr : frontier (Metric.ball (0 : Plane) R) = Metric.sphere 0 R :=
    frontier_ball (0 : Plane) hR.ne'
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity [Real.pi_pos]
  have hsupp : ∀ x ∈ closure (Metric.ball (0 : Plane) R),
      ellipticMeas R x (frontier (Metric.ball (0 : Plane) R))ᶜ = 0 := by
    intro x hx
    rw [hfr]
    by_cases hxb : x ∈ Metric.ball (0 : Plane) R
    · have hdef : ellipticMeas R x =
          ((volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).withDensity
            (fun φ => ENNReal.ofReal (driftKernel R x φ))).map (circPt R) := by
        simp [ellipticMeas, hxb]
      rw [hdef, Measure.map_apply (continuous_circPt R).measurable
        Metric.isClosed_sphere.isOpen_compl.measurableSet]
      have hemp : circPt R ⁻¹' (Metric.sphere (0 : Plane) R)ᶜ = ∅ := by
        ext φ
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
        exact circPt_mem_sphere hR.le φ
      simp [hemp]
    · have hxs : x ∈ Metric.sphere (0 : Plane) R := by
        rw [hcl] at hx
        rw [Metric.mem_sphere]
        have h1 := Metric.mem_closedBall.mp hx
        have h2 : ¬ dist x 0 < R := fun h => hxb (Metric.mem_ball.mpr h)
        linarith
      have hdef : ellipticMeas R x = Measure.dirac x := by simp [ellipticMeas, hxb]
      rw [hdef, Measure.dirac_apply' _ Metric.isClosed_sphere.isOpen_compl.measurableSet]
      have : x ∉ (Metric.sphere (0 : Plane) R)ᶜ := Set.notMem_compl_iff.mpr hxs
      simp [Set.indicator_of_notMem this]
  have hbdy_dirac : ∀ x ∈ frontier (Metric.ball (0 : Plane) R),
      ellipticMeas R x = Measure.dirac x := by
    intro x hx
    rw [hfr] at hx
    have hnb : x ∉ Metric.ball (0 : Plane) R := by
      intro h; linarith [Metric.mem_ball.mp h, Metric.mem_sphere.mp hx]
    simp [ellipticMeas, hnb]
  have hdirichlet : ∀ g : Plane → ℝ, ContinuousOn g (Metric.sphere 0 R) →
      ContinuousOn (fun x => ∫ y, g y ∂(ellipticMeas R x)) (Metric.closedBall 0 R) ∧
      IsLHarmonic alpha0 (Metric.ball 0 R) (fun x => ∫ y, g y ∂(ellipticMeas R x)) ∧
      ∀ x ∈ Metric.sphere 0 R, (∫ y, g y ∂(ellipticMeas R x)) = g x := by
    intro g hg
    let g' : Plane → ℝ := fun y => Real.exp (y 0) * g y
    have hg' : ContinuousOn g' (Metric.sphere 0 R) :=
      (Real.continuous_exp.comp (contDiff_coord 0).continuous).continuousOn.mul hg
    obtain ⟨Bg, hBg⟩ := (isCompact_sphere (0 : Plane) R).exists_bound_of_continuousOn hg
    set B := max 0 Bg
    have hB : 0 ≤ B := le_max_left _ _
    have hBg' : ∀ φ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
        |g' (circPt R φ)| ≤ Real.exp R * B := fun φ _ => by
      have hmem := circPt_mem_sphere hR.le φ
      have hc0 : circPt R φ 0 ≤ R := by
        have := norm_coord_le 0 (circPt R φ)
        have hn : ‖circPt R φ‖ = R := by simpa [Metric.mem_sphere] using hmem
        linarith [(abs_le.mp (this.trans_eq hn)).2]
      dsimp only [g']
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hgb : |g (circPt R φ)| ≤ B :=
        (show |g (circPt R φ)| ≤ Bg by simpa [Real.norm_eq_abs] using hBg _ hmem).trans
          (le_max_right _ _)
      exact mul_le_mul (Real.exp_le_exp.mpr hc0) hgb (abs_nonneg _) (Real.exp_pos R).le
    have hmeas_g : ∀ x ∈ Metric.ball (0 : Plane) R,
        AEStronglyMeasurable g (ellipticMeas R x) := fun x hx => by
      have hcs : IsClosed (Metric.sphere (0 : Plane) R) := Metric.isClosed_sphere
      have hμ : ellipticMeas R x (Metric.sphere (0 : Plane) R)ᶜ = 0 := by
        have := hsupp x (subset_closure hx); rwa [hfr] at this
      exact (hg.aestronglyMeasurable hcs.measurableSet).mono_measure
        (by
          refine Measure.le_iff.mpr fun S hS => ?_
          rw [Measure.restrict_apply hS]
          have hadd := measure_inter_add_sdiff S hcs.measurableSet (μ := ellipticMeas R x)
          have hz : ellipticMeas R x (S \ Metric.sphere 0 R) = 0 :=
            measure_mono_null (fun _ hz => hz.2) hμ
          rw [hz, add_zero] at hadd
          exact hadd.symm.le)
    classical
    have hform : ∀ x ∈ Metric.closedBall (0 : Plane) R,
        (∫ y, g y ∂(ellipticMeas R x)) =
          Real.exp (-x 0) * (if x ∈ Metric.ball 0 R then
            helmExt R (fun φ => g' (circPt R φ)) x else g' x) := by
      intro x hx
      by_cases hxb : x ∈ Metric.ball (0 : Plane) R
      · simp only [hxb, ↓reduceIte]
        exact integral_ellipticMeas_ball hR hB hxb (hmeas_g x hxb)
          (fun y hy => (show |g y| ≤ Bg by simpa [Real.norm_eq_abs] using hBg y hy).trans
            (le_max_right _ _))
      · simp only [hxb, ↓reduceIte, g']
        have hxs : x ∈ Metric.sphere (0 : Plane) R := by
          rw [Metric.mem_sphere]
          have h1 := Metric.mem_closedBall.mp hx
          have h2 : ¬ dist x 0 < R := fun h => hxb (Metric.mem_ball.mpr h)
          linarith
        have hd : ellipticMeas R x = Measure.dirac x := hbdy_dirac x (by rwa [hfr])
        rw [hd, integral_dirac, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hcont_ext := helmExt_continuousOn_closedBall hR hg'
    have hcont_u : ContinuousOn (fun x => ∫ y, g y ∂(ellipticMeas R x))
        (Metric.closedBall 0 R) :=
      ((Real.continuous_exp.comp
        (contDiff_coord 0).continuous.neg).continuousOn.mul hcont_ext).congr
        (fun x hx => hform x hx)
    have hharm_u : IsLHarmonic alpha0 (Metric.ball 0 R)
        (fun x => ∫ y, g y ∂(ellipticMeas R x)) := by
      have hh := isLHarmonic_exp_helmExt hR (mul_nonneg (Real.exp_pos R).le hB)
        (hg'.comp_continuous (continuous_circPt R) (circPt_mem_sphere hR.le)).aestronglyMeasurable
        hBg'
      have heq : Set.EqOn (fun x => ∫ y, g y ∂(ellipticMeas R x))
          (fun x => Real.exp (-x 0) * helmExt R (fun φ => g' (circPt R φ)) x)
          (Metric.ball 0 R) := fun x hx => by
        simpa [hx] using hform x (Metric.ball_subset_closedBall hx)
      refine ⟨hh.1.congr heq, fun x hx => ?_⟩
      rw [driftLaplacian_congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball 0 R, Metric.isOpen_ball.mem_nhds hx, heq⟩)]
      exact hh.2 x hx
    refine ⟨hcont_u, hharm_u, fun x hx => ?_⟩
    have hd : ellipticMeas R x = Measure.dirac x := hbdy_dirac x (by rwa [hfr])
    rw [hd, integral_dirac]
  have hprob : ∀ x ∈ closure (Metric.ball (0 : Plane) R),
      IsProbabilityMeasure (ellipticMeas R x) := by
    intro x hx
    rw [hcl] at hx
    by_cases hxb : x ∈ Metric.ball (0 : Plane) R
    · refine ⟨?_⟩
      have h1_dir := hdirichlet (fun _ => 1) continuousOn_const
      have h1_harm : IsLHarmonic alpha0 (Metric.ball 0 R) (fun _ => 1) :=
        ⟨contDiffOn_const, fun z _ => by
          simp [driftLaplacian, laplacian_const, partialDeriv_const]⟩
      have h1_eq : (∫ _ : Plane, (1 : ℝ) ∂(ellipticMeas R x)) = 1 :=
        driftLaplacian_unique hR h1_dir.1 continuousOn_const h1_dir.2.1 h1_harm
          (fun y hy => h1_dir.2.2 y hy) x hx
      have hdef : ellipticMeas R x =
          ((volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).withDensity
            (fun φ => ENNReal.ofReal (driftKernel R x φ))).map (circPt R) := by
        simp [ellipticMeas, hxb]
      have hdk_int : IntegrableOn (driftKernel R x) (Set.Ioc 0 (2 * Real.pi)) volume :=
        (continuous_driftKernel hR hxb).continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      have hfin : ellipticMeas R x Set.univ =
          ENNReal.ofReal (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), driftKernel R x φ) := by
        rw [hdef, Measure.map_apply (continuous_circPt R).measurable MeasurableSet.univ,
          Set.preimage_univ, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal hdk_int
            (Filter.Eventually.of_forall (driftKernel_nonneg hR hxb))]
      have hint_eq : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), driftKernel R x φ = 1 := by
        have h := integral_ellipticMeas_ball (h := fun _ : Plane => (1 : ℝ)) hR zero_le_one hxb
          aestronglyMeasurable_const (fun _ _ => by norm_num)
        rw [h1_eq] at h
        unfold helmExt at h
        rw [intervalIntegral.integral_of_le h2pi, ← integral_const_mul] at h
        refine (setIntegral_congr_fun measurableSet_Ioc fun φ _ => ?_).trans h.symm
        unfold driftKernel
        rw [sub_eq_add_neg, Real.exp_add]; ring
      rw [hfin, hint_eq, ENNReal.ofReal_one]
    · have hxs : x ∈ Metric.sphere (0 : Plane) R := by
        rw [Metric.mem_sphere]
        have h1 := Metric.mem_closedBall.mp hx
        have h2 : ¬ dist x 0 < R := fun h => hxb (Metric.mem_ball.mpr h)
        linarith
      rw [hbdy_dirac x (by rwa [hfr])]
      infer_instance
  refine ⟨hprob, hsupp, hbdy_dirac, ?_, ?_, ?_⟩
  · -- Clause 4: `x ↦ (ω x E).toReal` is L-harmonic on `ball 0 R` for measurable `E ⊆ sphere 0 R`
    intro E hE _
    let ind : ℝ → ℝ := fun φ =>
      Real.exp (circPt R φ 0) * E.indicator (fun _ => (1 : ℝ)) (circPt R φ)
    have hind_meas : AEStronglyMeasurable ind (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
      ((Real.continuous_exp.comp ((contDiff_coord 0).continuous.comp
        (continuous_circPt R))).measurable.mul
        ((measurable_const.indicator hE).comp
          (continuous_circPt R).measurable)).aestronglyMeasurable
    have hind_bd : ∀ φ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), |ind φ| ≤ Real.exp R := fun φ _ => by
      dsimp only [ind]
      have hmem := circPt_mem_sphere hR.le φ
      have hc0 : circPt R φ 0 ≤ R := by
        have := norm_coord_le 0 (circPt R φ)
        have hn : ‖circPt R φ‖ = R := by simpa [Metric.mem_sphere] using hmem
        linarith [(abs_le.mp (this.trans_eq hn)).2]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hi : |E.indicator (fun _ => (1 : ℝ)) (circPt R φ)| ≤ 1 := by
        by_cases h : circPt R φ ∈ E <;> simp [h]
      simpa using mul_le_mul (Real.exp_le_exp.mpr hc0) hi (abs_nonneg _) (Real.exp_pos R).le
    have hh := isLHarmonic_exp_helmExt hR (Real.exp_pos R).le hind_meas hind_bd
    have heq : Set.EqOn (fun x => (ellipticMeas R x E).toReal)
        (fun x => Real.exp (-x 0) * helmExt R ind x) (Metric.ball 0 R) := by
      intro x hx
      have : IsProbabilityMeasure (ellipticMeas R x) := hprob x (subset_closure hx)
      have hto : (ellipticMeas R x E).toReal =
          ∫ y, E.indicator (fun _ => (1 : ℝ)) y ∂(ellipticMeas R x) := by
        change (ellipticMeas R x).real E = ∫ y, E.indicator (1 : Plane → ℝ) y ∂(ellipticMeas R x)
        rw [integral_indicator_one hE]
      dsimp only
      rw [hto]
      exact integral_ellipticMeas_ball hR zero_le_one hx
        (measurable_const.indicator hE).aestronglyMeasurable
        (fun y _ => by by_cases h : y ∈ E <;> simp [h])
    refine ⟨hh.1.congr heq, fun x hx => ?_⟩
    rw [driftLaplacian_congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball 0 R, Metric.isOpen_ball.mem_nhds hx, heq⟩)]
    exact hh.2 x hx
  · -- Clause 5: Dirichlet solver for continuous boundary data
    intro g hg
    rw [hfr] at hg
    rw [hcl, hfr]
    exact hdirichlet g hg
  · -- Clause 6: Representation of classical L-harmonic functions
    intro u huc huh x hx
    rw [hcl] at huc hx
    have hd := hdirichlet u (huc.mono (Metric.sphere_subset_closedBall))
    exact driftLaplacian_unique hR huc hd.1 huh hd.2.1
      (fun y hy => (hd.2.2 y hy).symm) x hx

/-! ### Section 5: Rigidity of elliptic-measure-preserving homeomorphisms -/

private lemma cr_or_anticr {a b c d : ℝ}
    (hnorm : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2)
    (horth : a * c + b * d = 0) :
    (a = d ∧ b = -c) ∨ (a = -d ∧ b = c) := by
  have h1 : ((a - d) ^ 2 + (b + c) ^ 2) * ((a + d) ^ 2 + (b - c) ^ 2) = 0 := by
    have : (a - d) ^ 2 + (b + c) ^ 2 = 2 * (a ^ 2 + b ^ 2 - (a * d - b * c)) := by linarith
    have : (a + d) ^ 2 + (b - c) ^ 2 = 2 * (a ^ 2 + b ^ 2 + (a * d - b * c)) := by linarith
    nlinarith [sq_nonneg (a * c + b * d)]
  rcases mul_eq_zero.mp h1 with hpos | hneg
  · left
    exact ⟨by nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)],
           by nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]⟩
  · right
    exact ⟨by nlinarith [sq_nonneg (a + d), sq_nonneg (b - c)],
           by nlinarith [sq_nonneg (a + d), sq_nonneg (b - c)]⟩

private noncomputable def extendHomeo {D₁ D₂ : Set Plane}
    (f : closure D₁ ≃ₜ closure D₂) (z : Plane) : Plane :=
  letI : Decidable (z ∈ closure D₁) := Classical.propDecidable _
  if h : z ∈ closure D₁ then (f ⟨z, h⟩ : Plane) else 0

private lemma continuousOn_extendHomeo {D₁ D₂ : Set Plane}
    (f : closure D₁ ≃ₜ closure D₂) :
    ContinuousOn (extendHomeo f) (closure D₁) := by
  intro z hz
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ hz]
  have hc : Continuous (fun p : closure D₁ => (f p : Plane)) :=
    continuous_subtype_val.comp f.continuous
  have heq : (Set.domRestrict (closure D₁) (extendHomeo f)) =
      fun p : closure D₁ => (f p : Plane) := by
    ext p; simp [extendHomeo, p.2]
  rw [heq]
  exact hc.continuousAt

private lemma measurable_extendHomeo {D₁ D₂ : Set Plane}
    (f : closure D₁ ≃ₜ closure D₂) :
    Measurable (extendHomeo f) := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  have hopen_sub : IsOpen ((fun p : closure D₁ => (f p : Plane)) ⁻¹' U) :=
    hU.preimage (continuous_subtype_val.comp f.continuous)
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp hopen_sub
  have hpre : extendHomeo f ⁻¹' U =
      (V ∩ closure D₁) ∪ (if (0 : Plane) ∈ U then (closure D₁)ᶜ else ∅) := by
    ext z
    by_cases hz : z ∈ closure D₁
    · simp only [Set.mem_preimage, extendHomeo, hz, dite_true, Set.mem_union, Set.mem_inter_iff,
        and_true]
      have hmem : (f ⟨z, hz⟩ : Plane) ∈ U ↔ z ∈ V := by
        have := Set.ext_iff.mp hVeq ⟨z, hz⟩
        simpa using this.symm
      split_ifs <;> simp [hz, hmem]
    · simp only [Set.mem_preimage, extendHomeo, hz, dite_false, Set.mem_union, Set.mem_inter_iff,
        and_false, false_or]
      split_ifs with h0 <;> simp [hz, h0]
  rw [hpre]
  refine (hV.measurableSet.inter isClosed_closure.measurableSet).union ?_
  split_ifs
  · exact isClosed_closure.isOpen_compl.measurableSet
  · exact MeasurableSet.empty

private lemma map_elliptic_measure {D₁ D₂ : Set Plane}
    (hopen₁ : IsOpen D₁) (hopen₂ : IsOpen D₂)
    {ω₁ ω₂ : Plane → Measure Plane}
    (hω₁ : IsEllipticMeasure alpha0 D₁ ω₁)
    (hω₂ : IsEllipticMeasure alpha0 D₂ ω₂)
    (f : closure D₁ ≃ₜ closure D₂)
    (hf : PreservesEllipticMeasure D₁ D₂ ω₁ ω₂ f)
    (x : closure D₁) :
    Measure.map (extendHomeo f) (ω₁ x) = ω₂ (f x) := by
  have hF_meas : Measurable (extendHomeo f) := measurable_extendHomeo f
  have hfront_iff : ∀ p : closure D₁, (p : Plane) ∈ frontier D₁ ↔ (f p : Plane) ∈ frontier D₂ := by
    intro p
    rw [hopen₁.frontier_eq, hopen₂.frontier_eq]
    exact ⟨fun h => ⟨(f p).2, fun hd => h.2 ((hf.1 p).mpr hd)⟩,
           fun h => ⟨p.2, fun hd => h.2 ((hf.1 p).mp hd)⟩⟩
  ext S hS
  rw [Measure.map_apply hF_meas hS]
  have h1 : ω₁ x (extendHomeo f ⁻¹' S) = ω₁ x (extendHomeo f ⁻¹' S ∩ frontier D₁) := by
    have hadd := measure_inter_add_sdiff (μ := ω₁ x) (extendHomeo f ⁻¹' S)
      (t := frontier D₁) isClosed_frontier.measurableSet
    have hzero : ω₁ x (extendHomeo f ⁻¹' S \ frontier D₁) = 0 :=
      measure_mono_null (fun _ hz => hz.2) (hω₁.2.1 x x.2)
    rw [hzero, add_zero] at hadd
    exact hadd.symm
  rw [h1, hf.2 x (extendHomeo f ⁻¹' S ∩ frontier D₁)
    ((hF_meas hS).inter isClosed_frontier.measurableSet) Set.inter_subset_right]
  have himg : Subtype.val '' (f '' (Subtype.val ⁻¹' (extendHomeo f ⁻¹' S ∩ frontier D₁))) =
      S ∩ frontier D₂ := by
    ext y
    constructor
    · rintro ⟨q, ⟨p, ⟨hpS, hpfr⟩, rfl⟩, rfl⟩
      exact ⟨by simpa [extendHomeo, p.2] using hpS, (hfront_iff p).mp hpfr⟩
    · rintro ⟨hyS, hyfr⟩
      have hyc : y ∈ closure D₂ := frontier_subset_closure hyfr
      refine ⟨⟨y, hyc⟩, ⟨f.symm ⟨y, hyc⟩, ?_, f.apply_symm_apply _⟩, rfl⟩
      refine ⟨?_, (hfront_iff _).mpr (by simpa using hyfr)⟩
      simpa [extendHomeo, (f.symm ⟨y, hyc⟩).2] using hyS
  rw [himg]
  have h2 := measure_inter_add_sdiff (μ := ω₂ (f x)) S
    (t := frontier D₂) isClosed_frontier.measurableSet
  have hzero₂ : ω₂ (f x) (S \ frontier D₂) = 0 :=
    measure_mono_null (fun _ hz => hz.2) (hω₂.2.1 (f x) (f x).2)
  rw [hzero₂, add_zero] at h2
  exact h2

private lemma pullback_lharmonic {D₁ D₂ : Set Plane}
    (hopen₁ : IsOpen D₁) (hopen₂ : IsOpen D₂)
    {ω₁ ω₂ : Plane → Measure Plane}
    (hω₁ : IsEllipticMeasure alpha0 D₁ ω₁)
    (hω₂ : IsEllipticMeasure alpha0 D₂ ω₂)
    (f : closure D₁ ≃ₜ closure D₂)
    (hf : PreservesEllipticMeasure D₁ D₂ ω₁ ω₂ f)
    {u : Plane → ℝ} (hu_c2 : ContDiff ℝ 2 u)
    (hu_pde : ∀ y, driftLaplacian alpha0 u y = 0) :
    IsLHarmonic alpha0 D₁ (fun z => u (extendHomeo f z)) := by
  have hF_cont := continuousOn_extendHomeo f
  have hF_meas := measurable_extendHomeo f
  have hg_cont : ContinuousOn (fun z => u (extendHomeo f z)) (frontier D₁) :=
    hu_c2.continuous.comp_continuousOn (hF_cont.mono frontier_subset_closure)
  have hsol := (hω₁.2.2.2.2.1 (fun z => u (extendHomeo f z)) hg_cont).2.1
  have heq_on : Set.EqOn (fun z => u (extendHomeo f z))
      (fun z => ∫ w, u (extendHomeo f w) ∂(ω₁ z)) D₁ := by
    intro z hz
    have hzc : z ∈ closure D₁ := subset_closure hz
    have hu_rep := hω₂.2.2.2.2.2 u hu_c2.continuous.continuousOn
      ⟨hu_c2.contDiffOn, fun y _ => hu_pde y⟩ (f ⟨z, hzc⟩) (f ⟨z, hzc⟩).2
    have hmap := map_elliptic_measure hopen₁ hopen₂ hω₁ hω₂ f hf ⟨z, hzc⟩
    have hint : ∫ y, u y ∂(ω₂ (f ⟨z, hzc⟩)) = ∫ w, u (extendHomeo f w) ∂(ω₁ z) := by
      rw [← hmap, integral_map hF_meas.aemeasurable hu_c2.continuous.aestronglyMeasurable]
    have hfz : extendHomeo f z = (f ⟨z, hzc⟩ : Plane) := by simp [extendHomeo, hzc]
    dsimp only
    rw [hfz, hu_rep, hint]
  refine ⟨hsol.1.congr heq_on, fun z hz => ?_⟩
  rw [driftLaplacian_congr
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨D₁, hopen₁.mem_nhds hz, heq_on⟩)]
  exact hsol.2 z hz

private lemma rigidity_isometry_on_ball {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    {ω₁ ω₂ : Plane → Measure Plane}
    (hω₁ : IsEllipticMeasure alpha0 (Metric.ball 0 R₁) ω₁)
    (hω₂ : IsEllipticMeasure alpha0 (Metric.ball 0 R₂) ω₂)
    (f : closure (Metric.ball (0 : Plane) R₁) ≃ₜ closure (Metric.ball (0 : Plane) R₂))
    (hf : PreservesEllipticMeasure (Metric.ball 0 R₁) (Metric.ball 0 R₂) ω₁ ω₂ f) :
    ∀ x ∈ Metric.ball (0 : Plane) R₁, ∀ y ∈ Metric.ball (0 : Plane) R₁,
      ‖extendHomeo f x - extendHomeo f y‖ = ‖x - y‖ := by
  let D₁ := Metric.ball (0 : Plane) R₁
  let F := extendHomeo f
  let F₀ : Plane → ℝ := fun z => F z 0
  let F₁ : Plane → ℝ := fun z => F z 1
  have h0_pd : ∀ i : Fin 2, partialDeriv i (fun y : Plane => y 0) =
      fun _ => if (0 : Fin 2) = i then 1 else 0 := fun i => funext (partialDeriv_coord 0 i)
  have h1_pd : ∀ i : Fin 2, partialDeriv i (fun y : Plane => y 1) =
      fun _ => if (1 : Fin 2) = i then 1 else 0 := fun i => funext (partialDeriv_coord 1 i)
  have hu1 : IsLHarmonic alpha0 D₁ F₁ :=
    pullback_lharmonic Metric.isOpen_ball Metric.isOpen_ball hω₁ hω₂ f hf
      (contDiff_coord 1) (fun y => by
        simp [driftLaplacian, laplacian, h1_pd, partialDeriv_const, alpha0_zero, alpha0_one])
  have hu2_c2 : ContDiff ℝ 2 (fun y : Plane => y 1 ^ 2 - y 0) :=
    ((contDiff_coord 1).pow 2).sub (contDiff_coord 0)
  have hu2_pde : ∀ y : Plane, driftLaplacian alpha0 (fun w => w 1 ^ 2 - w 0) y = 0 := by
    intro y
    have hsq : (fun w : Plane => w 1 ^ 2) = (fun w : Plane => w 1 * w 1) := by ext w; ring
    have hmul := driftLaplacian_mul (α := alpha0) (contDiff_coord 1).contDiffAt
      (contDiff_coord 1).contDiffAt (x := y)
    have hd1 : driftLaplacian alpha0 (fun w : Plane => w 1) y = 0 := by
      simp [driftLaplacian, laplacian, h1_pd, partialDeriv_const, alpha0_zero, alpha0_one]
    have hd0 : driftLaplacian alpha0 (fun w : Plane => w 0) y = 2 := by
      simp [driftLaplacian, laplacian, h0_pd, partialDeriv_const, alpha0_zero, alpha0_one]
    have hdl_sq : driftLaplacian alpha0 (fun w : Plane => w 1 ^ 2) y = 2 := by
      rw [hsq, hmul, hd1, h1_pd 0, h1_pd 1]; norm_num
    have hdiff : driftLaplacian alpha0 (fun w : Plane => w 1 ^ 2 - w 0) y =
        driftLaplacian alpha0 (fun w : Plane => w 1 ^ 2) y -
          driftLaplacian alpha0 (fun w : Plane => w 0) y := by
      simp only [driftLaplacian,
        laplacian_sub ((contDiff_coord 1).pow 2).contDiffAt (contDiff_coord 0).contDiffAt,
        partialDeriv_sub (((contDiff_coord 1).pow 2).contDiffAt.differentiableAt (by norm_num))
          (differentiableAt_coord 0 y) 0,
        partialDeriv_sub (((contDiff_coord 1).pow 2).contDiffAt.differentiableAt (by norm_num))
          (differentiableAt_coord 0 y) 1]
      ring
    linarith
  have hu2 : IsLHarmonic alpha0 D₁ (fun z => F₁ z ^ 2 - F₀ z) :=
    pullback_lharmonic Metric.isOpen_ball Metric.isOpen_ball hω₁ hω₂ f hf hu2_c2 hu2_pde
  have hu3_c2 : ContDiff ℝ 2 (fun y : Plane => Real.exp ((-2 : ℝ) * y 0)) :=
    (contDiff_const.mul (contDiff_coord 0)).exp
  have hu3_pde : ∀ y : Plane,
      driftLaplacian alpha0 (fun w => Real.exp ((-2 : ℝ) * w 0)) y = 0 := by
    intro y
    rw [driftLaplacian_exp_mul alpha0 (-2) (contDiff_coord 0).contDiffAt]
    simp [driftLaplacian, laplacian, h0_pd, partialDeriv_const, alpha0_zero, alpha0_one]
    ring
  have hu3 : IsLHarmonic alpha0 D₁ (fun z => Real.exp ((-2 : ℝ) * F₀ z)) :=
    pullback_lharmonic Metric.isOpen_ball Metric.isOpen_ball hω₁ hω₂ f hf hu3_c2 hu3_pde
  have hu4_c2 : ContDiff ℝ 2 (fun y : Plane => y 1 * Real.exp ((-2 : ℝ) * y 0)) :=
    (contDiff_coord 1).mul hu3_c2
  have hu4_pde : ∀ y : Plane,
      driftLaplacian alpha0 (fun w => w 1 * Real.exp ((-2 : ℝ) * w 0)) y = 0 := by
    intro y
    rw [driftLaplacian_mul (contDiff_coord 1).contDiffAt hu3_c2.contDiffAt, hu3_pde y,
      partialDeriv_exp_mul (-2) (differentiableAt_coord 0 y) 0,
      partialDeriv_exp_mul (-2) (differentiableAt_coord 0 y) 1]
    simp [driftLaplacian, laplacian, h0_pd, h1_pd, partialDeriv_const, alpha0_zero, alpha0_one]
  have hu4 : IsLHarmonic alpha0 D₁ (fun z => F₁ z * Real.exp ((-2 : ℝ) * F₀ z)) :=
    pullback_lharmonic Metric.isOpen_ball Metric.isOpen_ball hω₁ hω₂ f hf hu4_c2 hu4_pde
  have hF0_c2 : ContDiffOn ℝ 2 F₀ D₁ := by
    have : F₀ = fun z => F₁ z ^ 2 - (F₁ z ^ 2 - F₀ z) := by ext z; ring
    rw [this]
    exact (hu1.1.pow 2).sub hu2.1
  have hF0_at : ∀ x ∈ D₁, ContDiffAt ℝ 2 F₀ x := fun x hx =>
    hF0_c2.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hF1_at : ∀ x ∈ D₁, ContDiffAt ℝ 2 F₁ x := fun x hx =>
    hu1.1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hLF0_eq_F1 : ∀ x ∈ D₁,
      driftLaplacian alpha0 F₀ x = 2 * (partialDeriv 0 F₁ x ^ 2 + partialDeriv 1 F₁ x ^ 2) := by
    intro x hx
    have h1 := hF1_at x hx
    have h0 := hF0_at x hx
    have hsq : (fun z => F₁ z ^ 2) = (fun z => F₁ z * F₁ z) := by ext z; ring
    have hmul := driftLaplacian_mul (α := alpha0) h1 h1
    rw [← hsq, hu1.2 x hx] at hmul
    have hd := hu2.2 x hx
    simp only [driftLaplacian] at hmul hd ⊢
    rw [laplacian_sub (h1.pow 2) h0,
      partialDeriv_sub ((h1.pow 2).differentiableAt (by norm_num))
        (h0.differentiableAt (by norm_num)) 0,
      partialDeriv_sub ((h1.pow 2).differentiableAt (by norm_num))
        (h0.differentiableAt (by norm_num)) 1] at hd
    linarith
  have hLF0_eq_F0 : ∀ x ∈ D₁,
      driftLaplacian alpha0 F₀ x = 2 * (partialDeriv 0 F₀ x ^ 2 + partialDeriv 1 F₀ x ^ 2) := by
    intro x hx
    have h := hu3.2 x hx
    rw [driftLaplacian_exp_mul alpha0 (-2) (hF0_at x hx)] at h
    have hpos : 0 < Real.exp ((-2 : ℝ) * F₀ x) := Real.exp_pos _
    nlinarith
  have hnorm_eq : ∀ x ∈ D₁,
      partialDeriv 0 F₀ x ^ 2 + partialDeriv 1 F₀ x ^ 2 =
        partialDeriv 0 F₁ x ^ 2 + partialDeriv 1 F₁ x ^ 2 := fun x hx => by
    linarith [hLF0_eq_F0 x hx, hLF0_eq_F1 x hx]
  have horth : ∀ x ∈ D₁,
      partialDeriv 0 F₀ x * partialDeriv 0 F₁ x +
        partialDeriv 1 F₀ x * partialDeriv 1 F₁ x = 0 := by
    intro x hx
    have h := hu4.2 x hx
    have he : ContDiffAt ℝ 2 (fun z => Real.exp ((-2 : ℝ) * F₀ z)) x :=
      (contDiffAt_const.mul (hF0_at x hx)).exp
    rw [driftLaplacian_mul (hF1_at x hx) he, hu1.2 x hx, hu3.2 x hx,
      partialDeriv_exp_mul (-2) ((hF0_at x hx).differentiableAt (by norm_num)) 0,
      partialDeriv_exp_mul (-2) ((hF0_at x hx).differentiableAt (by norm_num)) 1] at h
    have hpos : 0 < Real.exp ((-2 : ℝ) * F₀ x) := Real.exp_pos _
    nlinarith
  let detF : Plane → ℝ := fun x =>
    partialDeriv 0 F₀ x * partialDeriv 1 F₁ x - partialDeriv 1 F₀ x * partialDeriv 0 F₁ x
  let nsq : Plane → ℝ := fun x => partialDeriv 0 F₀ x ^ 2 + partialDeriv 1 F₀ x ^ 2
  have hdet_cont : ContinuousOn detF D₁ := fun x hx =>
    (((partialDeriv_differentiableAt (hF0_at x hx) 0).continuousAt.mul
      (partialDeriv_differentiableAt (hF1_at x hx) 1).continuousAt).sub
      ((partialDeriv_differentiableAt (hF0_at x hx) 1).continuousAt.mul
      (partialDeriv_differentiableAt (hF1_at x hx) 0).continuousAt)).continuousWithinAt
  have hnsq_cont : ContinuousOn nsq D₁ := fun x hx =>
    (((partialDeriv_differentiableAt (hF0_at x hx) 0).continuousAt.pow 2).add
      ((partialDeriv_differentiableAt (hF0_at x hx) 1).continuousAt.pow 2)).continuousWithinAt
  have hdet_pos_vals : ∀ x ∈ D₁, 0 < detF x →
      partialDeriv 0 F₀ x = 1 ∧ partialDeriv 1 F₀ x = 0 ∧
      partialDeriv 0 F₁ x = 0 ∧ partialDeriv 1 F₁ x = 1 := by
    intro x hx hpos
    have hev : ∀ᶠ y in nhds x, y ∈ D₁ ∧ 0 < detF y :=
      Filter.inter_mem (Metric.isOpen_ball.mem_nhds hx)
        ((hdet_cont.continuousAt (Metric.isOpen_ball.mem_nhds hx)).eventually (lt_mem_nhds hpos))
    have hcr : ∀ y, y ∈ D₁ → 0 < detF y →
        partialDeriv 0 F₀ y = partialDeriv 1 F₁ y ∧ partialDeriv 1 F₀ y = -partialDeriv 0 F₁ y := by
      intro y hy hp
      rcases cr_or_anticr (hnorm_eq y hy) (horth y hy) with h | h
      · exact h
      · exfalso
        have : detF y = -(partialDeriv 0 F₁ y ^ 2 + partialDeriv 1 F₁ y ^ 2) := by
          simp only [detF, h.1, h.2]; ring
        nlinarith [sq_nonneg (partialDeriv 0 F₁ y), sq_nonneg (partialDeriv 1 F₁ y)]
    have heq0 : partialDeriv 0 F₀ =ᶠ[nhds x] partialDeriv 1 F₁ :=
      hev.mono fun y hy => (hcr y hy.1 hy.2).1
    have heq1 : partialDeriv 1 F₀ =ᶠ[nhds x] fun y => -partialDeriv 0 F₁ y :=
      hev.mono fun y hy => (hcr y hy.1 hy.2).2
    have hlap0 : laplacian F₀ x = 0 := by
      rw [laplacian, partialDeriv_congr heq0 0, partialDeriv_congr heq1 1]
      have hneg : partialDeriv 1 (fun y => -partialDeriv 0 F₁ y) x =
          -partialDeriv 1 (partialDeriv 0 F₁) x := by
        simpa using partialDeriv_const_mul (-1) (partialDeriv_differentiableAt (hF1_at x hx) 0) 1
      rw [hneg, partialDeriv_comm (hF1_at x hx)]; ring
    have heq0' : partialDeriv 0 F₁ =ᶠ[nhds x] fun y => -partialDeriv 1 F₀ y :=
      hev.mono fun y hy => by linarith [(hcr y hy.1 hy.2).2]
    have heq1' : partialDeriv 1 F₁ =ᶠ[nhds x] partialDeriv 0 F₀ :=
      hev.mono fun y hy => (hcr y hy.1 hy.2).1.symm
    have hlap1 : laplacian F₁ x = 0 := by
      rw [laplacian, partialDeriv_congr heq0' 0, partialDeriv_congr heq1' 1]
      have hneg : partialDeriv 0 (fun y => -partialDeriv 1 F₀ y) x =
          -partialDeriv 0 (partialDeriv 1 F₀) x := by
        simpa using partialDeriv_const_mul (-1) (partialDeriv_differentiableAt (hF0_at x hx) 1) 0
      rw [hneg, partialDeriv_comm (hF0_at x hx)]; ring
    have hd1 : partialDeriv 0 F₁ x = 0 := by
      have := hu1.2 x hx
      simp only [driftLaplacian, hlap1, alpha0_zero, alpha0_one] at this; linarith
    have hcrx := hcr x hx hpos
    have hb0 : partialDeriv 1 F₀ x = 0 := by linarith [hcrx.2, hd1]
    have ha_sq : partialDeriv 0 F₀ x ^ 2 = partialDeriv 0 F₀ x := by
      have hL := hLF0_eq_F0 x hx
      simp only [driftLaplacian, hlap0, alpha0_zero, alpha0_one, hb0] at hL; linarith
    have ha_ne : partialDeriv 0 F₀ x ≠ 0 := fun ha0 => by
      have : detF x = 0 := by simp [detF, ha0, hb0]
      linarith
    have ha1 : partialDeriv 0 F₀ x = 1 := by
      rcases mul_eq_zero.mp (show partialDeriv 0 F₀ x * (partialDeriv 0 F₀ x - 1) = 0 by linarith)
        with h | h
      · exact (ha_ne h).elim
      · linarith
    exact ⟨ha1, hb0, hd1, by linarith [hcrx.1]⟩
  have hdet_neg_vals : ∀ x ∈ D₁, detF x < 0 →
      partialDeriv 0 F₀ x = 1 ∧ partialDeriv 1 F₀ x = 0 ∧
      partialDeriv 0 F₁ x = 0 ∧ partialDeriv 1 F₁ x = -1 := by
    intro x hx hneg_det
    have hev : ∀ᶠ y in nhds x, y ∈ D₁ ∧ detF y < 0 :=
      Filter.inter_mem (Metric.isOpen_ball.mem_nhds hx)
        ((hdet_cont.continuousAt
          (Metric.isOpen_ball.mem_nhds hx)).eventually (gt_mem_nhds hneg_det))
    have hacr : ∀ y, y ∈ D₁ → detF y < 0 →
        partialDeriv 0 F₀ y = -partialDeriv 1 F₁ y ∧ partialDeriv 1 F₀ y = partialDeriv 0 F₁ y := by
      intro y hy hn
      rcases cr_or_anticr (hnorm_eq y hy) (horth y hy) with h | h
      · exfalso
        have : detF y = partialDeriv 0 F₁ y ^ 2 + partialDeriv 1 F₁ y ^ 2 := by
          simp only [detF, h.1, h.2]; ring
        nlinarith [sq_nonneg (partialDeriv 0 F₁ y), sq_nonneg (partialDeriv 1 F₁ y)]
      · exact h
    have heq0 : partialDeriv 0 F₀ =ᶠ[nhds x] fun y => -partialDeriv 1 F₁ y :=
      hev.mono fun y hy => (hacr y hy.1 hy.2).1
    have heq1 : partialDeriv 1 F₀ =ᶠ[nhds x] partialDeriv 0 F₁ :=
      hev.mono fun y hy => (hacr y hy.1 hy.2).2
    have hlap0 : laplacian F₀ x = 0 := by
      rw [laplacian, partialDeriv_congr heq0 0, partialDeriv_congr heq1 1]
      have hneg : partialDeriv 0 (fun y => -partialDeriv 1 F₁ y) x =
          -partialDeriv 0 (partialDeriv 1 F₁) x := by
        simpa using partialDeriv_const_mul (-1) (partialDeriv_differentiableAt (hF1_at x hx) 1) 0
      rw [hneg, partialDeriv_comm (hF1_at x hx)]; ring
    have heq0' : partialDeriv 0 F₁ =ᶠ[nhds x] partialDeriv 1 F₀ :=
      hev.mono fun y hy => (hacr y hy.1 hy.2).2.symm
    have heq1' : partialDeriv 1 F₁ =ᶠ[nhds x] fun y => -partialDeriv 0 F₀ y :=
      hev.mono fun y hy => by linarith [(hacr y hy.1 hy.2).1]
    have hlap1 : laplacian F₁ x = 0 := by
      rw [laplacian, partialDeriv_congr heq0' 0, partialDeriv_congr heq1' 1]
      have hneg : partialDeriv 1 (fun y => -partialDeriv 0 F₀ y) x =
          -partialDeriv 1 (partialDeriv 0 F₀) x := by
        simpa using partialDeriv_const_mul (-1) (partialDeriv_differentiableAt (hF0_at x hx) 0) 1
      rw [hneg, partialDeriv_comm (hF0_at x hx)]; ring
    have hd1 : partialDeriv 0 F₁ x = 0 := by
      have := hu1.2 x hx
      simp only [driftLaplacian, hlap1, alpha0_zero, alpha0_one] at this; linarith
    have hacrx := hacr x hx hneg_det
    have hb0 : partialDeriv 1 F₀ x = 0 := by linarith [hacrx.2, hd1]
    have ha_sq : partialDeriv 0 F₀ x ^ 2 = partialDeriv 0 F₀ x := by
      have hL := hLF0_eq_F0 x hx
      simp only [driftLaplacian, hlap0, alpha0_zero, alpha0_one, hb0] at hL; linarith
    have ha_ne : partialDeriv 0 F₀ x ≠ 0 := fun ha0 => by
      have : detF x = 0 := by simp [detF, ha0, hb0]
      linarith
    have ha1 : partialDeriv 0 F₀ x = 1 := by
      rcases mul_eq_zero.mp (show partialDeriv 0 F₀ x * (partialDeriv 0 F₀ x - 1) = 0 by linarith)
        with h | h
      · exact (ha_ne h).elim
      · linarith
    exact ⟨ha1, hb0, hd1, by linarith [hacrx.1]⟩
  have hdet_zero : ∀ x ∈ D₁, detF x = 0 → nsq x = 0 := by
    intro x hx hz
    rcases cr_or_anticr (hnorm_eq x hx) (horth x hx) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : detF x = nsq x := by simp only [detF, nsq, h1, h2]; ring
      linarith
    · have : detF x = -nsq x := by simp only [detF, nsq, h1, h2]; ring
      linarith
  have hnsq_01 : ∀ x ∈ D₁, nsq x = 0 ∨ nsq x = 1 := by
    intro x hx
    rcases lt_trichotomy (detF x) 0 with hn | hz | hp
    · right; rcases hdet_neg_vals x hx hn with ⟨ha, hb, _, _⟩; simp [nsq, ha, hb]
    · left; exact hdet_zero x hx hz
    · right; rcases hdet_pos_vals x hx hp with ⟨ha, hb, _, _⟩; simp [nsq, ha, hb]
  have hD1_conn : IsPreconnected D₁ := (convex_ball (0 : Plane) R₁).isPreconnected
  have h0_in : (0 : Plane) ∈ D₁ := Metric.mem_ball_self hR₁
  have hnsq_const : ∀ x ∈ D₁, nsq x = nsq 0 := by
    intro x hx
    rcases hnsq_01 0 h0_in with h00 | h01 <;> rcases hnsq_01 x hx with hx0 | hx1
    · rw [hx0, h00]
    · exfalso
      have hmem : (1 / 2 : ℝ) ∈ nsq '' D₁ :=
        hD1_conn.intermediate_value h0_in hx hnsq_cont (by rw [h00, hx1]; norm_num)
      rcases hmem with ⟨z, hz, hzval⟩
      rcases hnsq_01 z hz with h | h <;> linarith
    · exfalso
      have hmem : (1 / 2 : ℝ) ∈ nsq '' D₁ :=
        hD1_conn.intermediate_value hx h0_in hnsq_cont (by rw [hx0, h01]; norm_num)
      rcases hmem with ⟨z, hz, hzval⟩
      rcases hnsq_01 z hz with h | h <;> linarith
    · rw [hx1, h01]
  have hnsq_one : ∀ x ∈ D₁, nsq x = 1 := by
    rcases hnsq_01 0 h0_in with h00 | h01
    · exfalso
      have hF_const : ∀ x ∈ D₁, F x = F 0 := by
        intro x hx
        have hF0_eq : F₀ x = F₀ 0 := (convex_ball (0 : Plane) R₁).is_const_of_fderivWithin_eq_zero
          (fun y hy => ((hF0_at y hy).differentiableAt (by norm_num)).differentiableWithinAt)
          (fun y hy => by
            rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffOn y hy)
              ((hF0_at y hy).differentiableAt (by norm_num))]
            ext v
            have hny : nsq y = 0 := by rw [hnsq_const y hy, h00]
            have hp0 : partialDeriv 0 F₀ y = 0 := by
              nlinarith [sq_nonneg (partialDeriv 0 F₀ y), sq_nonneg (partialDeriv 1 F₀ y)]
            have hp1 : partialDeriv 1 F₀ y = 0 := by
              nlinarith [sq_nonneg (partialDeriv 0 F₀ y), sq_nonneg (partialDeriv 1 F₀ y)]
            conv_lhs => rw [plane_decomp v]
            simp only [map_add, map_smul, smul_eq_mul, ← partialDeriv_eq_fderiv, hp0, hp1]
            simp)
          hx h0_in
        have hF1_eq : F₁ x = F₁ 0 := (convex_ball (0 : Plane) R₁).is_const_of_fderivWithin_eq_zero
          (fun y hy => ((hF1_at y hy).differentiableAt (by norm_num)).differentiableWithinAt)
          (fun y hy => by
            rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffOn y hy)
              ((hF1_at y hy).differentiableAt (by norm_num))]
            ext v
            have hny : partialDeriv 0 F₁ y ^ 2 + partialDeriv 1 F₁ y ^ 2 = 0 := by
              rw [← hnorm_eq y hy]; exact (hnsq_const y hy).trans h00
            have hp0 : partialDeriv 0 F₁ y = 0 := by
              nlinarith [sq_nonneg (partialDeriv 0 F₁ y), sq_nonneg (partialDeriv 1 F₁ y)]
            have hp1 : partialDeriv 1 F₁ y = 0 := by
              nlinarith [sq_nonneg (partialDeriv 0 F₁ y), sq_nonneg (partialDeriv 1 F₁ y)]
            conv_lhs => rw [plane_decomp v]
            simp only [map_add, map_smul, smul_eq_mul, ← partialDeriv_eq_fderiv, hp0, hp1]
            simp)
          hx h0_in
        ext i; fin_cases i
        · exact hF0_eq
        · exact hF1_eq
      let x₁ : Plane := (R₁ / 2) • eVec 0
      have hx₁ : x₁ ∈ D₁ := by
        simp [D₁, x₁, Metric.mem_ball, norm_smul, Real.norm_of_nonneg (half_pos hR₁).le,
          norm_eVec]
        linarith
      have hfeq : f ⟨x₁, subset_closure hx₁⟩ = f ⟨0, subset_closure h0_in⟩ := by
        ext1
        have hfe := hF_const x₁ hx₁
        have hx₁c : x₁ ∈ closure D₁ := subset_closure hx₁
        have h0c : (0 : Plane) ∈ closure D₁ := subset_closure h0_in
        have h1 : F x₁ = (f ⟨x₁, hx₁c⟩ : Plane) := dif_pos hx₁c
        have h0 : F 0 = (f ⟨0, h0c⟩ : Plane) := dif_pos h0c
        exact h1.symm.trans (hfe.trans h0)
      have : x₁ 0 = 0 := congrArg (fun p : Plane => p 0) (congrArg Subtype.val (f.injective hfeq))
      simp [x₁, eVec] at this
      linarith
    · intro x hx; rw [hnsq_const x hx, h01]
  have hdet_pm : ∀ x ∈ D₁, detF x = 1 ∨ detF x = -1 := by
    intro x hx
    rcases lt_trichotomy (detF x) 0 with hn | hz | hp
    · right; rcases hdet_neg_vals x hx hn with ⟨ha, hb, hc, hd⟩; simp [detF, ha, hb, hc, hd]
    · exfalso; linarith [hdet_zero x hx hz, hnsq_one x hx]
    · left; rcases hdet_pos_vals x hx hp with ⟨ha, hb, hc, hd⟩; simp [detF, ha, hb, hc, hd]
  have hdet_const : ∀ x ∈ D₁, detF x = detF 0 := by
    intro x hx
    rcases hdet_pm 0 h0_in with h0p | h0n <;> rcases hdet_pm x hx with hxp | hxn
    · rw [hxp, h0p]
    · exfalso
      have h0mem : (0 : ℝ) ∈ Set.Icc (detF x) (detF 0) := by rw [hxn, h0p]; norm_num
      obtain ⟨z, hz, hz0⟩ := hD1_conn.intermediate_value hx h0_in hdet_cont h0mem
      rcases hdet_pm z hz with h | h <;> linarith
    · exfalso
      have h0mem : (0 : ℝ) ∈ Set.Icc (detF 0) (detF x) := by rw [h0n, hxp]; norm_num
      obtain ⟨z, hz, hz0⟩ := hD1_conn.intermediate_value h0_in hx hdet_cont h0mem
      rcases hdet_pm z hz with h | h <;> linarith
    · rw [hxn, h0n]
  have hderiv_const : ∀ (s : ℝ), (∀ x ∈ D₁,
      partialDeriv 0 F₀ x = 1 ∧ partialDeriv 1 F₀ x = 0 ∧
      partialDeriv 0 F₁ x = 0 ∧ partialDeriv 1 F₁ x = s) →
      ∀ x ∈ D₁, F₀ x - x 0 = F₀ 0 ∧ F₁ x - s * x 1 = F₁ 0 := by
    intro s hs x hx
    have h0eq : (fun y => F₀ y - y 0) x = (fun y => F₀ y - y 0) 0 :=
      (convex_ball (0 : Plane) R₁).is_const_of_fderivWithin_eq_zero
        (fun y hy => (((hF0_at y hy).differentiableAt (by norm_num)).sub
          (differentiableAt_coord 0 y)).differentiableWithinAt)
        (fun y hy => by
          change fderivWithin ℝ (fun w => F₀ w - w 0) (Metric.ball 0 R₁) y = 0
          have hd : DifferentiableAt ℝ (fun w => F₀ w - w 0) y :=
            ((hF0_at y hy).differentiableAt (by norm_num)).sub (differentiableAt_coord 0 y)
          rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffOn y hy) hd]
          ext v
          rcases hs y hy with ⟨ha, hb, _, _⟩
          have hp0 : partialDeriv 0 (fun w => F₀ w - w 0) y = 0 := by
            rw [partialDeriv_sub ((hF0_at y hy).differentiableAt (by norm_num))
              (differentiableAt_coord 0 y) 0, h0_pd 0]; simp [ha]
          have hp1 : partialDeriv 1 (fun w => F₀ w - w 0) y = 0 := by
            rw [partialDeriv_sub ((hF0_at y hy).differentiableAt (by norm_num))
              (differentiableAt_coord 0 y) 1, h0_pd 1]; simp [hb]
          conv_lhs => rw [plane_decomp v]
          simp only [map_add, map_smul, smul_eq_mul, zero_apply]
          change v 0 * partialDeriv 0 (fun w => F₀ w - w 0) y +
            v 1 * partialDeriv 1 (fun w => F₀ w - w 0) y = 0
          rw [hp0, hp1]; ring)
        hx h0_in
    have h1eq : (fun y => F₁ y - s * y 1) x = (fun y => F₁ y - s * y 1) 0 :=
      (convex_ball (0 : Plane) R₁).is_const_of_fderivWithin_eq_zero
        (fun y hy => (((hF1_at y hy).differentiableAt (by norm_num)).sub
          ((differentiableAt_coord 1 y).const_mul s)).differentiableWithinAt)
        (fun y hy => by
          have hd_c : DifferentiableAt ℝ (fun w => s * w 1) y :=
            (differentiableAt_coord 1 y).const_mul s
          change fderivWithin ℝ (fun w => F₁ w - s * w 1) (Metric.ball 0 R₁) y = 0
          have hd_sub : DifferentiableAt ℝ (fun w => F₁ w - s * w 1) y :=
            ((hF1_at y hy).differentiableAt (by norm_num)).sub hd_c
          rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffOn y hy) hd_sub]
          ext v
          rcases hs y hy with ⟨_, _, hc, hd⟩
          have hp0 : partialDeriv 0 (fun w => F₁ w - s * w 1) y = 0 := by
            rw [partialDeriv_sub ((hF1_at y hy).differentiableAt (by norm_num)) hd_c 0,
              partialDeriv_const_mul s (differentiableAt_coord 1 y) 0, h1_pd 0]
            simp [hc]
          have hp1 : partialDeriv 1 (fun w => F₁ w - s * w 1) y = 0 := by
            rw [partialDeriv_sub ((hF1_at y hy).differentiableAt (by norm_num)) hd_c 1,
              partialDeriv_const_mul s (differentiableAt_coord 1 y) 1, h1_pd 1]
            simp [hd]
          conv_lhs => rw [plane_decomp v]
          simp only [map_add, map_smul, smul_eq_mul, zero_apply]
          change v 0 * partialDeriv 0 (fun w => F₁ w - s * w 1) y +
            v 1 * partialDeriv 1 (fun w => F₁ w - s * w 1) y = 0
          rw [hp0, hp1]; ring)
        hx h0_in
    simpa using And.intro h0eq h1eq
  intro x hx y hy
  have hsq_eq : ‖F x - F y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [plane_sq_norm, plane_sq_norm]
    simp only [PiLp.sub_apply]
    rcases hdet_pm 0 h0_in with h0p | h0n
    · have hs := fun z hz => hdet_pos_vals z hz (by rw [hdet_const z hz, h0p]; norm_num)
      have hx' := hderiv_const 1 hs x hx
      have hy' := hderiv_const 1 hs y hy
      change (F₀ x - F₀ y) ^ 2 + (F₁ x - F₁ y) ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2
      have hdx : F₀ x - F₀ y = x 0 - y 0 := by linarith [hx'.1, hy'.1]
      have hdy : F₁ x - F₁ y = x 1 - y 1 := by linarith [hx'.2, hy'.2]
      rw [hdx, hdy]
    · have hs := fun z hz => hdet_neg_vals z hz (by rw [hdet_const z hz, h0n]; norm_num)
      have hx' := hderiv_const (-1) hs x hx
      have hy' := hderiv_const (-1) hs y hy
      change (F₀ x - F₀ y) ^ 2 + (F₁ x - F₁ y) ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2
      have hdx : F₀ x - F₀ y = x 0 - y 0 := by linarith [hx'.1, hy'.1]
      have hdy : F₁ x - F₁ y = -(x 1 - y 1) := by linarith [hx'.2, hy'.2]
      rw [hdx, hdy]; ring
  nlinarith [norm_nonneg (F x - F y), norm_nonneg (x - y),
    sq_nonneg (‖F x - F y‖ - ‖x - y‖)]

/-! ### Section 6: Final contradiction between `ball 0 1` and `ball 0 2` -/

theorem no_map_ball1_ball2 :
    ¬ (∃ f : closure (Metric.ball (0 : Plane) 1) ≃ₜ closure (Metric.ball (0 : Plane) 2),
        PreservesEllipticMeasure (Metric.ball 0 1) (Metric.ball 0 2)
          (ellipticMeas 1) (ellipticMeas 2) f) := by
  rintro ⟨f, hf⟩
  have hiso := rigidity_isometry_on_ball zero_lt_one
    (isEllipticMeasure_ball zero_lt_one) (isEllipticMeasure_ball (by norm_num)) f hf
  let y₁ : Plane := (-3 / 2 : ℝ) • eVec 0
  let y₂ : Plane := (3 / 2 : ℝ) • eVec 0
  have hy₁ : y₁ ∈ Metric.ball (0 : Plane) 2 := by
    simp only [y₁, Metric.mem_ball, dist_zero_right, norm_smul, norm_eVec, mul_one,
      Real.norm_eq_abs]
    norm_num
  have hy₂ : y₂ ∈ Metric.ball (0 : Plane) 2 := by
    simp only [y₂, Metric.mem_ball, dist_zero_right, norm_smul, norm_eVec, mul_one,
      Real.norm_eq_abs]
    norm_num
  let p₁ := f.symm ⟨y₁, subset_closure hy₁⟩
  let p₂ := f.symm ⟨y₂, subset_closure hy₂⟩
  have hp₁ : (p₁ : Plane) ∈ Metric.ball (0 : Plane) 1 := (hf.1 p₁).mpr (by simpa [p₁] using hy₁)
  have hp₂ : (p₂ : Plane) ∈ Metric.ball (0 : Plane) 1 := (hf.1 p₂).mpr (by simpa [p₂] using hy₂)
  have hFp₁ : extendHomeo f p₁ = y₁ := by simp [extendHomeo, p₁.2, p₁]
  have hFp₂ : extendHomeo f p₂ = y₂ := by simp [extendHomeo, p₂.2, p₂]
  have hdist_eq : ‖y₂ - y₁‖ = ‖(p₂ : Plane) - (p₁ : Plane)‖ := by
    rw [← hFp₁, ← hFp₂]; exact hiso p₂ hp₂ p₁ hp₁
  have hdist_y : ‖y₂ - y₁‖ = 3 := by
    have : y₂ - y₁ = (3 : ℝ) • eVec 0 := by simp [y₁, y₂, ← sub_smul]; norm_num
    rw [this, norm_smul, norm_eVec, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hdist_p : ‖(p₂ : Plane) - (p₁ : Plane)‖ < 2 := by
    have h1 : ‖(p₁ : Plane)‖ < 1 := by simpa [Metric.mem_ball] using hp₁
    have h2 : ‖(p₂ : Plane)‖ < 1 := by simpa [Metric.mem_ball] using hp₂
    have htr := norm_sub_le (p₂ : Plane) (p₁ : Plane)
    linarith
  linarith

end Mo66706

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_66706.main) := by
  intro h
  exact Mo66706.no_map_ball1_ball2
    (h Mo66706.alpha0 (Metric.ball 0 1) (Metric.ball 0 2)
      (Mo66706.isBoundedJordanDomain_ball zero_lt_one)
      (Mo66706.isBoundedJordanDomain_ball (by norm_num))
      (Mo66706.ellipticMeas 1) (Mo66706.ellipticMeas 2)
      (Mo66706.isEllipticMeasure_ball zero_lt_one)
      (Mo66706.isEllipticMeasure_ball (by norm_num)))
