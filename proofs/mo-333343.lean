import OMAStatements.S_mo_333343
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proof of MO 333343: constant-angle totally geodesic foliations on `M × ℝ`

We prove `OMA.S_mo_333343.main` in two parts:

1. **Existence (`hasConstantAngleMetricFamily_of_collared`):**
   For any orientable collared smooth Riemannian surface with boundary `S` of collar width
   `ε > 0`, pick a smooth radial 1D bump `η` equal to `1` on `[-1/4, 1/4]` and `0` outside
   `(-3/4, 3/4)` with `|η'| ≤ K`, and set `c_0 = ε / (4π(K + 1))`. With
   `s_θ(t) = -c_0 arctan(t cos θ / c_0)`, `λ_θ(t) = (1 + (t cos θ / c_0)^2)^{-1}`,
   `s'_θ(t) = -λ_θ(t) cos θ`, `τ'_θ(t) = λ_θ(t) sin θ`, and `σ(s, r) = r + s η(r / ε)`,
   we define `gC` on collar charts as the pullback of `a_α(p, r') dp^2 + dr'^2 + dτ^2` along
   `(p, r, t) ↦ (p, σ(s_θ(t), r), τ_θ(t))`, and `gI = G_γ(u) + (τ'_θ(t))^2 dt^2` on interior
   charts. The family is jointly `C^∞` in `(θ, x, t)`, symmetric, positive definite, compatible
   across all collar/interior transitions, has totally geodesic slices `M_t`, meets `∂M × ℝ` at
   exact constant angle `θ`, and reduces to the product metric `g + dt^2` at `θ = π / 2`.

2. **Obstruction (`noTInvariantDiskMetric_proof`):**
   For any smooth `t`-independent symmetric positive-definite `3 × 3` metric `G(x)` on an open
   neighborhood `U` of the closed unit disk `D^2`, splitting `G` into blocks `H` (`2 × 2` SPD),
   `b` (`ℝ^2`), and `c` (`ℝ`) with drift `V = H^{-1} b`, the totally geodesic slice equation along
   `n = (-V_0, -V_1, 1)` yields the Killing equation `ℒ_V H = 0`. Taking the `H^{-1}`-trace and
   multiplying by `√(det H) / 2` gives `div(√(det H) V) = 0` on `D^2`. Differentiating the polar
   flux `I(r) = ∫_0^{2π} r (F_0 cos φ + F_1 sin φ) dφ` yields `I'(r) = 0` via 1D integration by
   parts, so `I(1) = I(0) = 0`. Since the constant contact angle `θ` forces `x · F(x)` on `S^1`
   to share the strict constant sign of `-cos θ`, we conclude `cos θ = 0`, hence `θ = π / 2`.
-/

namespace OMA.S_mo_333343.Proof

open Filter MeasureTheory Real Topology

/-! ### General partial-derivative and coordinate helpers -/

private lemma vec3_eval (a b c : ℝ) :
    (![a, b, c] : Fin 3 → ℝ) 0 = a ∧
    (![a, b, c] : Fin 3 → ℝ) 1 = b ∧
    (![a, b, c] : Fin 3 → ℝ) 2 = c :=
  ⟨rfl, rfl, rfl⟩

private lemma hasDerivAt_pi_fin {k : ℕ} {f : ℝ → Fin k → ℝ} {f' : Fin k → ℝ} {t : ℝ}
    (hf : ∀ i : Fin k, HasDerivAt (fun s => f s i) (f' i) t) :
    HasDerivAt f f' t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt f
      (ContinuousLinearMap.pi fun i : Fin k =>
        ContinuousLinearMap.toSpanSingleton ℝ (f' i)) t :=
    hasFDerivAt_pi.mpr fun i => (hf i).hasFDerivAt
  have heq : ContinuousLinearMap.pi (fun i : Fin k =>
      ContinuousLinearMap.toSpanSingleton ℝ (f' i)) =
      ContinuousLinearMap.toSpanSingleton ℝ f' := by
    ext i; simp
  rwa [heq] at hpi

private lemma diffAt_coord {k : ℕ} (i : Fin k) (x : Fin k → ℝ) :
    DifferentiableAt ℝ (fun u : Fin k → ℝ => u i) x :=
  (contDiff_apply (n := (⊤ : ℕ∞)) ℝ ℝ i).differentiable (by simp) x

private lemma pderiv_eq_deriv_update {k : ℕ} {f : (Fin k → ℝ) → ℝ} {i : Fin k} {x : Fin k → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    pderiv f i x = deriv (fun s : ℝ => f (Function.update x i s)) (x i) := by
  have hupd : HasDerivAt (fun s : ℝ => Function.update x i s) (Pi.single i (1 : ℝ)) (x i) := by
    refine hasDerivAt_pi_fin fun j => ?_
    by_cases hij : j = i
    · subst hij
      have h1 : (fun s : ℝ => Function.update x j s j) = id := by ext s; simp
      rw [h1, Pi.single_eq_same]
      exact hasDerivAt_id (x j)
    · have h1 : (fun s : ℝ => Function.update x i s j) = fun _ => x j := by
        ext s; exact Function.update_of_ne hij s x
      rw [h1, Pi.single_eq_of_ne hij]
      exact hasDerivAt_const (x i) (x j)
  have hx : Function.update x i (x i) = x := Function.update_eq_self i x
  have h0 : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [hx]; exact hf.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => f (Function.update x i s))
      (fderiv ℝ f x (Pi.single i 1)) (x i) :=
    h0.comp_hasDerivAt (x i) hupd
  exact hcomp.deriv.symm

private lemma pderiv_of_hasDerivAt {k : ℕ} {f : (Fin k → ℝ) → ℝ} {i : Fin k} {x : Fin k → ℝ}
    {d : ℝ} (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun s : ℝ => f (Function.update x i s)) d (x i)) :
    pderiv f i x = d := by
  rw [pderiv_eq_deriv_update hf, hd.deriv]

private lemma pderiv_const {k : ℕ} (c : ℝ) (i : Fin k) (x : Fin k → ℝ) :
    pderiv (fun _ => c) i x = 0 := by
  simp [pderiv]

private lemma pderiv_add {k : ℕ} {f g : (Fin k → ℝ) → ℝ} {i : Fin k} {x : Fin k → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv (fun y => f y + g y) i x = pderiv f i x + pderiv g i x := by
  unfold pderiv
  rw [fderiv_fun_add hf hg]; rfl

private lemma pderiv_sub {k : ℕ} {f g : (Fin k → ℝ) → ℝ} {i : Fin k} {x : Fin k → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv (fun y => f y - g y) i x = pderiv f i x - pderiv g i x := by
  unfold pderiv
  rw [fderiv_fun_sub hf hg]; rfl

private lemma pderiv_mul {k : ℕ} {f g : (Fin k → ℝ) → ℝ} {i : Fin k} {x : Fin k → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv (fun y => f y * g y) i x = pderiv f i x * g x + f x * pderiv g i x := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change (fderiv ℝ (f * g) x) (Pi.single i 1) = _
  rw [h]
  change f x * pderiv g i x + g x * pderiv f i x = pderiv f i x * g x + f x * pderiv g i x
  ring

private lemma pderiv_congr_of_eventuallyEq {k : ℕ} {f g : (Fin k → ℝ) → ℝ} {i : Fin k}
    {x : Fin k → ℝ} (h : f =ᶠ[𝓝 x] g) : pderiv f i x = pderiv g i x := by
  unfold pderiv
  rw [h.fderiv_eq]

private lemma pderiv_comp_proj2 {f : (Fin 2 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f (proj2 x)) :
    (∀ i : Fin 2, pderiv (fun y : Fin 3 → ℝ => f (proj2 y)) i.castSucc x =
      pderiv f i (proj2 x)) ∧
    pderiv (fun y : Fin 3 → ℝ => f (proj2 y)) 2 x = 0 := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun j : Fin 2 => ContinuousLinearMap.proj j.castSucc
  have hL : (L : (Fin 3 → ℝ) → (Fin 2 → ℝ)) = proj2 := by
    ext y j; rfl
  have hcomp : HasFDerivAt (fun y : Fin 3 → ℝ => f (proj2 y))
      ((fderiv ℝ f (proj2 x)).comp L) x := by
    rw [← hL]
    exact hf.hasFDerivAt.comp x L.hasFDerivAt
  constructor
  · intro i
    unfold pderiv
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    congr 1
    ext j
    fin_cases i <;> fin_cases j <;> simp [L]
  · unfold pderiv
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have h0 : L (Pi.single 2 (1 : ℝ)) = 0 := by
      ext j
      fin_cases j <;> simp [L]
    rw [h0, map_zero]

private lemma proj2_eq_vec (y : Fin 3 → ℝ) : proj2 y = ![y 0, y 1] := by
  ext j
  fin_cases j <;> rfl

private lemma contDiff_proj2 : ContDiff ℝ (⊤ : ℕ∞) proj2 :=
  contDiff_pi.mpr fun j => contDiff_apply ℝ ℝ j.castSucc

private lemma contDiff_vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : E => ![f x, g x]) := by
  refine contDiff_pi.mpr fun j => ?_
  fin_cases j
  · exact hf
  · exact hg

private lemma jacobian_liftMap3 {φ : (Fin 2 → ℝ) → Fin 2 → ℝ} {y : Fin 3 → ℝ}
    (hφ : DifferentiableAt ℝ φ (proj2 y)) :
    jacobian (liftMap3 φ) y = blockDiag3 (jacobian φ (proj2 y)) 1 := by
  have h0 : DifferentiableAt ℝ (fun u => φ u 0) (proj2 y) :=
    (differentiableAt_pi.mp hφ) 0
  have h1 : DifferentiableAt ℝ (fun u => φ u 1) (proj2 y) :=
    (differentiableAt_pi.mp hφ) 1
  have hp0 := pderiv_comp_proj2 h0
  have hp1 := pderiv_comp_proj2 h1
  ext a i
  fin_cases a <;> fin_cases i
  · exact hp0.1 0
  · exact hp0.1 1
  · exact hp0.2
  · exact hp1.1 0
  · exact hp1.1 1
  · exact hp1.2
  · refine pderiv_of_hasDerivAt (diffAt_coord (2 : Fin 3) y) ?_
    change HasDerivAt (fun _ : ℝ => y 2) 0 (y 0)
    exact hasDerivAt_const (y 0) (y 2)
  · refine pderiv_of_hasDerivAt (diffAt_coord (2 : Fin 3) y) ?_
    change HasDerivAt (fun _ : ℝ => y 2) 0 (y 1)
    exact hasDerivAt_const (y 1) (y 2)
  · refine pderiv_of_hasDerivAt (diffAt_coord (2 : Fin 3) y) ?_
    change HasDerivAt (fun s : ℝ => s) 1 (y 2)
    exact hasDerivAt_id (y 2)

private lemma blockDiag3_eval (H : Fin 2 → Fin 2 → ℝ) (c : ℝ) :
    blockDiag3 H c 0 0 = H 0 0 ∧ blockDiag3 H c 0 1 = H 0 1 ∧ blockDiag3 H c 0 2 = 0 ∧
    blockDiag3 H c 1 0 = H 1 0 ∧ blockDiag3 H c 1 1 = H 1 1 ∧ blockDiag3 H c 1 2 = 0 ∧
    blockDiag3 H c 2 0 = 0 ∧ blockDiag3 H c 2 1 = 0 ∧ blockDiag3 H c 2 2 = c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma diag2_eval (a b : ℝ) :
    diag2 a b 0 0 = a ∧ diag2 a b 0 1 = 0 ∧ diag2 a b 1 0 = 0 ∧ diag2 a b 1 1 = b :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma metricPullback_blockDiag3 (J2 H : Fin 2 → Fin 2 → ℝ) (c : ℝ) :
    metricPullback (blockDiag3 J2 1) (blockDiag3 H c) =
      blockDiag3 (metricPullback J2 H) c := by
  have hJ := blockDiag3_eval J2 1
  have hH := blockDiag3_eval H c
  have hR := blockDiag3_eval (metricPullback J2 H) c
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hR, metricPullback,
      Fin.sum_univ_three, Fin.sum_univ_two, hJ, hH,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]

/-! ### Part 1: Explicit smooth constant-angle family `g_θ` on `S × ℝ` -/

/-- Smooth 1D collar bump: `eta u = 1` for `|u| ≤ 1/4`, `eta u = 0` for `|u| ≥ 3/4`. -/
private noncomputable def eta (u : ℝ) : ℝ :=
  1 - Real.smoothTransition (4 * u ^ 2 - 1 / 2)

private lemma contDiff_eta : ContDiff ℝ (⊤ : ℕ∞) eta := by
  unfold eta
  refine contDiff_const.sub ?_
  exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const)

private lemma contDiff_deriv_eta : ContDiff ℝ (⊤ : ℕ∞) (deriv eta) :=
  contDiffOn_univ.mp (contDiff_eta.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))

private lemma eta_nonneg (u : ℝ) : 0 ≤ eta u := by
  simp only [eta, sub_nonneg]
  exact Real.smoothTransition.le_one _

private lemma eta_le_one (u : ℝ) : eta u ≤ 1 := by
  simp only [eta, sub_le_self_iff]
  exact Real.smoothTransition.nonneg _

private lemma eta_eq_one_of_abs_le {u : ℝ} (hu : |u| ≤ 1 / 4) : eta u = 1 := by
  have hsq : u ^ 2 ≤ 1 / 16 := by
    rw [← sq_abs u]
    nlinarith [abs_nonneg u]
  simp only [eta, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * u ^ 2 - 1 / 2 ≤ 0),
    sub_zero]

private lemma eta_eq_zero_of_abs_ge {u : ℝ} (hu : 3 / 4 ≤ |u|) : eta u = 0 := by
  have hsq : 9 / 16 ≤ u ^ 2 := by
    rw [← sq_abs u]
    nlinarith [abs_nonneg u]
  simp only [eta, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * u ^ 2 - 1 / 2),
    sub_self]

private lemma eta_zero : eta 0 = 1 :=
  eta_eq_one_of_abs_le (by norm_num)

private lemma deriv_eta_zero : deriv eta 0 = 0 := by
  have hev : eta =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Set.Ioo (-1 / 4) (1 / 4), isOpen_Ioo.mem_nhds (by norm_num), fun u hu => ?_⟩
    exact eta_eq_one_of_abs_le (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  rw [hev.deriv_eq]
  simp

private lemma deriv_eta_eq_zero_of_abs_gt {u : ℝ} (hu : 3 / 4 < |u|) : deriv eta u = 0 := by
  have hev : eta =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨{v : ℝ | 3 / 4 < |v|}, (isOpen_lt continuous_const continuous_abs).mem_nhds hu,
      fun v hv => eta_eq_zero_of_abs_ge (le_of_lt hv)⟩
  rw [hev.deriv_eq]
  simp

private lemma exists_deriv_eta_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, |deriv eta u| ≤ K := by
  have hcont : Continuous (fun u => |deriv eta u|) :=
    contDiff_deriv_eta.continuous.abs
  have hsupp : HasCompactSupport (fun u => |deriv eta u|) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro u hu
    simp only [Function.mem_support, ne_eq, abs_eq_zero] at hu
    by_contra hmem
    simp only [Set.mem_Icc, not_and_or, not_le] at hmem
    have habs : 3 / 4 < |u| := by
      rcases hmem with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact hu (deriv_eta_eq_zero_of_abs_gt habs)
  obtain ⟨u0, hu0⟩ := hcont.exists_forall_ge_of_hasCompactSupport hsupp
  exact ⟨|deriv eta u0|, abs_nonneg _, hu0⟩

/-- Scale parameter `c_0 = eps / (4 π (K + 1))` ensuring `|s_θ(t)| < eps / (8 (K + 1))`. -/
private noncomputable def scaleC0 (eps K : ℝ) : ℝ :=
  eps / (4 * Real.pi * (K + 1))

private lemma scaleC0_pos {eps K : ℝ} (he : 0 < eps) (hK : 0 ≤ K) :
    0 < scaleC0 eps K := by
  unfold scaleC0
  have hp := Real.pi_pos
  positivity

/-- Smooth bounded shift function `s_θ(t) = -c_0 arctan(t cos θ / c_0)`. -/
private noncomputable def shiftS (c0 θ t : ℝ) : ℝ :=
  -c0 * Real.arctan (t * Real.cos θ / c0)

/-- Positive Lorentzian factor `λ_θ(t) = (1 + (t cos θ / c_0)^2)^{-1}`. -/
private noncomputable def dampL (c0 θ t : ℝ) : ℝ :=
  (1 + (t * Real.cos θ / c0) ^ 2)⁻¹

/-- Derivative `∂_t s_θ(t) = -λ_θ(t) cos θ`. -/
private noncomputable def shiftSDeriv (c0 θ t : ℝ) : ℝ :=
  -dampL c0 θ t * Real.cos θ

/-- Derivative `τ'_θ(t) = λ_θ(t) sin θ` (strictly positive on `θ ∈ (0, π)`). -/
private noncomputable def tauDeriv (c0 θ t : ℝ) : ℝ :=
  dampL c0 θ t * Real.sin θ

private lemma dampL_pos (c0 θ t : ℝ) : 0 < dampL c0 θ t := by
  unfold dampL
  positivity

private lemma tauDeriv_pos {c0 θ t : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < tauDeriv c0 θ t :=
  mul_pos (dampL_pos c0 θ t) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)

private lemma hasDerivAt_shiftS {c0 : ℝ} (hc : 0 < c0) (θ t : ℝ) :
    HasDerivAt (shiftS c0 θ) (shiftSDeriv c0 θ t) t := by
  have harg : HasDerivAt (fun u : ℝ => u * Real.cos θ / c0) (Real.cos θ / c0) t := by
    simpa using ((hasDerivAt_id t).mul_const (Real.cos θ)).div_const c0
  have hat0 := (Real.hasDerivAt_arctan' (t * Real.cos θ / c0)).comp t harg
  have hmul := hat0.const_mul (-c0)
  have heq : -c0 * ((1 + (t * Real.cos θ / c0) ^ 2)⁻¹ * (Real.cos θ / c0)) =
      shiftSDeriv c0 θ t := by
    unfold shiftSDeriv dampL
    field_simp [hc.ne']
  rw [heq] at hmul
  exact hmul

private lemma abs_shiftS_lt {eps K : ℝ} (he : 0 < eps) (hK : 0 ≤ K) (θ t : ℝ) :
    |shiftS (scaleC0 eps K) θ t| < eps / (8 * (K + 1)) := by
  let c0 := scaleC0 eps K
  have hc : 0 < c0 := scaleC0_pos he hK
  have hat : |Real.arctan (t * Real.cos θ / c0)| < Real.pi / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  unfold shiftS
  rw [abs_mul, abs_neg, abs_of_pos hc]
  calc
    c0 * |Real.arctan (t * Real.cos θ / c0)| < c0 * (Real.pi / 2) :=
      mul_lt_mul_of_pos_left hat hc
    _ = eps / (8 * (K + 1)) := by
      dsimp [c0, scaleC0]
      have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hK1 : K + 1 ≠ 0 := by linarith
      field_simp [hp, hK1]
      ring

private lemma shiftS_pi_div_two (c0 t : ℝ) : shiftS c0 (Real.pi / 2) t = 0 := by
  simp [shiftS, Real.cos_pi_div_two]

private lemma dampL_pi_div_two (c0 t : ℝ) : dampL c0 (Real.pi / 2) t = 1 := by
  simp [dampL, Real.cos_pi_div_two]

private lemma shiftSDeriv_pi_div_two (c0 t : ℝ) : shiftSDeriv c0 (Real.pi / 2) t = 0 := by
  simp [shiftSDeriv, Real.cos_pi_div_two]

private lemma tauDeriv_pi_div_two (c0 t : ℝ) : tauDeriv c0 (Real.pi / 2) t = 1 := by
  simp [tauDeriv, dampL_pi_div_two, Real.sin_pi_div_two]

/-- Collar displacement map `σ(s, r) = r + s η(r / ε)`. -/
private noncomputable def sigma (eps c0 θ r t : ℝ) : ℝ :=
  r + shiftS c0 θ t * eta (r / eps)

/-- Partial derivative `σ_r = 1 + (s / ε) η'(r / ε)`. -/
private noncomputable def sigmaR (eps c0 θ r t : ℝ) : ℝ :=
  1 + shiftS c0 θ t * (deriv eta (r / eps) / eps)

/-- Partial derivative `σ_t = s'_θ(t) η(r / ε)`. -/
private noncomputable def sigmaT (eps c0 θ r t : ℝ) : ℝ :=
  shiftSDeriv c0 θ t * eta (r / eps)

private lemma abs_sigma_lt {eps K : ℝ} (he : 0 < eps) (hK : 0 ≤ K)
    (θ t : ℝ) {r : ℝ} (hr : |r| < eps) :
    |sigma eps (scaleC0 eps K) θ r t| < eps := by
  unfold sigma
  by_cases hbig : 3 * eps / 4 ≤ |r|
  · have hu : 3 / 4 ≤ |r / eps| := by
      rw [abs_div, abs_of_pos he, le_div_iff₀ he]
      linarith
    rw [eta_eq_zero_of_abs_ge hu, mul_zero, add_zero]
    exact hr
  · push Not at hbig
    have hs : |shiftS (scaleC0 eps K) θ t| < eps / (8 * (K + 1)) :=
      abs_shiftS_lt he hK θ t
    have hs4 : |shiftS (scaleC0 eps K) θ t| < eps / 4 := by
      have : eps / (8 * (K + 1)) ≤ eps / 4 := by
        apply div_le_div_of_nonneg_left he.le (by norm_num)
        linarith
      linarith
    have heta : |eta (r / eps)| ≤ 1 := by
      rw [abs_of_nonneg (eta_nonneg _)]
      exact eta_le_one _
    calc
      |r + shiftS (scaleC0 eps K) θ t * eta (r / eps)|
          ≤ |r| + |shiftS (scaleC0 eps K) θ t * eta (r / eps)| := abs_add_le _ _
      _ = |r| + |shiftS (scaleC0 eps K) θ t| * |eta (r / eps)| := by rw [abs_mul]
      _ ≤ |r| + |shiftS (scaleC0 eps K) θ t| * 1 := by gcongr
      _ = |r| + |shiftS (scaleC0 eps K) θ t| := by rw [mul_one]
      _ < 3 * eps / 4 + eps / 4 := by linarith
      _ = eps := by ring

private lemma sigmaR_pos {eps K : ℝ} (he : 0 < eps) (hK : 0 ≤ K)
    (hKb : ∀ u, |deriv eta u| ≤ K) (θ r t : ℝ) :
    0 < sigmaR eps (scaleC0 eps K) θ r t := by
  unfold sigmaR
  have hs : |shiftS (scaleC0 eps K) θ t| < eps / (8 * (K + 1)) :=
    abs_shiftS_lt he hK θ t
  have hde : |deriv eta (r / eps)| ≤ K := hKb (r / eps)
  have hprod : |shiftS (scaleC0 eps K) θ t * (deriv eta (r / eps) / eps)| < 1 / 2 := by
    rw [abs_mul, abs_div, abs_of_pos he]
    calc
      |shiftS (scaleC0 eps K) θ t| * (|deriv eta (r / eps)| / eps)
          ≤ (eps / (8 * (K + 1))) * (K / eps) := by gcongr
      _ = K / (8 * (K + 1)) := by
            field_simp [he.ne', show K + 1 ≠ 0 by linarith]
      _ < 1 / 2 := by
            rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
            linarith
  linarith [(abs_lt.mp hprod).1]

private lemma hasDerivAt_eta_div {eps : ℝ} (he : 0 < eps) (r : ℝ) :
    HasDerivAt (fun u => eta (u / eps)) (deriv eta (r / eps) / eps) r := by
  have hdiv : HasDerivAt (fun u : ℝ => u / eps) (1 / eps) r :=
    (hasDerivAt_id r).div_const eps
  have h0 := ((contDiff_eta.differentiable (by simp) (r / eps)).hasDerivAt).comp r hdiv
  have heq : deriv eta (r / eps) * (1 / eps) = deriv eta (r / eps) / eps := by
    field_simp [he.ne']
  rw [heq] at h0
  exact h0

private lemma hasDerivAt_deriv_eta_div {eps : ℝ} (he : 0 < eps) (r : ℝ) :
    HasDerivAt (fun u => deriv eta (u / eps)) (deriv (deriv eta) (r / eps) / eps) r := by
  have hdiv : HasDerivAt (fun u : ℝ => u / eps) (1 / eps) r :=
    (hasDerivAt_id r).div_const eps
  have h0 := ((contDiff_deriv_eta.differentiable (by simp) (r / eps)).hasDerivAt).comp r hdiv
  have heq : deriv (deriv eta) (r / eps) * (1 / eps) = deriv (deriv eta) (r / eps) / eps := by
    field_simp [he.ne']
  rw [heq] at h0
  exact h0

private lemma hasDerivAt_sigma_r {eps : ℝ} (he : 0 < eps) (c0 θ r t : ℝ) :
    HasDerivAt (fun u => sigma eps c0 θ u t) (sigmaR eps c0 θ r t) r :=
  (hasDerivAt_id r).add ((hasDerivAt_eta_div he r).const_mul (shiftS c0 θ t))

private lemma hasDerivAt_sigma_t {eps c0 : ℝ} (hc : 0 < c0) (θ r t : ℝ) :
    HasDerivAt (fun u => sigma eps c0 θ r u) (sigmaT eps c0 θ r t) t :=
  ((hasDerivAt_shiftS hc θ t).mul_const (eta (r / eps))).const_add r

private lemma hasDerivAt_sigmaR_t {eps c0 : ℝ} (hc : 0 < c0) (θ r t : ℝ) :
    HasDerivAt (fun u => sigmaR eps c0 θ r u)
      (shiftSDeriv c0 θ t * (deriv eta (r / eps) / eps)) t :=
  ((hasDerivAt_shiftS hc θ t).mul_const (deriv eta (r / eps) / eps)).const_add 1

private lemma hasDerivAt_sigmaT_r {eps : ℝ} (he : 0 < eps) (c0 θ r t : ℝ) :
    HasDerivAt (fun u => sigmaT eps c0 θ u t)
      (shiftSDeriv c0 θ t * (deriv eta (r / eps) / eps)) r :=
  (hasDerivAt_eta_div he r).const_mul (shiftSDeriv c0 θ t)

private lemma hasDerivAt_sigmaR_r {eps : ℝ} (he : 0 < eps) (c0 θ r t : ℝ) :
    HasDerivAt (fun u => sigmaR eps c0 θ u t)
      (shiftS c0 θ t * (deriv (deriv eta) (r / eps) / eps ^ 2)) r := by
  have h0 := (((hasDerivAt_deriv_eta_div he r).div_const eps).const_mul
    (shiftS c0 θ t)).const_add 1
  have heq : deriv (deriv eta) (r / eps) / eps / eps =
      deriv (deriv eta) (r / eps) / eps ^ 2 := by
    field_simp [he.ne']
  rw [heq] at h0
  exact h0

private lemma contDiff_shiftS_pair (c0 : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 3 → ℝ) => shiftS c0 p.1 (p.2 2)) := by
  unfold shiftS
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 3 → ℝ) => p.2 2) :=
    (contDiff_apply ℝ ℝ 2).comp contDiff_snd
  have harg := (ht.mul (Real.contDiff_cos.comp contDiff_fst)).div_const c0
  exact contDiff_const.mul (Real.contDiff_arctan.comp harg)

private lemma contDiff_dampL_pair (c0 : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 3 → ℝ) => dampL c0 p.1 (p.2 2)) := by
  unfold dampL
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 3 → ℝ) => p.2 2) :=
    (contDiff_apply ℝ ℝ 2).comp contDiff_snd
  have hden : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 3 → ℝ) => 1 + (p.2 2 * Real.cos p.1 / c0) ^ 2) :=
    contDiff_const.add
      (((ht.mul (Real.contDiff_cos.comp contDiff_fst)).div_const c0).pow 2)
  exact hden.inv (fun p => by positivity)

private lemma contDiff_shiftSDeriv_pair (c0 : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 3 → ℝ) => shiftSDeriv c0 p.1 (p.2 2)) :=
  (contDiff_dampL_pair c0).neg.mul (Real.contDiff_cos.comp contDiff_fst)

private lemma contDiff_tauDeriv_pair (c0 : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 3 → ℝ) => tauDeriv c0 p.1 (p.2 2)) :=
  (contDiff_dampL_pair c0).mul (Real.contDiff_sin.comp contDiff_fst)

private lemma contDiff_sigma_pair (eps c0 : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 3 → ℝ) => sigma eps c0 p.1 (p.2 1) (p.2 2)) := by
  unfold sigma
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 3 → ℝ) => p.2 1) :=
    (contDiff_apply ℝ ℝ 1).comp contDiff_snd
  exact hr.add ((contDiff_shiftS_pair c0).mul (contDiff_eta.comp (hr.div_const eps)))

private lemma contDiff_sigmaR_pair (eps c0 : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 3 → ℝ) => sigmaR eps c0 p.1 (p.2 1) (p.2 2)) := by
  unfold sigmaR
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 3 → ℝ) => p.2 1) :=
    (contDiff_apply ℝ ℝ 1).comp contDiff_snd
  have hd := (contDiff_deriv_eta.comp (hr.div_const eps)).div_const eps
  exact contDiff_const.add ((contDiff_shiftS_pair c0).mul hd)

private lemma contDiff_sigmaT_pair (eps c0 : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 3 → ℝ) => sigmaT eps c0 p.1 (p.2 1) (p.2 2)) := by
  unfold sigmaT
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 3 → ℝ) => p.2 1) :=
    (contDiff_apply ℝ ℝ 1).comp contDiff_snd
  exact (contDiff_shiftSDeriv_pair c0).mul (contDiff_eta.comp (hr.div_const eps))

/-- Explicit collar metric `gC` for a collared surface `S`. -/
private noncomputable def collarMetric (S : CollaredRiemannianSurface) (c0 : ℝ)
    (α : S.CIdx) (θ : ℝ) (y : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => S.collarA α ![y 0, sigma S.eps c0 θ (y 1) (y 2)]
    | ⟨1, _⟩, ⟨1, _⟩ => (sigmaR S.eps c0 θ (y 1) (y 2)) ^ 2
    | ⟨1, _⟩, ⟨2, _⟩ => sigmaR S.eps c0 θ (y 1) (y 2) * sigmaT S.eps c0 θ (y 1) (y 2)
    | ⟨2, _⟩, ⟨1, _⟩ => sigmaR S.eps c0 θ (y 1) (y 2) * sigmaT S.eps c0 θ (y 1) (y 2)
    | ⟨2, _⟩, ⟨2, _⟩ => (sigmaT S.eps c0 θ (y 1) (y 2)) ^ 2 + (tauDeriv c0 θ (y 2)) ^ 2
    | _, _ => 0

private lemma collarMetric_eval (S : CollaredRiemannianSurface) (c0 : ℝ)
    (α : S.CIdx) (θ : ℝ) (y : Fin 3 → ℝ) :
    collarMetric S c0 α θ y 0 0 = S.collarA α ![y 0, sigma S.eps c0 θ (y 1) (y 2)] ∧
    collarMetric S c0 α θ y 0 1 = 0 ∧
    collarMetric S c0 α θ y 0 2 = 0 ∧
    collarMetric S c0 α θ y 1 0 = 0 ∧
    collarMetric S c0 α θ y 1 1 = (sigmaR S.eps c0 θ (y 1) (y 2)) ^ 2 ∧
    collarMetric S c0 α θ y 1 2 =
      sigmaR S.eps c0 θ (y 1) (y 2) * sigmaT S.eps c0 θ (y 1) (y 2) ∧
    collarMetric S c0 α θ y 2 0 = 0 ∧
    collarMetric S c0 α θ y 2 1 =
      sigmaR S.eps c0 θ (y 1) (y 2) * sigmaT S.eps c0 θ (y 1) (y 2) ∧
    collarMetric S c0 α θ y 2 2 =
      (sigmaT S.eps c0 θ (y 1) (y 2)) ^ 2 + (tauDeriv c0 θ (y 2)) ^ 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Explicit interior metric `gI` for a collared surface `S`. -/
private noncomputable def interiorMetric (S : CollaredRiemannianSurface) (c0 : ℝ)
    (γ : S.IIdx) (θ : ℝ) (y : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  blockDiag3 (S.intG γ (proj2 y)) ((tauDeriv c0 θ (y 2)) ^ 2)

private lemma collarMetric_smooth (S : CollaredRiemannianSurface) {K : ℝ} (hK0 : 0 ≤ K)
    (α : S.CIdx) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 3 → ℝ) => collarMetric S (scaleC0 S.eps K) α p.1 p.2)
      {p | p.1 ∈ Set.Ioo 0 Real.pi ∧ p.2 0 ∈ S.collarBase α ∧ |p.2 1| < S.eps} := by
  let c0 := scaleC0 S.eps K
  let D : Set (ℝ × (Fin 3 → ℝ)) :=
    {p | p.1 ∈ Set.Ioo 0 Real.pi ∧ p.2 0 ∈ S.collarBase α ∧ |p.2 1| < S.eps}
  refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 3 → ℝ) =>
        S.collarA α ![p.2 0, sigma S.eps c0 p.1 (p.2 1) (p.2 2)]) D
    have hmap := contDiff_vec2 ((contDiff_apply ℝ ℝ 0).comp contDiff_snd)
      (contDiff_sigma_pair S.eps c0)
    refine (S.collarA_smooth α).comp hmap.contDiffOn fun p hp => ?_
    exact ⟨hp.2.1, abs_sigma_lt S.eps_pos hK0 p.1 (p.2 2) hp.2.2⟩
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact ((contDiff_sigmaR_pair S.eps c0).pow 2).contDiffOn
  · exact ((contDiff_sigmaR_pair S.eps c0).mul (contDiff_sigmaT_pair S.eps c0)).contDiffOn
  · exact contDiffOn_const
  · exact ((contDiff_sigmaR_pair S.eps c0).mul (contDiff_sigmaT_pair S.eps c0)).contDiffOn
  · exact (((contDiff_sigmaT_pair S.eps c0).pow 2).add
      ((contDiff_tauDeriv_pair c0).pow 2)).contDiffOn

private lemma interiorMetric_smooth (S : CollaredRiemannianSurface) (c0 : ℝ) (γ : S.IIdx) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 3 → ℝ) => interiorMetric S c0 γ p.1 p.2)
      {p | p.1 ∈ Set.Ioo 0 Real.pi ∧ proj2 p.2 ∈ S.intDom γ} := by
  let D : Set (ℝ × (Fin 3 → ℝ)) :=
    {p | p.1 ∈ Set.Ioo 0 Real.pi ∧ proj2 p.2 ∈ S.intDom γ}
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 3 → ℝ) => S.intG γ (proj2 p.2)) D :=
    (S.intG_smooth γ).comp (contDiff_proj2.comp contDiff_snd).contDiffOn (fun _ hp => hp.2)
  have hGij : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 3 → ℝ) => S.intG γ (proj2 p.2) a b) D :=
    fun a b => (contDiffOn_pi.mp ((contDiffOn_pi.mp hG) a)) b
  refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact hGij 0 0
  · exact hGij 0 1
  · exact contDiffOn_const
  · exact hGij 1 0
  · exact hGij 1 1
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact ((contDiff_tauDeriv_pair c0).pow 2).contDiffOn

private lemma collarMetric_symm_posDef (S : CollaredRiemannianSurface) {K : ℝ} (hK0 : 0 ≤ K)
    (hKb : ∀ u, |deriv eta u| ≤ K) (α : S.CIdx) {θ : ℝ} {y : Fin 3 → ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hy0 : y 0 ∈ S.collarBase α) (hy1 : |y 1| < S.eps) :
    IsSymm (collarMetric S (scaleC0 S.eps K) α θ y) ∧
    IsPosDef (collarMetric S (scaleC0 S.eps K) α θ y) := by
  let c0 := scaleC0 S.eps K
  have hev := collarMetric_eval S c0 α θ y
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro v hv
    set a := S.collarA α ![y 0, sigma S.eps c0 θ (y 1) (y 2)]
    set sr := sigmaR S.eps c0 θ (y 1) (y 2)
    set st := sigmaT S.eps c0 θ (y 1) (y 2)
    set td := tauDeriv c0 θ (y 2)
    have ha : 0 < a := S.collarA_pos α _ hy0 (abs_sigma_lt S.eps_pos hK0 θ (y 2) hy1)
    have hsr : 0 < sr := sigmaR_pos S.eps_pos hK0 hKb θ (y 1) (y 2)
    have htd : 0 < td := tauDeriv_pos hθ
    have hq : ∑ i : Fin 3, ∑ j : Fin 3, v i * collarMetric S c0 α θ y i j * v j =
        a * (v 0) ^ 2 + (sr * v 1 + st * v 2) ^ 2 + (td * v 2) ^ 2 := by
      simp only [Fin.sum_univ_three, hev]
      dsimp only [a, sr, st, td]
      ring
    rw [hq]
    by_contra hle
    push Not at hle
    have h1 : a * (v 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (sr * v 1 + st * v 2), sq_nonneg (td * v 2)]
    have h2 : (td * v 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (sr * v 1 + st * v 2), sq_nonneg (td * v 2)]
    have h3 : (sr * v 1 + st * v 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (sr * v 1 + st * v 2), sq_nonneg (td * v 2)]
    have hv0 : v 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left ha.ne')
    have hv2 : v 2 = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp h2)).resolve_left htd.ne'
    have hv1 : v 1 = 0 := by
      have := sq_eq_zero_iff.mp h3
      rw [hv2, mul_zero, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_left hsr.ne'
    apply hv
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
    · exact hv2

private lemma interiorMetric_symm_posDef (S : CollaredRiemannianSurface) (c0 : ℝ)
    (γ : S.IIdx) {θ : ℝ} {y : Fin 3 → ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hy : proj2 y ∈ S.intDom γ) :
    IsSymm (interiorMetric S c0 γ θ y) ∧ IsPosDef (interiorMetric S c0 γ θ y) := by
  have hsym := S.intG_symm γ (proj2 y) hy
  have hpd := S.intG_posDef γ (proj2 y) hy
  have hev := blockDiag3_eval (S.intG γ (proj2 y)) ((tauDeriv c0 θ (y 2)) ^ 2)
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [interiorMetric, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, hev]
    · exact hsym 0 1
    · exact hsym 1 0
  · intro v hv
    have htd : 0 < tauDeriv c0 θ (y 2) := tauDeriv_pos hθ
    have hq : ∑ i : Fin 3, ∑ j : Fin 3, v i * interiorMetric S c0 γ θ y i j * v j =
        (∑ i : Fin 2, ∑ j : Fin 2, v i.castSucc * S.intG γ (proj2 y) i j * v j.castSucc) +
        (tauDeriv c0 θ (y 2) * v 2) ^ 2 := by
      simp only [interiorMetric, Fin.sum_univ_three, Fin.sum_univ_two, Fin.castSucc_zero,
        Fin.castSucc_one, hev]
      ring
    rw [hq]
    by_cases hv2 : v 2 = 0
    · have hw : (fun i : Fin 2 => v i.castSucc) ≠ 0 := by
        intro h0
        apply hv
        ext i
        fin_cases i
        · exact congrFun h0 0
        · exact congrFun h0 1
        · exact hv2
      have hpos := hpd (fun i : Fin 2 => v i.castSucc) hw
      rw [hv2, mul_zero]
      linarith
    · have hw_nn : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2,
          v i.castSucc * S.intG γ (proj2 y) i j * v j.castSucc := by
        by_cases hw : (fun i : Fin 2 => v i.castSucc) = 0
        · have hv0 : v 0 = 0 := congrFun hw 0
          have hv1 : v 1 = 0 := congrFun hw 1
          simp [Fin.sum_univ_two, hv0, hv1]
        · exact (hpd _ hw).le
      have ht2 : 0 < (tauDeriv c0 θ (y 2) * v 2) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero htd.ne' hv2)
      linarith

private lemma collarMetric_cc (S : CollaredRiemannianSurface) {K : ℝ} (hK0 : 0 ≤ K)
    (α β : S.CIdx) (θ : ℝ) {y : Fin 3 → ℝ}
    (hy0 : y 0 ∈ S.ccDom α β) (hy1 : |y 1| < S.eps) :
    collarMetric S (scaleC0 S.eps K) α θ y = metricPullback
      (jacobian (liftMap3 (fun u => ![S.ccMap α β (u 0), u 1])) y)
      (collarMetric S (scaleC0 S.eps K) β θ
        (liftMap3 (fun u => ![S.ccMap α β (u 0), u 1]) y)) := by
  set c0 := scaleC0 S.eps K
  set φ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun u => ![S.ccMap α β (u 0), u 1]
  have hcc_diff : DifferentiableAt ℝ (S.ccMap α β) (y 0) :=
    ((S.ccMap_smooth α β).contDiffAt ((S.ccDom_open α β).mem_nhds hy0)).differentiableAt (by simp)
  have hφ_diff : DifferentiableAt ℝ φ (proj2 y) := by
    refine differentiableAt_pi.mpr fun j => ?_
    fin_cases j
    · change DifferentiableAt ℝ (fun u : Fin 2 → ℝ => S.ccMap α β (u 0)) (proj2 y)
      exact hcc_diff.comp (proj2 y) (diffAt_coord (0 : Fin 2) (proj2 y))
    · change DifferentiableAt ℝ (fun u : Fin 2 → ℝ => u 1) (proj2 y)
      exact diffAt_coord (1 : Fin 2) (proj2 y)
  have hJ : jacobian φ (proj2 y) = diag2 (deriv (S.ccMap α β) (y 0)) 1 := by
    ext a i
    fin_cases a <;> fin_cases i
    · refine pderiv_of_hasDerivAt (differentiableAt_pi.mp hφ_diff 0) ?_
      change HasDerivAt (S.ccMap α β) (deriv (S.ccMap α β) (y 0)) (y 0)
      exact hcc_diff.hasDerivAt
    · refine pderiv_of_hasDerivAt (differentiableAt_pi.mp hφ_diff 0) ?_
      change HasDerivAt (fun _ : ℝ => S.ccMap α β (y 0)) 0 (y 1)
      exact hasDerivAt_const (y 1) (S.ccMap α β (y 0))
    · refine pderiv_of_hasDerivAt (differentiableAt_pi.mp hφ_diff 1) ?_
      change HasDerivAt (fun _ : ℝ => y 1) 0 (y 0)
      exact hasDerivAt_const (y 0) (y 1)
    · refine pderiv_of_hasDerivAt (differentiableAt_pi.mp hφ_diff 1) ?_
      change HasDerivAt (fun s : ℝ => s) 1 (y 1)
      exact hasDerivAt_id (y 1)
  rw [jacobian_liftMap3 hφ_diff, hJ]
  have hcc := S.ccMetric α β (y 0) (sigma S.eps c0 θ (y 1) (y 2)) hy0
    (abs_sigma_lt S.eps_pos hK0 θ (y 2) hy1)
  have hbd := blockDiag3_eval (diag2 (deriv (S.ccMap α β) (y 0)) 1) 1
  have hd2 := diag2_eval (deriv (S.ccMap α β) (y 0)) 1
  have hL : liftMap3 φ y 0 = S.ccMap α β (y 0) ∧ liftMap3 φ y 1 = y 1 ∧ liftMap3 φ y 2 = y 2 :=
    ⟨rfl, rfl, rfl⟩
  have heA := collarMetric_eval S c0 α θ y
  have heB := collarMetric_eval S c0 β θ (liftMap3 φ y)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [metricPullback, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      hbd, hd2, heA, heB, hL, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
  · linear_combination hcc

private lemma collarMetric_ci (S : CollaredRiemannianSurface) (c0 : ℝ)
    (α : S.CIdx) (γ : S.IIdx) (θ : ℝ) {y : Fin 3 → ℝ} (hy : proj2 y ∈ S.ciDom α γ) :
    collarMetric S c0 α θ y = metricPullback
      (jacobian (liftMap3 (S.ciMap α γ)) y)
      (interiorMetric S c0 γ θ (liftMap3 (S.ciMap α γ) y)) := by
  have hsub := S.ciDom_sub α γ hy
  have hu_big : 3 / 4 < |y 1 / S.eps| := by
    have h1 : 3 * S.eps / 4 < |y 1| := hsub.2.1
    rw [abs_div, abs_of_pos S.eps_pos, lt_div_iff₀ S.eps_pos]
    linarith
  have heta0 : eta (y 1 / S.eps) = 0 := eta_eq_zero_of_abs_ge hu_big.le
  have hdeta0 : deriv eta (y 1 / S.eps) = 0 := deriv_eta_eq_zero_of_abs_gt hu_big
  have hsig : sigma S.eps c0 θ (y 1) (y 2) = y 1 := by simp [sigma, heta0]
  have hsr : sigmaR S.eps c0 θ (y 1) (y 2) = 1 := by simp [sigmaR, hdeta0]
  have hst : sigmaT S.eps c0 θ (y 1) (y 2) = 0 := by simp [sigmaT, heta0]
  have hgC_eq : collarMetric S c0 α θ y =
      blockDiag3 (diag2 (S.collarA α (proj2 y)) 1) ((tauDeriv c0 θ (y 2)) ^ 2) := by
    ext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      change S.collarA α ![y 0, sigma S.eps c0 θ (y 1) (y 2)] = S.collarA α (proj2 y)
      rw [hsig, proj2_eq_vec]
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨2, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ =>
      change sigmaR S.eps c0 θ (y 1) (y 2) ^ 2 = 1
      rw [hsr, one_pow]
    | ⟨1, _⟩, ⟨2, _⟩ =>
      change sigmaR S.eps c0 θ (y 1) (y 2) * sigmaT S.eps c0 θ (y 1) (y 2) = 0
      rw [hsr, hst, mul_zero]
    | ⟨2, _⟩, ⟨0, _⟩ => rfl
    | ⟨2, _⟩, ⟨1, _⟩ =>
      change sigmaR S.eps c0 θ (y 1) (y 2) * sigmaT S.eps c0 θ (y 1) (y 2) = 0
      rw [hsr, hst, mul_zero]
    | ⟨2, _⟩, ⟨2, _⟩ =>
      change sigmaT S.eps c0 θ (y 1) (y 2) ^ 2 + tauDeriv c0 θ (y 2) ^ 2 =
        tauDeriv c0 θ (y 2) ^ 2
      rw [hst]; ring
  have hφ_diff : DifferentiableAt ℝ (S.ciMap α γ) (proj2 y) :=
    ((S.ciMap_smooth α γ).contDiffAt ((S.ciDom_open α γ).mem_nhds hy)).differentiableAt (by simp)
  rw [hgC_eq, jacobian_liftMap3 hφ_diff]
  have hproj : proj2 (liftMap3 (S.ciMap α γ) y) = S.ciMap α γ (proj2 y) := by
    ext j; fin_cases j <;> rfl
  have ht2 : liftMap3 (S.ciMap α γ) y 2 = y 2 := rfl
  unfold interiorMetric
  rw [hproj, ht2, metricPullback_blockDiag3, ← S.ciMetric α γ (proj2 y) hy]

private lemma update3_0 (y : Fin 3 → ℝ) (s : ℝ) :
    Function.update y 0 s 0 = s ∧ Function.update y 0 s 1 = y 1 ∧
    Function.update y 0 s 2 = y 2 :=
  ⟨Function.update_self 0 s y,
   Function.update_of_ne (by intro h; cases h) s y,
   Function.update_of_ne (by intro h; cases h) s y⟩

private lemma update3_1 (y : Fin 3 → ℝ) (s : ℝ) :
    Function.update y 1 s 0 = y 0 ∧ Function.update y 1 s 1 = s ∧
    Function.update y 1 s 2 = y 2 :=
  ⟨Function.update_of_ne (by intro h; cases h) s y,
   Function.update_self 1 s y,
   Function.update_of_ne (by intro h; cases h) s y⟩

private lemma update3_2 (y : Fin 3 → ℝ) (s : ℝ) :
    Function.update y 2 s 0 = y 0 ∧ Function.update y 2 s 1 = y 1 ∧
    Function.update y 2 s 2 = s :=
  ⟨Function.update_of_ne (by intro h; cases h) s y,
   Function.update_of_ne (by intro h; cases h) s y,
   Function.update_self 2 s y⟩

private lemma diffAt_collar_11 (S : CollaredRiemannianSurface) (c0 : ℝ)
    (α : S.CIdx) (θ : ℝ) (y : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun z => collarMetric S c0 α θ z 1 1) y := by
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ => z 1) := contDiff_apply ℝ ℝ 1
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ => z 2) := contDiff_apply ℝ ℝ 2
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ => shiftS c0 θ (z 2)) :=
    contDiff_const.mul (Real.contDiff_arctan.comp ((ht.mul contDiff_const).div_const c0))
  have hsr : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ => sigmaR S.eps c0 θ (z 1) (z 2)) :=
    contDiff_const.add (hs.mul ((contDiff_deriv_eta.comp (hr.div_const S.eps)).div_const S.eps))
  have heq : (fun z => collarMetric S c0 α θ z 1 1) =
      fun z => (sigmaR S.eps c0 θ (z 1) (z 2)) ^ 2 := by
    ext z; exact (collarMetric_eval S c0 α θ z).2.2.2.2.1
  rw [heq]
  exact (hsr.pow 2).differentiable (by simp) y

private lemma diffAt_collar_12 (S : CollaredRiemannianSurface) (c0 : ℝ)
    (α : S.CIdx) (θ : ℝ) (y : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun z => collarMetric S c0 α θ z 1 2) y := by
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ => z 1) := contDiff_apply ℝ ℝ 1
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ => z 2) := contDiff_apply ℝ ℝ 2
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ => shiftS c0 θ (z 2)) :=
    contDiff_const.mul (Real.contDiff_arctan.comp ((ht.mul contDiff_const).div_const c0))
  have hsr : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ => sigmaR S.eps c0 θ (z 1) (z 2)) :=
    contDiff_const.add (hs.mul ((contDiff_deriv_eta.comp (hr.div_const S.eps)).div_const S.eps))
  have hden : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Fin 3 → ℝ => 1 + (z 2 * Real.cos θ / c0) ^ 2) :=
    contDiff_const.add (((ht.mul contDiff_const).div_const c0).pow 2)
  have hsd : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ => shiftSDeriv c0 θ (z 2)) :=
    (hden.inv (fun _ => by positivity)).neg.mul contDiff_const
  have hst : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ => sigmaT S.eps c0 θ (z 1) (z 2)) :=
    hsd.mul (contDiff_eta.comp (hr.div_const S.eps))
  have heq : (fun z => collarMetric S c0 α θ z 1 2) =
      fun z => sigmaR S.eps c0 θ (z 1) (z 2) * sigmaT S.eps c0 θ (z 1) (z 2) := by
    ext z; exact (collarMetric_eval S c0 α θ z).2.2.2.2.2.1
  rw [heq]
  exact (hsr.mul hst).differentiable (by simp) y

private lemma pderiv_collar_11_0 (S : CollaredRiemannianSurface) (c0 : ℝ)
    (α : S.CIdx) (θ : ℝ) (y : Fin 3 → ℝ) :
    pderiv (fun z => collarMetric S c0 α θ z 1 1) 0 y = 0 := by
  refine pderiv_of_hasDerivAt (diffAt_collar_11 S c0 α θ y) ?_
  have hf : (fun s : ℝ => collarMetric S c0 α θ (Function.update y 0 s) 1 1) =
      fun _ => (sigmaR S.eps c0 θ (y 1) (y 2)) ^ 2 := by
    ext s; rw [(collarMetric_eval S c0 α θ _).2.2.2.2.1, (update3_0 y s).2.1, (update3_0 y s).2.2]
  rw [hf]; exact hasDerivAt_const _ _

private lemma pderiv_collar_12_0 (S : CollaredRiemannianSurface) (c0 : ℝ)
    (α : S.CIdx) (θ : ℝ) (y : Fin 3 → ℝ) :
    pderiv (fun z => collarMetric S c0 α θ z 1 2) 0 y = 0 := by
  refine pderiv_of_hasDerivAt (diffAt_collar_12 S c0 α θ y) ?_
  have hf : (fun s : ℝ => collarMetric S c0 α θ (Function.update y 0 s) 1 2) =
      fun _ => sigmaR S.eps c0 θ (y 1) (y 2) * sigmaT S.eps c0 θ (y 1) (y 2) := by
    ext s; rw [(collarMetric_eval S c0 α θ _).2.2.2.2.2.1,
      (update3_0 y s).2.1, (update3_0 y s).2.2]
  rw [hf]; exact hasDerivAt_const _ _

private lemma pderiv_collar_11_1 (S : CollaredRiemannianSurface) (c0 : ℝ)
    (α : S.CIdx) (θ : ℝ) (y : Fin 3 → ℝ) :
    pderiv (fun z => collarMetric S c0 α θ z 1 1) 1 y =
      2 * sigmaR S.eps c0 θ (y 1) (y 2) *
        (shiftS c0 θ (y 2) * (deriv (deriv eta) (y 1 / S.eps) / S.eps ^ 2)) := by
  refine pderiv_of_hasDerivAt (diffAt_collar_11 S c0 α θ y) ?_
  have hf : (fun s : ℝ => collarMetric S c0 α θ (Function.update y 1 s) 1 1) =
      fun s => sigmaR S.eps c0 θ s (y 2) * sigmaR S.eps c0 θ s (y 2) := by
    ext s
    rw [(collarMetric_eval S c0 α θ _).2.2.2.2.1, (update3_1 y s).2.1, (update3_1 y s).2.2, sq]
  rw [hf]
  have hd := hasDerivAt_sigmaR_r S.eps_pos c0 θ (y 1) (y 2)
  have hm := hd.mul hd
  have heq : (shiftS c0 θ (y 2) * (deriv (deriv eta) (y 1 / S.eps) / S.eps ^ 2)) *
      sigmaR S.eps c0 θ (y 1) (y 2) +
      sigmaR S.eps c0 θ (y 1) (y 2) *
      (shiftS c0 θ (y 2) * (deriv (deriv eta) (y 1 / S.eps) / S.eps ^ 2)) =
      2 * sigmaR S.eps c0 θ (y 1) (y 2) *
      (shiftS c0 θ (y 2) * (deriv (deriv eta) (y 1 / S.eps) / S.eps ^ 2)) := by ring
  rwa [heq] at hm

private lemma pderiv_collar_11_2 (S : CollaredRiemannianSurface) {c0 : ℝ} (hc0 : 0 < c0)
    (α : S.CIdx) (θ : ℝ) (y : Fin 3 → ℝ) :
    pderiv (fun z => collarMetric S c0 α θ z 1 1) 2 y =
      2 * sigmaR S.eps c0 θ (y 1) (y 2) *
        (shiftSDeriv c0 θ (y 2) * (deriv eta (y 1 / S.eps) / S.eps)) := by
  refine pderiv_of_hasDerivAt (diffAt_collar_11 S c0 α θ y) ?_
  have hf : (fun s : ℝ => collarMetric S c0 α θ (Function.update y 2 s) 1 1) =
      fun s => sigmaR S.eps c0 θ (y 1) s * sigmaR S.eps c0 θ (y 1) s := by
    ext s
    rw [(collarMetric_eval S c0 α θ _).2.2.2.2.1, (update3_2 y s).2.1, (update3_2 y s).2.2, sq]
  rw [hf]
  have hd := hasDerivAt_sigmaR_t (eps := S.eps) hc0 θ (y 1) (y 2)
  have hm := hd.mul hd
  have heq : (shiftSDeriv c0 θ (y 2) * (deriv eta (y 1 / S.eps) / S.eps)) *
      sigmaR S.eps c0 θ (y 1) (y 2) +
      sigmaR S.eps c0 θ (y 1) (y 2) *
      (shiftSDeriv c0 θ (y 2) * (deriv eta (y 1 / S.eps) / S.eps)) =
      2 * sigmaR S.eps c0 θ (y 1) (y 2) *
      (shiftSDeriv c0 θ (y 2) * (deriv eta (y 1 / S.eps) / S.eps)) := by ring
  rwa [heq] at hm

private lemma pderiv_collar_12_1 (S : CollaredRiemannianSurface) (c0 : ℝ)
    (α : S.CIdx) (θ : ℝ) (y : Fin 3 → ℝ) :
    pderiv (fun z => collarMetric S c0 α θ z 1 2) 1 y =
      (shiftS c0 θ (y 2) * (deriv (deriv eta) (y 1 / S.eps) / S.eps ^ 2)) *
        sigmaT S.eps c0 θ (y 1) (y 2) +
      sigmaR S.eps c0 θ (y 1) (y 2) *
        (shiftSDeriv c0 θ (y 2) * (deriv eta (y 1 / S.eps) / S.eps)) := by
  refine pderiv_of_hasDerivAt (diffAt_collar_12 S c0 α θ y) ?_
  have hf : (fun s : ℝ => collarMetric S c0 α θ (Function.update y 1 s) 1 2) =
      fun s => sigmaR S.eps c0 θ s (y 2) * sigmaT S.eps c0 θ s (y 2) := by
    ext s; rw [(collarMetric_eval S c0 α θ _).2.2.2.2.2.1,
      (update3_1 y s).2.1, (update3_1 y s).2.2]
  rw [hf]
  exact (hasDerivAt_sigmaR_r S.eps_pos c0 θ (y 1) (y 2)).mul
    (hasDerivAt_sigmaT_r S.eps_pos c0 θ (y 1) (y 2))

private lemma collarMetric_pderivs_1 (S : CollaredRiemannianSurface) {c0 : ℝ} (hc0 : 0 < c0)
    (α : S.CIdx) (θ : ℝ) (y : Fin 3 → ℝ) :
    pderiv (fun z => collarMetric S c0 α θ z 1 1) 0 y = 0 ∧
    pderiv (fun z => collarMetric S c0 α θ z 1 2) 0 y = 0 ∧
    pderiv (fun z => collarMetric S c0 α θ z 1 1) 1 y =
      2 * sigmaR S.eps c0 θ (y 1) (y 2) *
        (shiftS c0 θ (y 2) * (deriv (deriv eta) (y 1 / S.eps) / S.eps ^ 2)) ∧
    pderiv (fun z => collarMetric S c0 α θ z 1 1) 2 y =
      2 * sigmaR S.eps c0 θ (y 1) (y 2) *
        (shiftSDeriv c0 θ (y 2) * (deriv eta (y 1 / S.eps) / S.eps)) ∧
    pderiv (fun z => collarMetric S c0 α θ z 1 2) 1 y =
      (shiftS c0 θ (y 2) * (deriv (deriv eta) (y 1 / S.eps) / S.eps ^ 2)) *
        sigmaT S.eps c0 θ (y 1) (y 2) +
      sigmaR S.eps c0 θ (y 1) (y 2) *
        (shiftSDeriv c0 θ (y 2) * (deriv eta (y 1 / S.eps) / S.eps)) :=
  ⟨pderiv_collar_11_0 S c0 α θ y, pderiv_collar_12_0 S c0 α θ y,
   pderiv_collar_11_1 S c0 α θ y, pderiv_collar_11_2 S hc0 α θ y,
   pderiv_collar_12_1 S c0 α θ y⟩

private lemma collarMetric_pderivs_0 (S : CollaredRiemannianSurface) {K : ℝ} (hK0 : 0 ≤ K)
    (α : S.CIdx) (θ : ℝ) {y : Fin 3 → ℝ}
    (hy0 : y 0 ∈ S.collarBase α) (hy1 : |y 1| < S.eps) :
    let c0 := scaleC0 S.eps K
    pderiv (fun z => collarMetric S c0 α θ z 0 0) 1 y =
      pderiv (S.collarA α) 1 ![y 0, sigma S.eps c0 θ (y 1) (y 2)] *
        sigmaR S.eps c0 θ (y 1) (y 2) ∧
    pderiv (fun z => collarMetric S c0 α θ z 0 0) 2 y =
      pderiv (S.collarA α) 1 ![y 0, sigma S.eps c0 θ (y 1) (y 2)] *
        sigmaT S.eps c0 θ (y 1) (y 2) := by
  set c0 := scaleC0 S.eps K
  have hc0 : 0 < c0 := scaleC0_pos S.eps_pos hK0
  have hcd_p : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ => (θ, z)) :=
    contDiff_const.prodMk contDiff_id
  have hcd_sig : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ => sigma S.eps c0 θ (z 1) (z 2)) :=
    (contDiff_sigma_pair S.eps c0).comp hcd_p
  have hA_diff : DifferentiableAt ℝ (S.collarA α) ![y 0, sigma S.eps c0 θ (y 1) (y 2)] := by
    have hopen : IsOpen {u : Fin 2 → ℝ | u 0 ∈ S.collarBase α ∧ |u 1| < S.eps} :=
      ((S.collarBase_open α).preimage (continuous_apply 0)).inter
        (isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const)
    exact ((S.collarA_smooth α).contDiffAt (hopen.mem_nhds
      ⟨hy0, abs_sigma_lt S.eps_pos hK0 θ (y 2) hy1⟩)).differentiableAt (by simp)
  have hG00_diff : DifferentiableAt ℝ (fun z : Fin 3 → ℝ => collarMetric S c0 α θ z 0 0) y :=
    hA_diff.comp y ((contDiff_vec2 (contDiff_apply ℝ ℝ 0) hcd_sig).differentiable (by simp) y)
  have hA_r : HasDerivAt (fun s => S.collarA α ![y 0, s])
      (pderiv (S.collarA α) 1 ![y 0, sigma S.eps c0 θ (y 1) (y 2)])
      (sigma S.eps c0 θ (y 1) (y 2)) := by
    have hupd : HasDerivAt (fun s : ℝ => ![y 0, s]) (Pi.single 1 (1 : ℝ))
        (sigma S.eps c0 θ (y 1) (y 2)) := by
      refine hasDerivAt_pi_fin fun k => ?_
      fin_cases k
      · exact hasDerivAt_const _ (y 0)
      · exact hasDerivAt_id _
    exact hA_diff.hasFDerivAt.comp_hasDerivAt _ hupd
  constructor
  · refine pderiv_of_hasDerivAt hG00_diff ?_
    have hf : (fun s : ℝ => collarMetric S c0 α θ (Function.update y 1 s) 0 0) =
        fun s => S.collarA α ![y 0, sigma S.eps c0 θ s (y 2)] := by
      ext s; rw [(collarMetric_eval S c0 α θ _).1, (update3_1 y s).1,
        (update3_1 y s).2.1, (update3_1 y s).2.2]
    rw [hf]; exact hA_r.comp (y 1) (hasDerivAt_sigma_r S.eps_pos c0 θ (y 1) (y 2))
  · refine pderiv_of_hasDerivAt hG00_diff ?_
    have hf : (fun s : ℝ => collarMetric S c0 α θ (Function.update y 2 s) 0 0) =
        fun s => S.collarA α ![y 0, sigma S.eps c0 θ (y 1) s] := by
      ext s; rw [(collarMetric_eval S c0 α θ _).1, (update3_2 y s).1,
        (update3_2 y s).2.1, (update3_2 y s).2.2]
    rw [hf]; exact hA_r.comp (y 2) (hasDerivAt_sigma_t hc0 θ (y 1) (y 2))

private lemma collarMetric_tg (S : CollaredRiemannianSurface) {K : ℝ} (hK0 : 0 ≤ K)
    (hKb : ∀ u, |deriv eta u| ≤ K) (α : S.CIdx) (θ : ℝ) {y : Fin 3 → ℝ}
    (hy0 : y 0 ∈ S.collarBase α) (hy1 : |y 1| < S.eps) :
    IsSliceTotallyGeodesicAt (collarMetric S (scaleC0 S.eps K) α θ) y := by
  set c0 := scaleC0 S.eps K
  have hc0 : 0 < c0 := scaleC0_pos S.eps_pos hK0
  intro n hn0 hn1 i j
  have ha_pos : 0 < S.collarA α ![y 0, sigma S.eps c0 θ (y 1) (y 2)] :=
    S.collarA_pos α _ hy0 (abs_sigma_lt S.eps_pos hK0 θ (y 2) hy1)
  have hsr_pos : 0 < sigmaR S.eps c0 θ (y 1) (y 2) :=
    sigmaR_pos S.eps_pos hK0 hKb θ (y 1) (y 2)
  have hev := collarMetric_eval S c0 α θ y
  have hnv0 : n 0 = 0 := by
    simp only [Fin.sum_univ_three, hev, zero_mul, add_zero] at hn0
    exact (mul_eq_zero.mp hn0).resolve_left ha_pos.ne'
  have hnv1 : sigmaR S.eps c0 θ (y 1) (y 2) * n 1 + sigmaT S.eps c0 θ (y 1) (y 2) * n 2 = 0 := by
    simp only [Fin.sum_univ_three, hev, zero_mul, zero_add] at hn1
    have hfac : sigmaR S.eps c0 θ (y 1) (y 2) *
        (sigmaR S.eps c0 θ (y 1) (y 2) * n 1 + sigmaT S.eps c0 θ (y 1) (y 2) * n 2) = 0 := by
      linear_combination hn1
    exact (mul_eq_zero.mp hfac).resolve_left hsr_pos.ne'
  obtain ⟨hG11_p, hG12_p, hG11_r, hG11_t, hG12_r⟩ := collarMetric_pderivs_1 S hc0 α θ y
  obtain ⟨hG00_r, hG00_t⟩ := collarMetric_pderivs_0 S hK0 α θ hy0 hy1
  have hz01 : ∀ k, pderiv (fun z => collarMetric S c0 α θ z 0 1) k y = 0 :=
    fun k => pderiv_const 0 k y
  have hz02 : ∀ k, pderiv (fun z => collarMetric S c0 α θ z 0 2) k y = 0 :=
    fun k => pderiv_const 0 k y
  have hz10 : ∀ k, pderiv (fun z => collarMetric S c0 α θ z 1 0) k y = 0 :=
    fun k => pderiv_const 0 k y
  rw [Fin.sum_univ_three, hnv0, zero_mul, zero_add]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    change n 1 * (pderiv (fun z => collarMetric S c0 α θ z 0 1) 0 y +
      pderiv (fun z => collarMetric S c0 α θ z 0 1) 0 y -
      pderiv (fun z => collarMetric S c0 α θ z 0 0) 1 y) +
      n 2 * (pderiv (fun z => collarMetric S c0 α θ z 0 2) 0 y +
      pderiv (fun z => collarMetric S c0 α θ z 0 2) 0 y -
      pderiv (fun z => collarMetric S c0 α θ z 0 0) 2 y) = 0
    rw [hz01 0, hz02 0, hG00_r, hG00_t]
    linear_combination -(pderiv (S.collarA α) 1 ![y 0, sigma S.eps c0 θ (y 1) (y 2)]) * hnv1
  | ⟨0, _⟩, ⟨1, _⟩ =>
    change n 1 * (pderiv (fun z => collarMetric S c0 α θ z 1 1) 0 y +
      pderiv (fun z => collarMetric S c0 α θ z 0 1) 1 y -
      pderiv (fun z => collarMetric S c0 α θ z 0 1) 1 y) +
      n 2 * (pderiv (fun z => collarMetric S c0 α θ z 1 2) 0 y +
      pderiv (fun z => collarMetric S c0 α θ z 0 2) 1 y -
      pderiv (fun z => collarMetric S c0 α θ z 0 1) 2 y) = 0
    rw [hG11_p, hG12_p, hz01 1, hz01 2, hz02 1]; ring
  | ⟨1, _⟩, ⟨0, _⟩ =>
    change n 1 * (pderiv (fun z => collarMetric S c0 α θ z 0 1) 1 y +
      pderiv (fun z => collarMetric S c0 α θ z 1 1) 0 y -
      pderiv (fun z => collarMetric S c0 α θ z 1 0) 1 y) +
      n 2 * (pderiv (fun z => collarMetric S c0 α θ z 0 2) 1 y +
      pderiv (fun z => collarMetric S c0 α θ z 1 2) 0 y -
      pderiv (fun z => collarMetric S c0 α θ z 1 0) 2 y) = 0
    rw [hG11_p, hG12_p, hz01 1, hz02 1, hz10 1, hz10 2]; ring
  | ⟨1, _⟩, ⟨1, _⟩ =>
    change n 1 * (pderiv (fun z => collarMetric S c0 α θ z 1 1) 1 y +
      pderiv (fun z => collarMetric S c0 α θ z 1 1) 1 y -
      pderiv (fun z => collarMetric S c0 α θ z 1 1) 1 y) +
      n 2 * (pderiv (fun z => collarMetric S c0 α θ z 1 2) 1 y +
      pderiv (fun z => collarMetric S c0 α θ z 1 2) 1 y -
      pderiv (fun z => collarMetric S c0 α θ z 1 1) 2 y) = 0
    rw [hG11_r, hG11_t, hG12_r]
    linear_combination
      2 * (shiftS c0 θ (y 2) * (deriv (deriv eta) (y 1 / S.eps) / S.eps ^ 2)) * hnv1

private lemma interiorMetric_tg (S : CollaredRiemannianSurface) (c0 : ℝ)
    (γ : S.IIdx) (θ : ℝ) {y : Fin 3 → ℝ} (hy : proj2 y ∈ S.intDom γ) :
    IsSliceTotallyGeodesicAt (interiorMetric S c0 γ θ) y := by
  intro n hn0 hn1 i j
  have hpd := S.intG_posDef γ (proj2 y) hy
  have hev := blockDiag3_eval (S.intG γ (proj2 y)) ((tauDeriv c0 θ (y 2)) ^ 2)
  have hn01 : n 0 = 0 ∧ n 1 = 0 := by
    simp only [interiorMetric, Fin.sum_univ_three, hev, zero_mul, add_zero] at hn0 hn1
    by_contra hne
    have hw : (fun k : Fin 2 => n k.castSucc) ≠ 0 := by
      intro h0
      exact hne ⟨congrFun h0 0, congrFun h0 1⟩
    have hpos := hpd (fun k : Fin 2 => n k.castSucc) hw
    have hq : ∑ a : Fin 2, ∑ b : Fin 2,
        n a.castSucc * S.intG γ (proj2 y) a b * n b.castSucc =
        n 0 * (S.intG γ (proj2 y) 0 0 * n 0 + S.intG γ (proj2 y) 0 1 * n 1) +
        n 1 * (S.intG γ (proj2 y) 1 0 * n 0 + S.intG γ (proj2 y) 1 1 * n 1) := by
      simp [Fin.sum_univ_two]; ring
    rw [hq, hn0, hn1] at hpos
    linarith
  have hG_diff : DifferentiableAt ℝ (S.intG γ) (proj2 y) :=
    ((S.intG_smooth γ).contDiffAt ((S.intDom_open γ).mem_nhds hy)).differentiableAt (by simp)
  have hGt : ∀ a b : Fin 2,
      pderiv (fun z => interiorMetric S c0 γ θ z a.castSucc b.castSucc) 2 y = 0 := by
    intro a b
    have hab : DifferentiableAt ℝ (fun u => S.intG γ u a b) (proj2 y) :=
      (differentiableAt_pi.mp ((differentiableAt_pi.mp hG_diff) a)) b
    have heq : (fun z => interiorMetric S c0 γ θ z a.castSucc b.castSucc) =
        fun z => S.intG γ (proj2 z) a b := by
      ext z; fin_cases a <;> fin_cases b <;> rfl
    rw [heq]
    exact (pderiv_comp_proj2 hab).2
  have hG_i2 : ∀ a : Fin 2, ∀ k : Fin 3,
      pderiv (fun z => interiorMetric S c0 γ θ z a.castSucc 2) k y = 0 := by
    intro a k
    have heq : (fun z => interiorMetric S c0 γ θ z a.castSucc 2) = fun _ => (0 : ℝ) := by
      ext z; fin_cases a <;> rfl
    rw [heq]
    exact pderiv_const 0 k y
  rw [Fin.sum_univ_three, hn01.1, hn01.2, zero_mul, zero_mul, zero_add, zero_add]
  rw [hG_i2 j i.castSucc, hG_i2 i j.castSucc, hGt i j]
  ring

private lemma collarMetric_angle (S : CollaredRiemannianSurface) (c0 : ℝ)
    (α : S.CIdx) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (p t : ℝ) :
    HasContactAngleAt (collarMetric S c0 α θ ![p, 0, t]) ![0, 1] θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  let lam : ℝ := dampL c0 θ t
  have hlam : 0 < lam := dampL_pos c0 θ t
  have hsr0 : sigmaR S.eps c0 θ 0 t = 1 := by
    simp [sigmaR, zero_div, deriv_eta_zero]
  have hst0 : sigmaT S.eps c0 θ 0 t = -lam * Real.cos θ := by
    simp [sigmaT, zero_div, eta_zero, shiftSDeriv, lam]
  have htd0 : tauDeriv c0 θ t = lam * Real.sin θ := rfl
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hev := collarMetric_eval S c0 α θ ![p, 0, t]
  have hp0 := vec3_eval p 0 t
  let nT : Fin 3 → ℝ := ![0, Real.cos θ / Real.sin θ, 1 / (lam * Real.sin θ)]
  let nB : Fin 3 → ℝ := ![0, 1 / Real.sin θ, Real.cos θ / (lam * Real.sin θ)]
  have hT := vec3_eval 0 (Real.cos θ / Real.sin θ) (1 / (lam * Real.sin θ))
  have hB := vec3_eval 0 (1 / Real.sin θ) (Real.cos θ / (lam * Real.sin θ))
  refine ⟨nT, nB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_three, hev, nT, hT, mul_zero, zero_mul, add_zero]
  · simp only [Fin.sum_univ_three, hev, hp0, nT, hT, hsr0, hst0, zero_mul, zero_add]
    field_simp [hsin.ne', hlam.ne']; ring
  · simp only [Fin.sum_univ_three, hev, hp0, nT, hT, hsr0, hst0, htd0,
      zero_mul, mul_zero, zero_add, add_zero]
    field_simp [hsin.ne', hlam.ne']
    ring
  · show 0 < 1 / (lam * Real.sin θ); positivity
  · simp only [Fin.sum_univ_three, hev, hp0, nB, hB, hsr0, hst0, htd0, zero_mul, zero_add]
    field_simp [hsin.ne', hlam.ne']
    linear_combination lam * Real.cos θ * hsc
  · intro v hv
    have hv1 : v 1 = 0 := by simpa using hv
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one,
      hev, nB, hB, hv1, mul_zero, zero_mul, add_zero]
  · simp only [Fin.sum_univ_three, hev, hp0, nB, hB, hsr0, hst0, htd0,
      zero_mul, mul_zero, zero_add, add_zero]
    field_simp [hsin.ne', hlam.ne']
    linear_combination (Real.cos θ ^ 2 - 1) * hsc
  · show 0 < 0 * 0 + (1 / Real.sin θ) * 1
    simp only [mul_zero, zero_add, mul_one]; positivity
  · simp only [Fin.sum_univ_three, hev, hp0, nT, nB, hT, hB, hsr0, hst0, htd0,
      zero_mul, mul_zero, zero_add, add_zero]
    field_simp [hsin.ne', hlam.ne']
    ring

private lemma hasConstantAngleMetricFamily_of_collared (S : CollaredRiemannianSurface) :
    HasConstantAngleMetricFamily S := by
  obtain ⟨K, hK0, hKb⟩ := exists_deriv_eta_bound
  let c0 : ℝ := scaleC0 S.eps K
  refine ⟨collarMetric S c0, interiorMetric S c0,
    collarMetric_smooth S hK0,
    interiorMetric_smooth S c0,
    fun α θ y hθ hy0 hy1 => collarMetric_symm_posDef S hK0 hKb α hθ hy0 hy1,
    fun γ θ y hθ hy => interiorMetric_symm_posDef S c0 γ hθ hy,
    fun α β θ y _ hy0 hy1 => collarMetric_cc S hK0 α β θ hy0 hy1,
    ?_,
    fun α γ θ y _ hy => collarMetric_ci S c0 α γ θ hy,
    fun α θ y _ hy0 hy1 => collarMetric_tg S hK0 hKb α θ hy0 hy1,
    fun γ θ y _ hy => interiorMetric_tg S c0 γ θ hy,
    fun α θ p t hθ _ => collarMetric_angle S c0 α hθ p t,
    ?_,
    ?_⟩
  · intro γ δ θ y _ hy
    have hφ_diff : DifferentiableAt ℝ (S.iiMap γ δ) (proj2 y) :=
      ((S.iiMap_smooth γ δ).contDiffAt ((S.iiDom_open γ δ).mem_nhds hy)).differentiableAt (by simp)
    rw [jacobian_liftMap3 hφ_diff]
    have hproj : proj2 (liftMap3 (S.iiMap γ δ) y) = S.iiMap γ δ (proj2 y) := by
      ext j; fin_cases j <;> rfl
    have ht2 : liftMap3 (S.iiMap γ δ) y 2 = y 2 := rfl
    unfold interiorMetric
    rw [hproj, ht2, metricPullback_blockDiag3, ← S.iiMetric γ δ (proj2 y) hy]
  · intro α y _ _
    ext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      change S.collarA α ![y 0, sigma S.eps c0 (Real.pi / 2) (y 1) (y 2)] =
        S.collarA α (proj2 y)
      simp [sigma, shiftS_pi_div_two, proj2_eq_vec]
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨2, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ =>
      change sigmaR S.eps c0 (Real.pi / 2) (y 1) (y 2) ^ 2 = 1
      simp [sigmaR, shiftS_pi_div_two]
    | ⟨1, _⟩, ⟨2, _⟩ =>
      change sigmaR S.eps c0 (Real.pi / 2) (y 1) (y 2) *
        sigmaT S.eps c0 (Real.pi / 2) (y 1) (y 2) = 0
      simp [sigmaT, shiftSDeriv_pi_div_two]
    | ⟨2, _⟩, ⟨0, _⟩ => rfl
    | ⟨2, _⟩, ⟨1, _⟩ =>
      change sigmaR S.eps c0 (Real.pi / 2) (y 1) (y 2) *
        sigmaT S.eps c0 (Real.pi / 2) (y 1) (y 2) = 0
      simp [sigmaT, shiftSDeriv_pi_div_two]
    | ⟨2, _⟩, ⟨2, _⟩ =>
      change sigmaT S.eps c0 (Real.pi / 2) (y 1) (y 2) ^ 2 +
        tauDeriv c0 (Real.pi / 2) (y 2) ^ 2 = 1
      simp [sigmaT, shiftSDeriv_pi_div_two, tauDeriv_pi_div_two]
  · intro γ y _
    simp [interiorMetric, tauDeriv_pi_div_two]

/-! ### Part 2: Obstruction for `t`-invariant metrics on `D^2 × ℝ` -/

/-- For a divergence-free smooth vector field `(F0, F1)` on an open neighborhood of the closed
unit disk `D^2`, the outward boundary flux across `S^1` vanishes. -/
private lemma circle_flux_eq_zero_of_div_zero {U : Set (Fin 2 → ℝ)}
    {F0 F1 : (Fin 2 → ℝ) → ℝ}
    (hU : IsOpen U) (hsub : closedUnitDisk ⊆ U)
    (hF0 : ContDiffOn ℝ (⊤ : ℕ∞) F0 U) (hF1 : ContDiffOn ℝ (⊤ : ℕ∞) F1 U)
    (hdiv : ∀ x ∈ closedUnitDisk, pderiv F0 0 x + pderiv F1 1 x = 0) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (F0 ![Real.cos φ, Real.sin φ] * Real.cos φ +
       F1 ![Real.cos φ, Real.sin φ] * Real.sin φ) = 0 := by
  let pt : ℝ → ℝ → (Fin 2 → ℝ) := fun r φ => ![r * Real.cos φ, r * Real.sin φ]
  let h : ℝ → ℝ → ℝ := fun r φ =>
    r * (F0 (pt r φ) * Real.cos φ + F1 (pt r φ) * Real.sin φ)
  let h' : ℝ → ℝ → ℝ := fun r φ =>
    (F0 (pt r φ) * Real.cos φ + F1 (pt r φ) * Real.sin φ) +
    r * ((pderiv F0 0 (pt r φ) * Real.cos φ + pderiv F0 1 (pt r φ) * Real.sin φ) * Real.cos φ +
         (pderiv F1 0 (pt r φ) * Real.cos φ + pderiv F1 1 (pt r φ) * Real.sin φ) * Real.sin φ)
  let flux : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..(2 * Real.pi), h r φ
  have hpt_cont : Continuous (fun q : ℝ × ℝ => pt q.1 q.2) :=
    continuous_pi fun j => by
      fin_cases j
      · exact continuous_fst.mul (Real.continuous_cos.comp continuous_snd)
      · exact continuous_fst.mul (Real.continuous_sin.comp continuous_snd)
  have hopen_pre : IsOpen {q : ℝ × ℝ | pt q.1 q.2 ∈ U} := hU.preimage hpt_cont
  have hpt_mem_disk : ∀ r φ, r ∈ Set.Icc (0 : ℝ) 1 → pt r φ ∈ closedUnitDisk := by
    intro r φ hr
    show (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 ≤ 1
    have hsc := Real.cos_sq_add_sin_sq φ
    have hsq : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * hsc
    rw [hsq]
    nlinarith [hr.1, hr.2]
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧
      ∀ r ∈ Set.Icc (-δ) (1 + δ), ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), pt r φ ∈ U := by
    have hsub_pt : ∀ r ∈ Set.Icc (0 : ℝ) 1,
        ∃ δ > 0, ∀ s ∈ Set.Ioo (r - δ) (r + δ),
          ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), pt s φ ∈ U := by
      intro r hr
      have htube : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          ∃ ε > 0, Metric.ball (r, φ) ε ⊆ {q : ℝ × ℝ | pt q.1 q.2 ∈ U} :=
        fun φ _ => Metric.isOpen_iff.mp hopen_pre (r, φ) (hsub (hpt_mem_disk r φ hr))
      obtain ⟨t, ht_sub, ht_cov⟩ :=
        (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).elim_nhds_subcover
        (fun φ => if hφ : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)
          then Metric.ball φ ((htube φ hφ).choose / 2) else ∅)
        (fun φ hφ => by
          rw [dif_pos hφ]
          exact Metric.isOpen_ball.mem_nhds
            (Metric.mem_ball_self (half_pos (htube φ hφ).choose_spec.1)))
      have hte : t.Nonempty := by
        obtain ⟨ψ, hψt, _⟩ := Set.mem_iUnion₂.mp
          (ht_cov ⟨le_rfl, by positivity⟩)
        exact ⟨ψ, hψt⟩
      let d : ℝ := t.inf' hte (fun φ => if hφ : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)
        then (htube φ hφ).choose / 2 else 1)
      have hd_pos : 0 < d := by
        rw [Finset.lt_inf'_iff]
        intro φ hφt
        have hφ := ht_sub φ hφt
        rw [dif_pos hφ]
        exact half_pos (htube φ hφ).choose_spec.1
      refine ⟨d, hd_pos, fun s hs φ hφ => ?_⟩
      obtain ⟨ψ, hψt, hψb⟩ := Set.mem_iUnion₂.mp (ht_cov hφ)
      have hψ := ht_sub ψ hψt
      rw [dif_pos hψ] at hψb
      have hd_le : d ≤ (htube ψ hψ).choose / 2 := by
        have := Finset.inf'_le (f := fun φ => if hφ : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)
          then (htube φ hφ).choose / 2 else 1) hψt
        rwa [dif_pos hψ] at this
      have hmem_ball : (s, φ) ∈ Metric.ball (r, ψ) (htube ψ hψ).choose := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        constructor
        · rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hs.1, hs.2, hd_le, (htube ψ hψ).choose_spec.1]
        · exact lt_trans (Metric.mem_ball.mp hψb)
            (half_lt_self (htube ψ hψ).choose_spec.1)
      exact (htube ψ hψ).choose_spec.2 hmem_ball
    obtain ⟨t, ht_sub, ht_cov⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhds_subcover
      (fun r => if hr : r ∈ Set.Icc (0 : ℝ) 1
        then Set.Ioo (r - (hsub_pt r hr).choose / 2) (r + (hsub_pt r hr).choose / 2) else ∅)
      (fun r hr => by
        rw [dif_pos hr]
        have hp := (hsub_pt r hr).choose_spec.1
        exact isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    have hte : t.Nonempty := by
      obtain ⟨r, hrt, _⟩ := Set.mem_iUnion₂.mp (ht_cov (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1))
      exact ⟨r, hrt⟩
    let δ : ℝ := t.inf' hte (fun r => if hr : r ∈ Set.Icc (0 : ℝ) 1
      then (hsub_pt r hr).choose / 4 else 1)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro r hrt
      have hr := ht_sub r hrt
      rw [dif_pos hr]
      linarith [(hsub_pt r hr).choose_spec.1]
    refine ⟨δ, hδ_pos, fun s hs φ hφ => ?_⟩
    let s0 : ℝ := max 0 (min 1 s)
    have hs0 : s0 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hss0 : |s - s0| ≤ δ := by
      rw [abs_le]
      rcases le_total s 0 with h0 | h0
      · have : s0 = 0 := by simp [s0, min_eq_right (h0.trans zero_le_one), h0]
        rw [this]; constructor <;> linarith [hs.1]
      · rcases le_total s 1 with h1 | h1
        · have : s0 = s := by simp [s0, min_eq_right h1, h0]
          rw [this]; constructor <;> linarith
        · have : s0 = 1 := by simp [s0, min_eq_left h1]
          rw [this]; constructor <;> linarith [hs.2]
    obtain ⟨r, hrt, hrb⟩ := Set.mem_iUnion₂.mp (ht_cov hs0)
    have hr := ht_sub r hrt
    rw [dif_pos hr] at hrb
    have hδ_le : δ ≤ (hsub_pt r hr).choose / 4 := by
      have := Finset.inf'_le (f := fun r => if hr : r ∈ Set.Icc (0 : ℝ) 1
        then (hsub_pt r hr).choose / 4 else 1) hrt
      rwa [dif_pos hr] at this
    have hsr : s ∈ Set.Ioo (r - (hsub_pt r hr).choose) (r + (hsub_pt r hr).choose) := by
      have := abs_le.mp hss0
      constructor <;> linarith [hrb.1, hrb.2, hδ_le, (hsub_pt r hr).choose_spec.1]
    exact (hsub_pt r hr).choose_spec.2 s hsr φ hφ
  obtain ⟨δ, hδ, hrect⟩ := hex_δ
  let Srect : Set (ℝ × ℝ) := Set.Icc (-δ) (1 + δ) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hSrect_sub : ∀ q ∈ Srect, pt q.1 q.2 ∈ U := fun q hq => hrect q.1 hq.1 q.2 hq.2
  have hpF0_cont : ∀ i : Fin 2, ContinuousOn (pderiv F0 i) U := fun i =>
    (hF0.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hpF1_cont : ∀ i : Fin 2, ContinuousOn (pderiv F1 i) U := fun i =>
    (hF1.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hh'_cont : ContinuousOn (fun q : ℝ × ℝ => h' q.1 q.2) Srect := by
    have h0 := hF0.continuousOn.comp hpt_cont.continuousOn hSrect_sub
    have h1 := hF1.continuousOn.comp hpt_cont.continuousOn hSrect_sub
    have hp00 := (hpF0_cont 0).comp hpt_cont.continuousOn hSrect_sub
    have hp01 := (hpF0_cont 1).comp hpt_cont.continuousOn hSrect_sub
    have hp10 := (hpF1_cont 0).comp hpt_cont.continuousOn hSrect_sub
    have hp11 := (hpF1_cont 1).comp hpt_cont.continuousOn hSrect_sub
    have hc : ContinuousOn (fun q : ℝ × ℝ => Real.cos q.2) Srect :=
      (Real.continuous_cos.comp continuous_snd).continuousOn
    have hs : ContinuousOn (fun q : ℝ × ℝ => Real.sin q.2) Srect :=
      (Real.continuous_sin.comp continuous_snd).continuousOn
    exact ((h0.mul hc).add (h1.mul hs)).add
      (continuous_fst.continuousOn.mul
        ((((hp00.mul hc).add (hp01.mul hs)).mul hc).add
          (((hp10.mul hc).add (hp11.mul hs)).mul hs)))
  have hSrect_ne : Srect.Nonempty := ⟨(0, 0), ⟨by linarith, by linarith⟩, ⟨le_rfl, by positivity⟩⟩
  obtain ⟨qmax, _, hqmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hSrect_ne
    hh'_cont.norm
  let B : ℝ := ‖h' qmax.1 qmax.2‖
  have hchain_r : ∀ r ∈ Set.Icc (-δ) (1 + δ), ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s => h s φ) (h' r φ) r := by
    intro r hr φ hφ
    have hmem : pt r φ ∈ U := hrect r hr φ hφ
    have hd0 : DifferentiableAt ℝ F0 (pt r φ) :=
      (hF0.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)
    have hd1 : DifferentiableAt ℝ F1 (pt r φ) :=
      (hF1.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)
    have hpt_r : HasDerivAt (fun s => pt s φ) ![Real.cos φ, Real.sin φ] r := by
      refine hasDerivAt_pi_fin fun j => ?_
      fin_cases j
      · simpa [pt] using (hasDerivAt_id r).mul_const (Real.cos φ)
      · simpa [pt] using (hasDerivAt_id r).mul_const (Real.sin φ)
    have hvec : ![Real.cos φ, Real.sin φ] =
        Real.cos φ • Pi.single 0 (1 : ℝ) + Real.sin φ • Pi.single 1 (1 : ℝ) := by
      ext j; fin_cases j <;> simp
    have hF0_r : HasDerivAt (fun s => F0 (pt s φ))
        (pderiv F0 0 (pt r φ) * Real.cos φ + pderiv F0 1 (pt r φ) * Real.sin φ) r := by
      have h0 := hd0.hasFDerivAt.comp_hasDerivAt r hpt_r
      rw [hvec, map_add, map_smul, map_smul] at h0
      have heq : Real.cos φ • (fderiv ℝ F0 (pt r φ)) (Pi.single 0 1) +
          Real.sin φ • (fderiv ℝ F0 (pt r φ)) (Pi.single 1 1) =
          pderiv F0 0 (pt r φ) * Real.cos φ + pderiv F0 1 (pt r φ) * Real.sin φ := by
        simp only [pderiv, smul_eq_mul]; ring
      rw [heq] at h0; exact h0
    have hF1_r : HasDerivAt (fun s => F1 (pt s φ))
        (pderiv F1 0 (pt r φ) * Real.cos φ + pderiv F1 1 (pt r φ) * Real.sin φ) r := by
      have h1 := hd1.hasFDerivAt.comp_hasDerivAt r hpt_r
      rw [hvec, map_add, map_smul, map_smul] at h1
      have heq : Real.cos φ • (fderiv ℝ F1 (pt r φ)) (Pi.single 0 1) +
          Real.sin φ • (fderiv ℝ F1 (pt r φ)) (Pi.single 1 1) =
          pderiv F1 0 (pt r φ) * Real.cos φ + pderiv F1 1 (pt r φ) * Real.sin φ := by
        simp only [pderiv, smul_eq_mul]; ring
      rw [heq] at h1; exact h1
    have hprod := (hasDerivAt_id' r).mul
      ((hF0_r.mul_const (Real.cos φ)).add (hF1_r.mul_const (Real.sin φ)))
    rw [one_mul] at hprod
    exact hprod
  have hflux_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt flux 0 r := by
    intro r hr
    rw [Set.uIcc_of_le zero_le_one] at hr
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hball_sub : Metric.ball r δ ⊆ Set.Icc (-δ) (1 + δ) := by
      intro s hs
      have := abs_lt.mp (by rwa [Metric.mem_ball, Real.dist_eq] at hs)
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hh_cont_φ : ∀ s ∈ Set.Icc (-δ) (1 + δ),
        ContinuousOn (fun φ => h s φ) (Set.Icc 0 (2 * Real.pi)) := by
      intro s hs
      have h0 := hF0.continuousOn.comp
        (hpt_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun φ hφ => hrect s hs φ hφ)
      have h1 := hF1.continuousOn.comp
        (hpt_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun φ hφ => hrect s hs φ hφ)
      exact continuousOn_const.mul
        ((h0.mul Real.continuous_cos.continuousOn).add (h1.mul Real.continuous_sin.continuousOn))
    have hsub_u : Set.uIoc 0 (2 * Real.pi) ⊆ Set.Icc 0 (2 * Real.pi) := by
      rw [Set.uIoc_of_le h2pi]; exact Set.Ioc_subset_Icc_self
    have hparam := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := h) (F' := h') (x₀ := r) (s := Metric.ball r δ) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (bound := fun _ => B) (μ := volume)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
      (by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with s hs
        exact ((hh_cont_φ s (hball_sub hs)).mono hsub_u).aestronglyMeasurable measurableSet_uIoc)
      ((hh_cont_φ r ⟨by linarith [hr.1], by linarith [hr.2]⟩).intervalIntegrable_of_Icc h2pi)
      (by
        have hcont : ContinuousOn (fun φ => h' r φ) (Set.Icc 0 (2 * Real.pi)) :=
          hh'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun φ hφ => ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hφ⟩)
        exact (hcont.mono hsub_u).aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun φ hφ s hs =>
        isMaxOn_iff.mp hqmax (s, φ) ⟨hball_sub hs, hsub_u hφ⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun φ hφ s hs =>
        hchain_r s (hball_sub hs) φ (hsub_u hφ))
    let anti : ℝ → ℝ := fun φ => F0 (pt r φ) * Real.sin φ - F1 (pt r φ) * Real.cos φ
    have hanti : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt anti (h' r φ) φ := by
      intro φ _
      have hmemD : pt r φ ∈ closedUnitDisk := hpt_mem_disk r φ hr
      have hmem : pt r φ ∈ U := hsub hmemD
      have hd0 : DifferentiableAt ℝ F0 (pt r φ) :=
        (hF0.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)
      have hd1 : DifferentiableAt ℝ F1 (pt r φ) :=
        (hF1.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)
      have hpt_φ : HasDerivAt (fun ψ => pt r ψ) ![-(r * Real.sin φ), r * Real.cos φ] φ := by
        refine hasDerivAt_pi_fin fun j => ?_
        fin_cases j
        · simpa [pt, mul_neg] using (Real.hasDerivAt_cos φ).const_mul r
        · simpa [pt] using (Real.hasDerivAt_sin φ).const_mul r
      have hvec : ![-(r * Real.sin φ), r * Real.cos φ] =
          (-(r * Real.sin φ)) • Pi.single 0 (1 : ℝ) +
          (r * Real.cos φ) • Pi.single 1 (1 : ℝ) := by
        ext j; fin_cases j <;> simp
      have hF0_φ : HasDerivAt (fun ψ => F0 (pt r ψ))
          (pderiv F0 0 (pt r φ) * (-(r * Real.sin φ)) +
           pderiv F0 1 (pt r φ) * (r * Real.cos φ)) φ := by
        have h0 := hd0.hasFDerivAt.comp_hasDerivAt φ hpt_φ
        rw [hvec, map_add, map_smul, map_smul] at h0
        have heq : (-(r * Real.sin φ)) • (fderiv ℝ F0 (pt r φ)) (Pi.single 0 1) +
            (r * Real.cos φ) • (fderiv ℝ F0 (pt r φ)) (Pi.single 1 1) =
            pderiv F0 0 (pt r φ) * (-(r * Real.sin φ)) +
            pderiv F0 1 (pt r φ) * (r * Real.cos φ) := by
          simp only [pderiv, smul_eq_mul]; ring
        rw [heq] at h0; exact h0
      have hF1_φ : HasDerivAt (fun ψ => F1 (pt r ψ))
          (pderiv F1 0 (pt r φ) * (-(r * Real.sin φ)) +
           pderiv F1 1 (pt r φ) * (r * Real.cos φ)) φ := by
        have h1 := hd1.hasFDerivAt.comp_hasDerivAt φ hpt_φ
        rw [hvec, map_add, map_smul, map_smul] at h1
        have heq : (-(r * Real.sin φ)) • (fderiv ℝ F1 (pt r φ)) (Pi.single 0 1) +
            (r * Real.cos φ) • (fderiv ℝ F1 (pt r φ)) (Pi.single 1 1) =
            pderiv F1 0 (pt r φ) * (-(r * Real.sin φ)) +
            pderiv F1 1 (pt r φ) * (r * Real.cos φ) := by
          simp only [pderiv, smul_eq_mul]; ring
        rw [heq] at h1; exact h1
      have hd_anti := (hF0_φ.mul (Real.hasDerivAt_sin φ)).sub
        (hF1_φ.mul (Real.hasDerivAt_cos φ))
      have hdiv0 : r * (pderiv F0 0 (pt r φ) + pderiv F1 1 (pt r φ)) = 0 := by
        rw [hdiv (pt r φ) hmemD, mul_zero]
      have halg : (pderiv F0 0 (pt r φ) * (-(r * Real.sin φ)) +
            pderiv F0 1 (pt r φ) * (r * Real.cos φ)) * Real.sin φ +
          F0 (pt r φ) * Real.cos φ -
          ((pderiv F1 0 (pt r φ) * (-(r * Real.sin φ)) +
            pderiv F1 1 (pt r φ) * (r * Real.cos φ)) * Real.cos φ +
           F1 (pt r φ) * (-Real.sin φ)) = h' r φ := by
        have hdiff : ((pderiv F0 0 (pt r φ) * (-(r * Real.sin φ)) +
              pderiv F0 1 (pt r φ) * (r * Real.cos φ)) * Real.sin φ +
            F0 (pt r φ) * Real.cos φ -
            ((pderiv F1 0 (pt r φ) * (-(r * Real.sin φ)) +
              pderiv F1 1 (pt r φ) * (r * Real.cos φ)) * Real.cos φ +
             F1 (pt r φ) * (-Real.sin φ))) - h' r φ =
            -(r * (pderiv F0 0 (pt r φ) + pderiv F1 1 (pt r φ))) *
              (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by
          dsimp only [h']; ring
        rw [hdiv0, neg_zero, zero_mul] at hdiff
        linarith
      rw [halg] at hd_anti
      exact hd_anti
    have hint0 : ∫ φ in (0 : ℝ)..(2 * Real.pi), h' r φ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hparam.1]
      have hpt2pi : pt r (2 * Real.pi) = pt r 0 := by
        ext j; fin_cases j <;> simp [pt, Real.cos_two_pi, Real.sin_two_pi]
      simp [anti, hpt2pi, Real.sin_two_pi, Real.cos_two_pi]
    have hd_flux := hparam.2
    rw [hint0] at hd_flux
    exact hd_flux
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hflux_deriv intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hftc
  have hf0 : flux 0 = 0 := by simp [flux, h]
  have hf1 : flux 1 = ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (F0 ![Real.cos φ, Real.sin φ] * Real.cos φ +
       F1 ![Real.cos φ, Real.sin φ] * Real.sin φ) := by
    simp [flux, h, pt]
  linarith

/-- Proof of Part 2: no `t`-invariant smooth Riemannian metric on `D^2 × ℝ` has totally geodesic
horizontal slices meeting `∂D^2 × ℝ` at constant angle `θ ∈ (0, π) \ {π / 2}`. -/
private lemma noTInvariantDiskMetric_proof : NoTInvariantDiskMetric := by
  intro U G θ hU hsub hG hspd hθ htg hang
  let p : (Fin 2 → ℝ) → ℝ := fun x => G x 0 0
  let q : (Fin 2 → ℝ) → ℝ := fun x => G x 0 1
  let s : (Fin 2 → ℝ) → ℝ := fun x => G x 1 1
  let b0 : (Fin 2 → ℝ) → ℝ := fun x => G x 0 2
  let b1 : (Fin 2 → ℝ) → ℝ := fun x => G x 1 2
  let D : (Fin 2 → ℝ) → ℝ := fun x => p x * s x - q x ^ 2
  have hGij : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => G x i j) U :=
    fun i j => (contDiffOn_pi.mp ((contDiffOn_pi.mp hG) i)) j
  have hsym : ∀ x ∈ U, G x 1 0 = G x 0 1 ∧ G x 2 0 = G x 0 2 ∧ G x 2 1 = G x 1 2 :=
    fun x hx => ⟨(hspd x hx).1 1 0, (hspd x hx).1 2 0, (hspd x hx).1 2 1⟩
  have hD_pos : ∀ x ∈ U, 0 < D x := by
    intro x hx
    have hpd := (hspd x hx).2
    have hps := hsym x hx
    have hp_pos : 0 < G x 0 0 := by
      have he1 := vec3_eval 1 0 0
      have hne : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := by
        intro h0; have := congrFun h0 0; norm_num at this
      have := hpd ![1, 0, 0] hne
      simp only [Fin.sum_univ_three, he1, zero_mul, mul_zero, add_zero, one_mul, mul_one] at this
      exact this
    let v : Fin 3 → ℝ := ![-G x 0 1, G x 0 0, 0]
    have hv_ev := vec3_eval (-G x 0 1) (G x 0 0) 0
    have hv_ne : v ≠ 0 := by
      intro h0
      have : G x 0 0 = 0 := congrFun h0 1
      linarith
    have hv_pos := hpd v hv_ne
    have hcalc : ∑ i : Fin 3, ∑ j : Fin 3, v i * G x i j * v j = G x 0 0 * D x := by
      simp only [Fin.sum_univ_three, v, hv_ev, hps.1, zero_mul, mul_zero, add_zero]
      dsimp only [D, p, q, s]; ring
    rw [hcalc] at hv_pos
    nlinarith
  let V0 : (Fin 2 → ℝ) → ℝ := fun x => (s x * b0 x - q x * b1 x) / D x
  let V1 : (Fin 2 → ℝ) → ℝ := fun x => (-q x * b0 x + p x * b1 x) / D x
  let F0 : (Fin 2 → ℝ) → ℝ := fun x => Real.sqrt (D x) * V0 x
  let F1 : (Fin 2 → ℝ) → ℝ := fun x => Real.sqrt (D x) * V1 x
  have hD_sm : ContDiffOn ℝ (⊤ : ℕ∞) D U :=
    ((hGij 0 0).mul (hGij 1 1)).sub ((hGij 0 1).pow 2)
  have hsqrtD_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Real.sqrt (D x)) U :=
    hD_sm.sqrt (fun x hx => (hD_pos x hx).ne')
  have hV0_sm : ContDiffOn ℝ (⊤ : ℕ∞) V0 U :=
    (((hGij 1 1).mul (hGij 0 2)).sub ((hGij 0 1).mul (hGij 1 2))).div hD_sm
      (fun x hx => (hD_pos x hx).ne')
  have hV1_sm : ContDiffOn ℝ (⊤ : ℕ∞) V1 U :=
    ((((hGij 0 1).neg.mul (hGij 0 2))).add ((hGij 0 0).mul (hGij 1 2))).div hD_sm
      (fun x hx => (hD_pos x hx).ne')
  have hF0_sm : ContDiffOn ℝ (⊤ : ℕ∞) F0 U := hsqrtD_sm.mul hV0_sm
  have hF1_sm : ContDiffOn ℝ (⊤ : ℕ∞) F1 U := hsqrtD_sm.mul hV1_sm
  have hHV : ∀ x ∈ U,
      G x 0 0 * V0 x + G x 0 1 * V1 x = G x 0 2 ∧
      G x 0 1 * V0 x + G x 1 1 * V1 x = G x 1 2 := by
    intro x hx
    have hDne : D x ≠ 0 := (hD_pos x hx).ne'
    constructor <;> (dsimp only [V0, V1]; field_simp [hDne]; dsimp only [D, p, q, s, b0, b1]; ring)
  -- Step 1: div F = 0 on D^2 from the totally geodesic condition at t = 0
  have hdiv : ∀ x ∈ closedUnitDisk, pderiv F0 0 x + pderiv F1 1 x = 0 := by
    intro x hxD
    have hxU : x ∈ U := hsub hxD
    have hDpos : 0 < D x := hD_pos x hxU
    have hDne : D x ≠ 0 := hDpos.ne'
    have hsq_pos : 0 < Real.sqrt (D x) := Real.sqrt_pos.mpr hDpos
    have hps := hsym x hxU
    have hdiff_ij : ∀ a b : Fin 3, DifferentiableAt ℝ (fun u => G u a b) x :=
      fun a b => ((hGij a b).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
    have hdiff_D : DifferentiableAt ℝ D x :=
      (hD_sm.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
    have hdiff_sq : DifferentiableAt ℝ (fun u => Real.sqrt (D u)) x :=
      (hsqrtD_sm.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
    have hdiff_V0 : DifferentiableAt ℝ V0 x :=
      (hV0_sm.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
    have hdiff_V1 : DifferentiableAt ℝ V1 x :=
      (hV1_sm.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
    let y : Fin 3 → ℝ := ![x 0, x 1, 0]
    have hpy : proj2 y = x := by ext j; fin_cases j <;> rfl
    let n : Fin 3 → ℝ := ![-V0 x, -V1 x, 1]
    have htg_y := htg x hxD 0 n
      (by
        change ∑ j : Fin 3, G (proj2 y) 0 j * n j = 0
        rw [hpy, Fin.sum_univ_three]
        have := (hHV x hxU).1
        show G x 0 0 * (-V0 x) + G x 0 1 * (-V1 x) + G x 0 2 * 1 = 0
        linarith)
      (by
        change ∑ j : Fin 3, G (proj2 y) 1 j * n j = 0
        rw [hpy, Fin.sum_univ_three, hps.1]
        have := (hHV x hxU).2
        show G x 0 1 * (-V0 x) + G x 1 1 * (-V1 x) + G x 1 2 * 1 = 0
        linarith)
    have hpd_lift : ∀ a b : Fin 3, ∀ k : Fin 2,
        pderiv (fun z => G (proj2 z) a b) k.castSucc y = pderiv (fun u => G u a b) k x := by
      intro a b k
      have h := (pderiv_comp_proj2 (f := fun u => G u a b) (x := y)
        (by rw [hpy]; exact hdiff_ij a b)).1 k
      rwa [hpy] at h
    have hpd_lift2 : ∀ a b : Fin 3, pderiv (fun z => G (proj2 z) a b) 2 y = 0 := by
      intro a b
      exact (pderiv_comp_proj2 (f := fun u => G u a b) (x := y)
        (by rw [hpy]; exact hdiff_ij a b)).2
    have heq_G10 : ∀ k : Fin 2,
        pderiv (fun u => G u 1 0) k x = pderiv (fun u => G u 0 1) k x := by
      intro k
      refine pderiv_congr_of_eventuallyEq ?_
      rw [Filter.eventuallyEq_iff_exists_mem]
      exact ⟨U, hU.mem_nhds hxU, fun u hu => (hspd u hu).1 1 0⟩
    have hK00 : (-V0 x) * pderiv (fun u => G u 0 0) 0 x +
        (-V1 x) * (2 * pderiv (fun u => G u 0 1) 0 x - pderiv (fun u => G u 0 0) 1 x) +
        2 * pderiv (fun u => G u 0 2) 0 x = 0 := by
      have h0 := htg_y 0 0
      change ∑ m : Fin 3, n m *
        (pderiv (fun z => G (proj2 z) 0 m) 0 y +
         pderiv (fun z => G (proj2 z) 0 m) 0 y -
         pderiv (fun z => G (proj2 z) 0 0) m y) = 0 at h0
      rw [Fin.sum_univ_three] at h0
      have h00 : pderiv (fun z => G (proj2 z) 0 0) 0 y = pderiv (fun u => G u 0 0) 0 x :=
        hpd_lift 0 0 0
      have h01 : pderiv (fun z => G (proj2 z) 0 1) 0 y = pderiv (fun u => G u 0 1) 0 x :=
        hpd_lift 0 1 0
      have h001 : pderiv (fun z => G (proj2 z) 0 0) 1 y = pderiv (fun u => G u 0 0) 1 x :=
        hpd_lift 0 0 1
      have h02 : pderiv (fun z => G (proj2 z) 0 2) 0 y = pderiv (fun u => G u 0 2) 0 x :=
        hpd_lift 0 2 0
      have h002 : pderiv (fun z => G (proj2 z) 0 0) 2 y = 0 := hpd_lift2 0 0
      change (-V0 x) * _ + (-V1 x) * _ + (1 : ℝ) * _ = 0 at h0
      rw [h00, h01, h001, h02, h002] at h0
      linarith
    have hK01 : (-V0 x) * pderiv (fun u => G u 0 0) 1 x +
        (-V1 x) * pderiv (fun u => G u 1 1) 0 x +
        (pderiv (fun u => G u 1 2) 0 x + pderiv (fun u => G u 0 2) 1 x) = 0 := by
      have h0 := htg_y 0 1
      change ∑ m : Fin 3, n m *
        (pderiv (fun z => G (proj2 z) 1 m) 0 y +
         pderiv (fun z => G (proj2 z) 0 m) 1 y -
         pderiv (fun z => G (proj2 z) 0 1) m y) = 0 at h0
      rw [Fin.sum_univ_three] at h0
      have ha1 : pderiv (fun z => G (proj2 z) 1 0) 0 y = pderiv (fun u => G u 1 0) 0 x :=
        hpd_lift 1 0 0
      have ha2 : pderiv (fun z => G (proj2 z) 0 0) 1 y = pderiv (fun u => G u 0 0) 1 x :=
        hpd_lift 0 0 1
      have ha3 : pderiv (fun z => G (proj2 z) 0 1) 0 y = pderiv (fun u => G u 0 1) 0 x :=
        hpd_lift 0 1 0
      have hb1 : pderiv (fun z => G (proj2 z) 1 1) 0 y = pderiv (fun u => G u 1 1) 0 x :=
        hpd_lift 1 1 0
      have hb2 : pderiv (fun z => G (proj2 z) 0 1) 1 y = pderiv (fun u => G u 0 1) 1 x :=
        hpd_lift 0 1 1
      have hc1 : pderiv (fun z => G (proj2 z) 1 2) 0 y = pderiv (fun u => G u 1 2) 0 x :=
        hpd_lift 1 2 0
      have hc2 : pderiv (fun z => G (proj2 z) 0 2) 1 y = pderiv (fun u => G u 0 2) 1 x :=
        hpd_lift 0 2 1
      have hc3 : pderiv (fun z => G (proj2 z) 0 1) 2 y = 0 := hpd_lift2 0 1
      change (-V0 x) * _ + (-V1 x) * _ + (1 : ℝ) * _ = 0 at h0
      rw [ha1, ha2, ha3, hb1, hb2, hc1, hc2, hc3, heq_G10 0] at h0
      linarith
    have hK11 : (-V0 x) * (2 * pderiv (fun u => G u 0 1) 1 x - pderiv (fun u => G u 1 1) 0 x) +
        (-V1 x) * pderiv (fun u => G u 1 1) 1 x +
        2 * pderiv (fun u => G u 1 2) 1 x = 0 := by
      have h0 := htg_y 1 1
      change ∑ m : Fin 3, n m *
        (pderiv (fun z => G (proj2 z) 1 m) 1 y +
         pderiv (fun z => G (proj2 z) 1 m) 1 y -
         pderiv (fun z => G (proj2 z) 1 1) m y) = 0 at h0
      rw [Fin.sum_univ_three] at h0
      have h10 : pderiv (fun z => G (proj2 z) 1 0) 1 y = pderiv (fun u => G u 1 0) 1 x :=
        hpd_lift 1 0 1
      have h110 : pderiv (fun z => G (proj2 z) 1 1) 0 y = pderiv (fun u => G u 1 1) 0 x :=
        hpd_lift 1 1 0
      have h11 : pderiv (fun z => G (proj2 z) 1 1) 1 y = pderiv (fun u => G u 1 1) 1 x :=
        hpd_lift 1 1 1
      have h12 : pderiv (fun z => G (proj2 z) 1 2) 1 y = pderiv (fun u => G u 1 2) 1 x :=
        hpd_lift 1 2 1
      have h112 : pderiv (fun z => G (proj2 z) 1 1) 2 y = 0 := hpd_lift2 1 1
      change (-V0 x) * _ + (-V1 x) * _ + (1 : ℝ) * _ = 0 at h0
      rw [h10, h110, h11, h12, h112, heq_G10 1] at h0
      linarith
    have hdb0 : ∀ k : Fin 2, pderiv (fun u => G u 0 2) k x =
        pderiv (fun u => G u 0 0) k x * V0 x + G x 0 0 * pderiv V0 k x +
        pderiv (fun u => G u 0 1) k x * V1 x + G x 0 1 * pderiv V1 k x := by
      intro k
      have hev : (fun u => G u 0 2) =ᶠ[𝓝 x] fun u => G u 0 0 * V0 u + G u 0 1 * V1 u := by
        rw [Filter.eventuallyEq_iff_exists_mem]
        exact ⟨U, hU.mem_nhds hxU, fun u hu => (hHV u hu).1.symm⟩
      rw [pderiv_congr_of_eventuallyEq hev,
        pderiv_add (f := fun u => G u 0 0 * V0 u) (g := fun u => G u 0 1 * V1 u)
          ((hdiff_ij 0 0).mul hdiff_V0) ((hdiff_ij 0 1).mul hdiff_V1),
        pderiv_mul (hdiff_ij 0 0) hdiff_V0, pderiv_mul (hdiff_ij 0 1) hdiff_V1]
      ring
    have hdb1 : ∀ k : Fin 2, pderiv (fun u => G u 1 2) k x =
        pderiv (fun u => G u 0 1) k x * V0 x + G x 0 1 * pderiv V0 k x +
        pderiv (fun u => G u 1 1) k x * V1 x + G x 1 1 * pderiv V1 k x := by
      intro k
      have hev : (fun u => G u 1 2) =ᶠ[𝓝 x] fun u => G u 0 1 * V0 u + G u 1 1 * V1 u := by
        rw [Filter.eventuallyEq_iff_exists_mem]
        exact ⟨U, hU.mem_nhds hxU, fun u hu => (hHV u hu).2.symm⟩
      rw [pderiv_congr_of_eventuallyEq hev,
        pderiv_add (f := fun u => G u 0 1 * V0 u) (g := fun u => G u 1 1 * V1 u)
          ((hdiff_ij 0 1).mul hdiff_V0) ((hdiff_ij 1 1).mul hdiff_V1),
        pderiv_mul (hdiff_ij 0 1) hdiff_V0, pderiv_mul (hdiff_ij 1 1) hdiff_V1]
      ring
    have hdD : ∀ k : Fin 2, pderiv D k x =
        pderiv (fun u => G u 0 0) k x * G x 1 1 + G x 0 0 * pderiv (fun u => G u 1 1) k x -
        2 * G x 0 1 * pderiv (fun u => G u 0 1) k x := by
      intro k
      have heq : D = fun u => G u 0 0 * G u 1 1 - G u 0 1 * G u 0 1 := by
        ext u; dsimp only [D, p, q, s]; ring
      rw [heq,
        pderiv_sub (f := fun u => G u 0 0 * G u 1 1) (g := fun u => G u 0 1 * G u 0 1)
          ((hdiff_ij 0 0).mul (hdiff_ij 1 1)) ((hdiff_ij 0 1).mul (hdiff_ij 0 1)),
        pderiv_mul (hdiff_ij 0 0) (hdiff_ij 1 1), pderiv_mul (hdiff_ij 0 1) (hdiff_ij 0 1)]
      ring
    have hdsq : ∀ k : Fin 2, pderiv (fun u => Real.sqrt (D u)) k x =
        pderiv D k x / (2 * Real.sqrt (D x)) := by
      intro k
      have h1 := (Real.hasDerivAt_sqrt hDne).comp_hasFDerivAt x hdiff_D.hasFDerivAt
      change (fderiv ℝ (Real.sqrt ∘ D) x) (Pi.single k 1) = _
      rw [h1.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      change 1 / (2 * Real.sqrt (D x)) * pderiv D k x = _
      ring
    have hkill00 : V0 x * pderiv (fun u => G u 0 0) 0 x + V1 x * pderiv (fun u => G u 0 0) 1 x +
        2 * G x 0 0 * pderiv V0 0 x + 2 * G x 0 1 * pderiv V1 0 x = 0 := by
      linear_combination hK00 - 2 * hdb0 0
    have hkill01 : V0 x * pderiv (fun u => G u 0 1) 0 x + V1 x * pderiv (fun u => G u 0 1) 1 x +
        G x 0 1 * pderiv V0 0 x + G x 1 1 * pderiv V1 0 x +
        G x 0 0 * pderiv V0 1 x + G x 0 1 * pderiv V1 1 x = 0 := by
      linear_combination hK01 - hdb1 0 - hdb0 1
    have hkill11 : V0 x * pderiv (fun u => G u 1 1) 0 x + V1 x * pderiv (fun u => G u 1 1) 1 x +
        2 * G x 0 1 * pderiv V0 1 x + 2 * G x 1 1 * pderiv V1 1 x = 0 := by
      linear_combination hK11 - 2 * hdb1 1
    have htr : V0 x * pderiv D 0 x + V1 x * pderiv D 1 x +
        2 * D x * (pderiv V0 0 x + pderiv V1 1 x) = 0 := by
      rw [hdD 0, hdD 1]
      dsimp only [D, p, q, s]
      linear_combination G x 1 1 * hkill00 - 2 * G x 0 1 * hkill01 + G x 0 0 * hkill11
    show pderiv (fun u => Real.sqrt (D u) * V0 u) 0 x +
      pderiv (fun u => Real.sqrt (D u) * V1 u) 1 x = 0
    rw [pderiv_mul hdiff_sq hdiff_V0, pderiv_mul hdiff_sq hdiff_V1, hdsq 0, hdsq 1]
    have hsq2 : Real.sqrt (D x) * Real.sqrt (D x) = D x := Real.mul_self_sqrt hDpos.le
    field_simp [hsq_pos.ne']
    linear_combination htr + 2 * (pderiv V0 0 x + pderiv V1 1 x) * hsq2
  -- Step 2: Boundary flux vanishes
  have hflux0 := circle_flux_eq_zero_of_div_zero hU hsub hF0_sm hF1_sm hdiv
  -- Step 3: Contact angle forces x · F(x) to have constant strict sign -cos θ on S^1
  have hsign : ∀ x : Fin 2 → ℝ, x 0 ^ 2 + x 1 ^ 2 = 1 →
      ∃ cpos : ℝ, 0 < cpos ∧ x 0 * F0 x + x 1 * F1 x = -cpos * Real.cos θ := by
    intro x hx
    have hxU : x ∈ U := hsub (by show x 0 ^ 2 + x 1 ^ 2 ≤ 1; linarith)
    have hps := hsym x hxU
    obtain ⟨nT, nB, hT0, hT1, _hTnorm, hT2, hB2, hBtan, hBnorm, hBout, hang_eq⟩ := hang x hx
    have hT_rel : nT 0 = -(nT 2) * V0 x ∧ nT 1 = -(nT 2) * V1 x := by
      rw [Fin.sum_univ_three] at hT0 hT1
      rw [hps.1] at hT1
      have hv0 := (hHV x hxU).1
      have hv1 := (hHV x hxU).2
      have hDne : D x ≠ 0 := (hD_pos x hxU).ne'
      have he0 : G x 0 0 * (nT 0 + nT 2 * V0 x) + G x 0 1 * (nT 1 + nT 2 * V1 x) = 0 := by
        linear_combination hT0 + nT 2 * hv0
      have he1 : G x 0 1 * (nT 0 + nT 2 * V0 x) + G x 1 1 * (nT 1 + nT 2 * V1 x) = 0 := by
        linear_combination hT1 + nT 2 * hv1
      have hd0 : D x * (nT 0 + nT 2 * V0 x) = 0 := by
        dsimp only [D, p, q, s]; linear_combination G x 1 1 * he0 - G x 0 1 * he1
      have hd1 : D x * (nT 1 + nT 2 * V1 x) = 0 := by
        dsimp only [D, p, q, s]; linear_combination -G x 0 1 * he0 + G x 0 0 * he1
      exact ⟨by linarith [(mul_eq_zero.mp hd0).resolve_left hDne],
        by linarith [(mul_eq_zero.mp hd1).resolve_left hDne]⟩
    let gB0 : ℝ := ∑ j : Fin 3, G x 0 j * nB j
    let gB1 : ℝ := ∑ j : Fin 3, G x 1 j * nB j
    have horth : (-x 1) * gB0 + x 0 * gB1 = 0 := by
      have h := hBtan ![-x 1, x 0] (by simp; ring)
      simp only [Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      simpa [gB0, gB1, Finset.mul_sum, mul_assoc] using h
    let α : ℝ := x 0 * gB0 + x 1 * gB1
    have hgB : gB0 = α * x 0 ∧ gB1 = α * x 1 := by
      constructor
      · dsimp only [α]; linear_combination -gB0 * hx - x 1 * horth
      · dsimp only [α]; linear_combination -gB1 * hx + x 0 * horth
    have hα_pos : 0 < α := by
      have hbn : nB 0 * gB0 + nB 1 * gB1 = 1 := by
        have h1 : ∑ i : Fin 3, ∑ j : Fin 3, nB i * G x i j * nB j =
            nB 0 * gB0 + nB 1 * gB1 + nB 2 * (∑ j : Fin 3, G x 2 j * nB j) := by
          dsimp only [gB0, gB1]; simp [Fin.sum_univ_three]; ring
        rw [hB2, mul_zero, add_zero] at h1
        linarith
      rw [hgB.1, hgB.2] at hbn
      have : α * (nB 0 * x 0 + nB 1 * x 1) = 1 := by linarith
      nlinarith [hBout]
    have hpair : -(nT 2) * α * (x 0 * V0 x + x 1 * V1 x) = Real.cos θ := by
      have h1 : ∑ i : Fin 3, ∑ j : Fin 3, nT i * G x i j * nB j =
          nT 0 * gB0 + nT 1 * gB1 + nT 2 * (∑ j : Fin 3, G x 2 j * nB j) := by
        dsimp only [gB0, gB1]; simp [Fin.sum_univ_three]; ring
      rw [hB2, mul_zero, add_zero, hT_rel.1, hT_rel.2, hgB.1, hgB.2] at h1
      linarith [h1, hang_eq]
    have hsqD : 0 < Real.sqrt (D x) := Real.sqrt_pos.mpr (hD_pos x hxU)
    refine ⟨Real.sqrt (D x) / (nT 2 * α), by positivity, ?_⟩
    have hprod : nT 2 * α ≠ 0 := mul_ne_zero hT2.ne' hα_pos.ne'
    dsimp only [F0, F1]
    rw [← hpair]
    field_simp [hprod]
  -- Step 4: Conclude cos θ = 0, hence θ = π / 2
  let fl : ℝ → ℝ := fun φ =>
    F0 ![Real.cos φ, Real.sin φ] * Real.cos φ +
    F1 ![Real.cos φ, Real.sin φ] * Real.sin φ
  have hfl_cont : ContinuousOn fl (Set.Icc 0 (2 * Real.pi)) := by
    have hcirc : ContinuousOn (fun φ => ![Real.cos φ, Real.sin φ]) (Set.Icc 0 (2 * Real.pi)) :=
      (continuous_pi fun j => by
        fin_cases j
        · exact Real.continuous_cos
        · exact Real.continuous_sin).continuousOn
    have hmaps : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ![Real.cos φ, Real.sin φ] ∈ U :=
      fun φ _ => hsub (by
        show Real.cos φ ^ 2 + Real.sin φ ^ 2 ≤ 1
        rw [Real.cos_sq_add_sin_sq])
    exact ((hF0_sm.continuousOn.comp hcirc hmaps).mul Real.continuous_cos.continuousOn).add
      ((hF1_sm.continuousOn.comp hcirc hmaps).mul Real.continuous_sin.continuousOn)
  have hcos0 : Real.cos θ = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos_pt : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 < fl φ := by
        intro φ _
        obtain ⟨c, hc, heq⟩ := hsign ![Real.cos φ, Real.sin φ] (Real.cos_sq_add_sin_sq φ)
        dsimp only [fl]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at heq
        nlinarith
      have hpos_int : 0 < ∫ φ in (0 : ℝ)..(2 * Real.pi), fl φ :=
        intervalIntegral.integral_pos (by positivity) hfl_cont
          (fun φ hφ => (hpos_pt φ (Set.Ioc_subset_Icc_self hφ)).le)
          ⟨0, ⟨le_rfl, by positivity⟩, hpos_pt 0 ⟨le_rfl, by positivity⟩⟩
      exact hpos_int.ne' hflux0
    · have hneg_pt : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 < -fl φ := by
        intro φ _
        obtain ⟨c, hc, heq⟩ := hsign ![Real.cos φ, Real.sin φ] (Real.cos_sq_add_sin_sq φ)
        dsimp only [fl]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at heq
        nlinarith
      have hpos_int : 0 < ∫ φ in (0 : ℝ)..(2 * Real.pi), (-fl φ) :=
        intervalIntegral.integral_pos (by positivity) hfl_cont.neg
          (fun φ hφ => (hneg_pt φ (Set.Ioc_subset_Icc_self hφ)).le)
          ⟨0, ⟨le_rfl, by positivity⟩, hneg_pt 0 ⟨le_rfl, by positivity⟩⟩
      rw [intervalIntegral.integral_neg] at hpos_int
      linarith
  exact Real.injOn_cos ⟨hθ.1.le, hθ.2.le⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (hcos0.trans Real.cos_pi_div_two.symm)

end OMA.S_mo_333343.Proof

theorem OMA.solution : type_of% @OMA.S_mo_333343.main :=
  ⟨OMA.S_mo_333343.Proof.hasConstantAngleMetricFamily_of_collared,
   OMA.S_mo_333343.Proof.noTInvariantDiskMetric_proof⟩
