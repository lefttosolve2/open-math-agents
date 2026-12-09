import OMAStatements.S_mo_458801
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Instances.Matrix

/-!
# Solution to MathOverflow 458801: Dirichlet-to-Neumann map is analytic

Source: https://mathoverflow.net/questions/458801
Author: Eduardo Longa (2023-11-21)

We prove that the answer is **YES**: for every compact smooth manifold with boundary `M^n`
(`n ≥ 2`), every open parameter set `I ⊆ ℝ`, every real-analytic `1`-parameter family
`I ∋ t ↦ g_t` of smooth Riemannian metrics on `M`, and every boundary datum `u ∈ H^{1/2}(∂M)`, the
map `t ↦ DN_t(u) ∈ H^{-1/2}(∂M)` is real-analytic on `I`.

## Proof outline

1. **Fiberwise inner-product & cometric identities**: Gram–Schmidt constructs a `g_{t₁}(x)`-ONB of
   every tangent space `T_x M`, expressing both the cometric `g_t(x)⁻¹(α, β)` and the Riemannian
   volume-element ratio `dV_{g_t} / dV_{g_{t₁}}(x) = √(det M_t(x))` through the symmetric positive
   definite transition matrix `M_t(x) = [g_t(x)(b_i, b_j)]`.
2. **Riemannian volume gluing & chart-cube estimates**: using invariance of the half-space interior
   under smooth boundary-chart transitions and the Jacobian change-of-variables theorem, we show
   that `riemannianVolume n q` restricts to `chartVolume n q e` on every atlas chart `e`, is a
   finite Borel measure satisfying `dV_{g_t} = √(det M_t) dV_{g_{t₁}}`, yields uniformly comparable
   continuous Dirichlet energy integrands across all `t ∈ I`, and admits a finite cover of compact
   `M` by coordinate boxes controlling both `L²` and `H¹` norms.
3. **Rellich compactness & coercivity**: sharp `n`-dimensional subcube Poincaré averaging and
   diagonal subsequence extraction establish `H¹(M) ↪↪ L²(M)`, implying uniform coercivity of
   `E_{t₀}` (and hence of every `E_t`, `t ∈ I`) on the orthogonal complement `W = Zᗮ` of the
   `t`-independent energy kernel `Z = {φ ∈ H¹₀(M) : E_{t₀}(φ, φ) = 0}` inside `H¹₀(M)`. Thus the
   Riesz operator `R_t : W →L[ℝ] W` of `E_t|_W` is invertible for every `t ∈ I`.
4. **Uniform Banach-algebra analyticity of the Dirichlet forms `t ↦ E_t`**: in the unital Banach
   algebra `ℓ^∞(M; Mat_n(ℝ))`, `t ↦ M_t` is real-analytic near `t₁` with `M_{t₁} = I_n`, so
   `t ↦ √(det M_t) M_t⁻¹` is real-analytic by Banach-algebra inversion and `exp((1/2) log(1 + ·))`.
   Termwise integration of the resulting uniformly bounded measurable Taylor coefficients and
   continuous bilinear extension from `C^∞(M)` prove `AnalyticOnNhd ℝ E I` in
   `H¹(M) →L[ℝ] H¹(M) →L[ℝ] ℝ`.
5. **Real-analyticity of harmonic extensions & `t ↦ DN_t(u)`**: by Banach-algebra inversion on
   `W →L[ℝ] W`, `t ↦ R_t⁻¹` is real-analytic on `I`, so for any fixed lift `U ∈ H¹(M)` with
   `Tr U = u`, the harmonic extension `û_t = U - R_t⁻¹(E_t(U, ·)|_W)` and the linear functional
   `Q_t = E_t(û_t, ·) ∈ H¹(M)*` are real-analytic on `I`. Every Taylor coefficient of `Q_t`
   annihilates `ker Tr = H¹₀(M)`, so factoring through `Tr` with the Banach Open Mapping constant
   gives a convergent power series for `t ↦ DN_t(u)` in `H^{-1/2}(∂M)` around every `t₁ ∈ I`.
-/

noncomputable section

open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix NNReal Topology
open Filter Function MeasureTheory Metric OMA.S_mo_458801 Set

namespace Mo458801

lemma mfderiv_add_scalar {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℝ) g x) :
    let Lfg : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ := mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) (fun y => f y + g y) x
    let Lf : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ := mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f x
    let Lg : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ := mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) g x
    Lfg = Lf + Lg :=
  (hf.hasMFDerivAt.add hg.hasMFDerivAt).mfderiv

lemma mfderiv_smul_scalar {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (c : ℝ) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℝ) f x) :
    let Lcf : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ := mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) (fun y => c * f y) x
    let Lf : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ := mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f x
    Lcf = c • Lf :=
  (hf.hasMFDerivAt.const_smul c).mfderiv

lemma continuousOn_matrix_inv_real {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    {G : Y → Matrix (Fin n) (Fin n) ℝ} {K : Set Y}
    (hG : ContinuousOn G K) (hdet : ∀ y ∈ K, (G y).det ≠ 0) :
    ContinuousOn (fun y => (G y)⁻¹) K := fun y hy => by
  have hcinv : ContinuousAt Ring.inverse (G y).det := by
    have heq : (Ring.inverse : ℝ → ℝ) = Inv.inv := Ring.inverse_eq_inv'
    rw [heq]
    exact continuousAt_inv₀ (hdet y hy)
  exact (continuousAt_matrix_inv _ hcinv).comp_continuousWithinAt (hG y hy)

lemma quad_continuous {H1 : Type*} [NormedAddCommGroup H1] [NormedSpace ℝ H1]
    (B : H1 →L[ℝ] H1 →L[ℝ] ℝ) : Continuous (fun u : H1 => B u u) :=
  isBoundedBilinearMap_apply.continuous.comp (B.continuous.prodMk continuous_id)

lemma clm_comp_analyticAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → E} {t : ℝ} (hf : AnalyticAt ℝ f t) :
    AnalyticAt ℝ (fun s => L (f s)) t :=
  (L.analyticAt (f t)).comp hf

lemma clm_apply_analyticAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ → E →L[ℝ] F} {v : ℝ → E} {t : ℝ}
    (hT : AnalyticAt ℝ T t) (hv : AnalyticAt ℝ v t) :
    AnalyticAt ℝ (fun s => T s (v s)) t :=
  ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear (T t, v t)).comp₂ hT hv

lemma smooth_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp

/-- Continuous linear Riesz-operator assignment `B ↦ R_B` on a Hilbert space `W` via `ιW : W →L H1`,
characterized by `⟪R_B w, v⟫_W = B (ιW w) (ιW v)`. -/
noncomputable def mkRieszOp {H1 W : Type*}
    [NormedAddCommGroup H1] [NormedSpace ℝ H1]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (ιW : W →L[ℝ] H1) (hιW : ∀ w : W, ‖ιW w‖ = ‖w‖)
    (B : H1 →L[ℝ] H1 →L[ℝ] ℝ) : W →L[ℝ] W :=
  LinearMap.mkContinuous
    { toFun := fun w => (InnerProductSpace.toDual ℝ W).symm ((B (ιW w)).comp ιW)
      map_add' := fun w₁ w₂ => (InnerProductSpace.toDual ℝ W).injective <| by
        ext v; simp
      map_smul' := fun c w => (InnerProductSpace.toDual ℝ W).injective <| by
        ext v; simp }
    ‖B‖
    (fun w => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [LinearIsometryEquiv.norm_map]
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (norm_nonneg B) (norm_nonneg w)) fun v => ?_
      calc
        ‖B (ιW w) (ιW v)‖ ≤ ‖B (ιW w)‖ * ‖ιW v‖ := (B (ιW w)).le_opNorm (ιW v)
        _ ≤ (‖B‖ * ‖ιW w‖) * ‖ιW v‖ :=
          mul_le_mul_of_nonneg_right (B.le_opNorm (ιW w)) (norm_nonneg _)
        _ = ‖B‖ * ‖w‖ * ‖v‖ := by rw [hιW w, hιW v])

lemma mkRieszOp_norm_le {H1 W : Type*}
    [NormedAddCommGroup H1] [NormedSpace ℝ H1]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (ιW : W →L[ℝ] H1) (hιW : ∀ w : W, ‖ιW w‖ = ‖w‖)
    (B : H1 →L[ℝ] H1 →L[ℝ] ℝ) : ‖mkRieszOp ιW hιW B‖ ≤ ‖B‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg B) _

lemma mkRieszOp_inner {H1 W : Type*}
    [NormedAddCommGroup H1] [NormedSpace ℝ H1]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (ιW : W →L[ℝ] H1) (hιW : ∀ w : W, ‖ιW w‖ = ‖w‖)
    (B : H1 →L[ℝ] H1 →L[ℝ] ℝ) (w v : W) :
    inner ℝ (mkRieszOp ιW hιW B w) v = B (ιW w) (ιW v) :=
  InnerProductSpace.toDual_symm_apply (x := v) (y := (B (ιW w)).comp ιW)

noncomputable def rieszOperatorCLM {H1 W : Type*}
    [NormedAddCommGroup H1] [NormedSpace ℝ H1]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (ιW : W →L[ℝ] H1) (hιW : ∀ w : W, ‖ιW w‖ = ‖w‖) :
    (H1 →L[ℝ] H1 →L[ℝ] ℝ) →L[ℝ] (W →L[ℝ] W) :=
  LinearMap.mkContinuous
    { toFun := mkRieszOp ιW hιW
      map_add' := fun B₁ B₂ => ContinuousLinearMap.ext fun w =>
        ext_inner_right ℝ fun v => by
          rw [add_apply, inner_add_left, mkRieszOp_inner,
            mkRieszOp_inner, mkRieszOp_inner]; rfl
      map_smul' := fun c B => ContinuousLinearMap.ext fun w =>
        ext_inner_right ℝ fun v => by
          rw [RingHom.id_apply, smul_apply, real_inner_smul_left,
            mkRieszOp_inner, mkRieszOp_inner]; rfl }
    1
    (fun B => by
      rw [one_mul]
      exact mkRieszOp_norm_le ιW hιW B)

lemma rieszOperatorCLM_inner {H1 W : Type*}
    [NormedAddCommGroup H1] [NormedSpace ℝ H1]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (ιW : W →L[ℝ] H1) (hιW : ∀ w : W, ‖ιW w‖ = ‖w‖)
    (B : H1 →L[ℝ] H1 →L[ℝ] ℝ) (w v : W) :
    inner ℝ (rieszOperatorCLM ιW hιW B w) v = B (ιW w) (ιW v) :=
  mkRieszOp_inner ιW hιW B w v

lemma rieszOperatorCLM_comp_analyticAt {H1 W : Type*}
    [NormedAddCommGroup H1] [NormedSpace ℝ H1]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (ιW : W →L[ℝ] H1) (hιW : ∀ w : W, ‖ιW w‖ = ‖w‖)
    {E : ℝ → H1 →L[ℝ] H1 →L[ℝ] ℝ} {t : ℝ} (hE : AnalyticAt ℝ E t) :
    AnalyticAt ℝ (fun s => rieszOperatorCLM ιW hιW (E s)) t :=
  show AnalyticAt ℝ (⇑(rieszOperatorCLM ιW hιW) ∘ E) t from
    ((rieszOperatorCLM ιW hιW).analyticAt (E t)).comp hE

abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-! ## Section 1: Fiberwise inner-product, cometric, and determinant-ratio algebra -/

lemma q_nonneg {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    {q : V →L[ℝ] V →L[ℝ] ℝ} (hq : IsInnerProductBilin q) (v : V) : 0 ≤ q v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (hq.2 v hv).le

lemma q_eq_zero_iff {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    {q : V →L[ℝ] V →L[ℝ] ℝ} (hq : IsInnerProductBilin q) (v : V) : q v v = 0 ↔ v = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  by_contra hv
  exact (hq.2 v hv).ne' h

lemma q_cauchy_schwarz {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    {q : V →L[ℝ] V →L[ℝ] ℝ} (hq : IsInnerProductBilin q) (v w : V) :
    |q v w| ≤ Real.sqrt (q v v) * Real.sqrt (q w w) := by
  have hsq : (q v w) ^ 2 ≤ q v v * q w w := by
    by_cases hw : q w w = 0
    · have hw0 : w = 0 := (q_eq_zero_iff hq w).mp hw
      simp [hw0]
    · have hww_pos : 0 < q w w := lt_of_le_of_ne (q_nonneg hq w) (Ne.symm hw)
      let s : ℝ := -(q v w / q w w)
      have h0 : 0 ≤ q (v + s • w) (v + s • w) := q_nonneg hq _
      have hexp : q (v + s • w) (v + s • w) =
          q v v + 2 * s * q v w + s ^ 2 * q w w := by
        simp only [map_add, map_smul, add_apply,
          smul_apply, smul_eq_mul, hq.1 w v]
        ring
      rw [hexp] at h0
      have hmul : 0 ≤ (q v v + 2 * s * q v w + s ^ 2 * q w w) * q w w :=
        mul_nonneg h0 hww_pos.le
      have hsimp : (q v v + 2 * s * q v w + s ^ 2 * q w w) * q w w =
          q v v * q w w - (q v w) ^ 2 := by
        dsimp [s]
        field_simp [hww_pos.ne']
        ring
      linarith
  rw [← Real.sqrt_mul (q_nonneg hq v), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Gram–Schmidt existence of a `q`-orthonormal basis on `Euc n`. -/
lemma exists_q_onb (n : ℕ) {q : Euc n →L[ℝ] Euc n →L[ℝ] ℝ} (hq : IsInnerProductBilin q) :
    ∃ b : Fin n → Euc n,
      (∀ i j : Fin n, q (b i) (b j) = if i = j then 1 else 0) ∧
      ∀ v : Euc n, v = ∑ i : Fin n, q v (b i) • b i := by
  have hgs : ∀ m : ℕ, m ≤ n →
      ∃ b : Fin m → Euc n,
        (∀ i j : Fin m, q (b i) (b j) = if i = j then 1 else 0) ∧
        ∀ (i : Fin m) (r : Fin n), m ≤ r.1 → (b i) r = 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨b, horth, hsupp⟩ := ih (Nat.le_of_succ_le hm)
      let em : Euc n := EuclideanSpace.single ⟨m, hm⟩ 1
      let w : Euc n := em - ∑ i : Fin m, q em (b i) • b i
      have hw_coord : w ⟨m, hm⟩ = 1 := by
        have hsum0 : (∑ i : Fin m, q em (b i) • b i) ⟨m, hm⟩ = 0 := by
          simp [hsupp]
        change em ⟨m, hm⟩ - (∑ i : Fin m, q em (b i) • b i) ⟨m, hm⟩ = 1
        rw [hsum0, sub_zero]
        simp [em]
      have hw_ne : w ≠ 0 := fun h0 => by
        rw [h0] at hw_coord
        norm_num at hw_coord
      have hw_pos : 0 < q w w := hq.2 w hw_ne
      have hw_orth : ∀ j : Fin m, q w (b j) = 0 := by
        intro j
        simp [w, map_sub, map_sum, map_smul, horth]
      let c : ℝ := (Real.sqrt (q w w))⁻¹
      let u : Euc n := c • w
      have hu_norm : q u u = 1 := by
        have hcpos : 0 < Real.sqrt (q w w) := Real.sqrt_pos.mpr hw_pos
        simp only [u, c, map_smul, smul_apply, smul_eq_mul]
        have hsq : Real.sqrt (q w w) * Real.sqrt (q w w) = q w w := Real.mul_self_sqrt hw_pos.le
        field_simp [hcpos.ne']
        linarith
      refine ⟨Fin.snoc b u, ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp [hu_norm]
        · simp [Fin.snoc_last, Fin.snoc_castSucc, u, hw_orth j', Fin.castSucc_ne_last j' |>.symm]
        · simp [Fin.snoc_last, Fin.snoc_castSucc, u, hq.1 (b i') w, hw_orth i',
            Fin.castSucc_ne_last i']
        · simp [Fin.snoc_castSucc, horth i' j', Fin.castSucc_inj]
      · intro i r hr
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · have hne : r ≠ ⟨m, hm⟩ := fun heq => by
            have : (r : ℕ) = m := congr_arg Fin.val heq
            omega
          have hem0 : em r = 0 := by simp [em, hne]
          have hb0 : ∀ j : Fin m, (b j) r = 0 := fun j => hsupp j r (by omega)
          simp [Fin.snoc_last, u, w, hem0, hb0]
        · simp [Fin.snoc_castSucc, hsupp i' r (by omega)]
  obtain ⟨b, horth, _⟩ := hgs n le_rfl
  refine ⟨b, horth, fun v => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · ext r
    exact Fin.elim0 r
  · have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    have hli : LinearIndependent ℝ b := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have h0 : q (∑ i : Fin n, c i • b i) (b j) = 0 := by rw [hc]; simp
      simpa [map_sum, map_smul, horth] using h0
    let B : Module.Basis (Fin n) ℝ (Euc n) :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hB : ∀ i : Fin n, B i = b i := fun i => by simp [B,
      coe_basisOfLinearIndependentOfCardEqFinrank]
    have hexp : v = ∑ i : Fin n, B.repr v i • b i := by simpa [hB] using (B.sum_repr v).symm
    have hrepr : ∀ j : Fin n, B.repr v j = q v (b j) := by
      intro j
      have h1 : q v (b j) = q (∑ i : Fin n, B.repr v i • b i) (b j) :=
        congr_arg (fun z => q z (b j)) hexp
      simpa [map_sum, map_smul, horth] using h1.symm
    simpa [hrepr] using hexp

/-- Representation of `cometric q α β` in any `q`-orthonormal basis `b`. -/
lemma cometric_eq_sum_onb {n : ℕ} {q : Euc n →L[ℝ] Euc n →L[ℝ] ℝ} (hq : IsInnerProductBilin q)
    {b : Fin n → Euc n} (_horth : ∀ i j : Fin n, q (b i) (b j) = if i = j then 1 else 0)
    (hspan : ∀ v : Euc n, v = ∑ i : Fin n, q v (b i) • b i)
    (α β : Euc n →L[ℝ] ℝ) :
    cometric q α β = ∑ i : Fin n, α (b i) * β (b i) := by
  let v₀ : Euc n := ∑ i : Fin n, α (b i) • b i
  have hv₀ : IsMetricDualVec q α v₀ := by
    intro w
    have hw := hspan w
    have hlhs : q v₀ w = ∑ i : Fin n, α (b i) * q w (b i) := by
      simp [v₀, map_sum, map_smul, hq.1 (b _) w]
    have hrhs : α w = ∑ i : Fin n, α (b i) * q w (b i) := by
      conv_lhs => rw [hw]
      simp [map_sum, map_smul, mul_comm]
    exact hlhs.trans hrhs.symm
  have hex : ∃ v : Euc n, IsMetricDualVec q α v := ⟨v₀, hv₀⟩
  have huniq : Classical.choose hex = v₀ := by
    have hc := Classical.choose_spec hex
    have hdiff : q (Classical.choose hex - v₀) (Classical.choose hex - v₀) = 0 := by
      have h1 := hc (Classical.choose hex - v₀)
      have h2 := hv₀ (Classical.choose hex - v₀)
      have hsub : q (Classical.choose hex - v₀) (Classical.choose hex - v₀) =
          q (Classical.choose hex) (Classical.choose hex - v₀) -
            q v₀ (Classical.choose hex - v₀) := by
        exact congr_arg (fun L : Euc n →L[ℝ] ℝ => L (Classical.choose hex - v₀))
          (q.map_sub (Classical.choose hex) v₀)
      rw [hsub, h1, h2, sub_self]
    exact sub_eq_zero.mp ((q_eq_zero_iff hq _).mp hdiff)
  unfold cometric
  rw [dif_pos hex, huniq]
  simp [v₀, map_sum, map_smul]

lemma cometric_nonneg_of_euc {n : ℕ} {q : Euc n →L[ℝ] Euc n →L[ℝ] ℝ} (hq : IsInnerProductBilin q)
    (α : Euc n →L[ℝ] ℝ) : 0 ≤ cometric q α α := by
  obtain ⟨b, horth, hspan⟩ := exists_q_onb n hq
  rw [cometric_eq_sum_onb hq horth hspan]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (α (b i))

lemma cometric_symm_of_euc {n : ℕ} {q : Euc n →L[ℝ] Euc n →L[ℝ] ℝ} (hq : IsInnerProductBilin q)
    (α β : Euc n →L[ℝ] ℝ) : cometric q α β = cometric q β α := by
  obtain ⟨b, horth, hspan⟩ := exists_q_onb n hq
  rw [cometric_eq_sum_onb hq horth hspan, cometric_eq_sum_onb hq horth hspan]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma cometric_cauchy_schwarz {n : ℕ} {q : Euc n →L[ℝ] Euc n →L[ℝ] ℝ} (hq : IsInnerProductBilin q)
    (α β : Euc n →L[ℝ] ℝ) :
    |cometric q α β| ≤ Real.sqrt (cometric q α α) * Real.sqrt (cometric q β β) := by
  obtain ⟨b, horth, hspan⟩ := exists_q_onb n hq
  rw [cometric_eq_sum_onb hq horth hspan α β, cometric_eq_sum_onb hq horth hspan α α,
    cometric_eq_sum_onb hq horth hspan β β,
    ← Real.sqrt_mul (Finset.sum_nonneg fun i _ => mul_self_nonneg _), ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => α (b i)) (fun i => β (b i))

/-- Gram matrix of `q` in any linear-isomorphic frame `T : Euc n ≃L[ℝ] Euc n` has positive det,
is symmetric, and expresses `cometric q α β` via its inverse matrix `G⁻¹`. -/
lemma gram_det_pos_and_cometric {n : ℕ} {q : Euc n →L[ℝ] Euc n →L[ℝ] ℝ}
    (hq : IsInnerProductBilin q) (e : Fin n → Euc n)
    (hspan_e : ∀ w : Euc n, w ∈ Submodule.span ℝ (Set.range e)) :
    let G : Matrix (Fin n) (Fin n) ℝ := fun i j => q (e i) (e j)
    G.IsSymm ∧ 0 < G.det ∧
      ∀ α β : Euc n →L[ℝ] ℝ,
        cometric q α β = ∑ i : Fin n, ∑ j : Fin n, G⁻¹ i j * α (e i) * β (e j) := by
  intro G
  have hsymm : G.IsSymm := Matrix.ext fun i j => hq.1 (e j) (e i)
  obtain ⟨b, horth, hspan_b⟩ := exists_q_onb n hq
  let C : Matrix (Fin n) (Fin n) ℝ := fun i k => q (e i) (b k)
  have hG_eq : G = C * Cᵀ := by
    ext i j
    change q (e i) (e j) = ∑ k : Fin n, q (e i) (b k) * q (e j) (b k)
    have hexp := congr_arg (fun z => q z (e j)) (hspan_b (e i))
    rw [hexp, map_sum]
    change (∑ k : Fin n, q (q (e i) (b k) • b k)) (e j) = _
    rw [sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_apply, smul_eq_mul, hq.1 (b k) (e j)]
  have hC_det_ne : C.det ≠ 0 := by
    intro hdet0
    have hli_e : LinearIndependent ℝ e :=
      linearIndependent_of_top_le_span_of_card_eq_finrank (top_le_iff.mpr (eq_top_iff.mpr
        fun w _ => hspan_e w)) (by simp)
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
    let z : Euc n := ∑ i : Fin n, v i • e i
    have hz_b : ∀ k : Fin n, q z (b k) = 0 := by
      intro k
      have hk := congr_fun hv0 k
      simpa [z, C, Matrix.vecMul, dotProduct, map_sum, map_smul] using hk
    have hz0 : z = 0 := by
      rw [hspan_b z]
      simp [hz_b]
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp hli_e v hz0))
  have hdet_pos : 0 < G.det := by
    rw [hG_eq, Matrix.det_mul, Matrix.det_transpose, ← sq]
    exact sq_pos_of_ne_zero hC_det_ne
  refine ⟨hsymm, hdet_pos, fun α β => ?_⟩
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  have hmul : G * G⁻¹ = 1 := G.mul_nonsing_inv hunit
  let v₀ : Euc n := ∑ j : Fin n, (∑ i : Fin n, G⁻¹ j i * α (e i)) • e j
  have hv₀_e : ∀ k : Fin n, q v₀ (e k) = α (e k) := by
    intro k
    have hrow : ∑ j : Fin n, G k j * (∑ i : Fin n, G⁻¹ j i * α (e i)) = α (e k) := by
      calc
        ∑ j : Fin n, G k j * (∑ i : Fin n, G⁻¹ j i * α (e i))
            = ∑ i : Fin n, (∑ j : Fin n, G k j * G⁻¹ j i) * α (e i) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
        _ = ∑ i : Fin n, (G * G⁻¹) k i * α (e i) := rfl
        _ = α (e k) := by simp [hmul, Matrix.one_apply]
    have hq_exp : q v₀ (e k) = ∑ j : Fin n, G k j * (∑ i : Fin n, G⁻¹ j i * α (e i)) := by
      simp only [v₀, map_sum, map_smul, sum_apply,
        smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hq.1 (e j) (e k), mul_comm]
    exact hq_exp.trans hrow
  have hv₀ : IsMetricDualVec q α v₀ := by
    intro w
    refine Submodule.span_induction (p := fun w _ => q v₀ w = α w) ?_ (by simp)
      (fun x y _ _ hx hy => by simp [hx, hy])
      (fun c x _ hx => by simp [hx]) (hspan_e w)
    rintro _ ⟨k, rfl⟩
    exact hv₀_e k
  have hex : ∃ v : Euc n, IsMetricDualVec q α v := ⟨v₀, hv₀⟩
  have huniq : Classical.choose hex = v₀ := by
    have hc := Classical.choose_spec hex
    have hdiff : q (Classical.choose hex - v₀) (Classical.choose hex - v₀) = 0 := by
      simp [hc (Classical.choose hex - v₀), hv₀ (Classical.choose hex - v₀)]
    exact sub_eq_zero.mp ((q_eq_zero_iff hq _).mp hdiff)
  unfold cometric
  rw [dif_pos hex, huniq]
  simp only [v₀, map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hinv_symm : G⁻¹ j i = G⁻¹ i j := by
    have := congr_fun (congr_fun hsymm.inv i) j
    simpa using this
  rw [hinv_symm]

/-- Ratio identity between two inner products `q₁, q₂`: in any `q₁`-ONB `b`, the transition matrix
`M_{ij} = q₂(b_i, b_j)` satisfies `G₂.det = M.det * G₁.det` for every spanning frame `e`, so
`√(G₂.det) / √(G₁.det) = √(M.det)` is independent of both `b` and `e`. -/
lemma gram_det_ratio {n : ℕ} {q₁ q₂ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ}
    (hq₁ : IsInnerProductBilin q₁) (hq₂ : IsInnerProductBilin q₂)
    {b : Fin n → Euc n} (_horth : ∀ i j : Fin n, q₁ (b i) (b j) = if i = j then 1 else 0)
    (hspan_b : ∀ v : Euc n, v = ∑ i : Fin n, q₁ v (b i) • b i)
    (e : Fin n → Euc n) (hspan_e : ∀ w : Euc n, w ∈ Submodule.span ℝ (Set.range e)) :
    let M : Matrix (Fin n) (Fin n) ℝ := fun i j => q₂ (b i) (b j)
    let G₁ : Matrix (Fin n) (Fin n) ℝ := fun i j => q₁ (e i) (e j)
    let G₂ : Matrix (Fin n) (Fin n) ℝ := fun i j => q₂ (e i) (e j)
    0 < M.det ∧ Real.sqrt G₂.det = Real.sqrt M.det * Real.sqrt G₁.det ∧
      ∀ α β : Euc n →L[ℝ] ℝ,
        cometric q₂ α β = ∑ i : Fin n, ∑ j : Fin n, M⁻¹ i j * α (b i) * β (b j) := by
  intro M G₁ G₂
  have hspan_b' : ∀ w : Euc n, w ∈ Submodule.span ℝ (Set.range b) := fun w => by
    rw [hspan_b w]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨_, hM_pos, hM_com⟩ := gram_det_pos_and_cometric hq₂ b hspan_b'
  obtain ⟨_, hG₁_pos, _⟩ := gram_det_pos_and_cometric hq₁ e hspan_e
  let C : Matrix (Fin n) (Fin n) ℝ := fun i k => q₁ (e i) (b k)
  have hG₁ : G₁ = C * Cᵀ := by
    ext i j
    change q₁ (e i) (e j) = ∑ k : Fin n, q₁ (e i) (b k) * q₁ (e j) (b k)
    rw [congr_arg (fun z => q₁ z (e j)) (hspan_b (e i)), map_sum]
    change (∑ k : Fin n, q₁ (q₁ (e i) (b k) • b k)) (e j) = _
    rw [sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_apply, smul_eq_mul, hq₁.1 (b k) (e j)]
  have hG₂ : G₂ = C * M * Cᵀ := by
    ext i j
    change q₂ (e i) (e j) = ∑ l : Fin n, (∑ k : Fin n, q₁ (e i) (b k) * q₂ (b k) (b l)) *
      q₁ (e j) (b l)
    conv_lhs => rw [hspan_b (e i), hspan_b (e j)]
    rw [_root_.map_sum q₂, sum_apply]
    simp_rw [_root_.map_smul q₂, smul_apply, smul_eq_mul, _root_.map_sum, _root_.map_smul,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  have hdet : G₂.det = M.det * G₁.det := by
    rw [hG₂, hG₁, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  exact ⟨hM_pos, by rw [hdet, Real.sqrt_mul hM_pos.le], hM_com⟩

/-- Intrinsic pointwise Riemannian volume-element ratio `dV_{q₂} / dV_{q₁}(x) > 0`. -/
def volRatio {n : ℕ} (q₁ q₂ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ) : ℝ :=
  open scoped Classical in
  if h : IsInnerProductBilin q₁ then
    let b := Classical.choose (exists_q_onb n h)
    Real.sqrt (Matrix.of fun i j : Fin n => q₂ (b i) (b j)).det
  else 0

lemma volRatio_eq_chart {n : ℕ} {q₁ q₂ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ}
    (hq₁ : IsInnerProductBilin q₁) (hq₂ : IsInnerProductBilin q₂)
    (e : Fin n → Euc n) (hspan_e : ∀ w : Euc n, w ∈ Submodule.span ℝ (Set.range e)) :
    0 < volRatio q₁ q₂ ∧
      Real.sqrt (Matrix.of fun i j : Fin n => q₂ (e i) (e j)).det =
        volRatio q₁ q₂ * Real.sqrt (Matrix.of fun i j : Fin n => q₁ (e i) (e j)).det := by
  unfold volRatio
  rw [dif_pos hq₁]
  have hb := Classical.choose_spec (exists_q_onb n hq₁)
  obtain ⟨hM, hsq, _⟩ := gram_det_ratio hq₁ hq₂ hb.1 hb.2 e hspan_e
  exact ⟨Real.sqrt_pos.mpr hM, hsq⟩

/-- Pointwise comparability of symmetric positive-definite matrices over any compact parameter set:
if `y ↦ G₁ y` and `y ↦ G₂ y` are continuous symmetric positive-definite matrix functions on compact
`K`, then there exist `0 < c₁ ≤ c₂` with `c₁ (vᵀ G₁⁻¹ v) ≤ vᵀ G₂⁻¹ v ≤ c₂ (vᵀ G₁⁻¹ v)` and
`c₁ ≤ √(det G₂) / √(det G₁) ≤ c₂` on `K`. -/
lemma compact_cometric_bounds {n : ℕ} [NeZero n] {Y : Type*} [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) {G : Y → Matrix (Fin n) (Fin n) ℝ}
    (hcont : ContinuousOn G K) (hsymm : ∀ y ∈ K, (G y).IsSymm)
    (hpos : ∀ y ∈ K, ∀ u : Fin n → ℝ, u ≠ 0 → 0 < ∑ i, ∑ j, G y i j * u i * u j) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      (∀ y ∈ K, c₁ ≤ Real.sqrt (G y).det ∧ Real.sqrt (G y).det ≤ c₂) ∧
      ∀ y ∈ K, ∀ u : Fin n → ℝ,
        c₁ * (∑ i : Fin n, (u i) ^ 2) ≤ ∑ i, ∑ j, (G y)⁻¹ i j * u i * u j ∧
          ∑ i, ∑ j, (G y)⁻¹ i j * u i * u j ≤ c₂ * (∑ i : Fin n, (u i) ^ 2) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, 1, zero_lt_one, le_rfl, fun _ h => False.elim h, fun _ h => False.elim h⟩
  have hdet_cont : ContinuousOn (fun y => (G y).det) K :=
    (continuous_id.matrix_det.comp_continuousOn hcont)
  have hdet_pos : ∀ y ∈ K, 0 < (G y).det := by
    intro y hy
    let qy : Euc n →L[ℝ] Euc n →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v => LinearMap.toContinuousLinearMap
            { toFun := fun w => ∑ i, ∑ j, G y i j * v i * w j
              map_add' := fun w₁ w₂ => by simp [mul_add, Finset.sum_add_distrib]
              map_smul' := fun c w => by
                simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
          map_add' := fun v₁ v₂ => by
            ext w
            simp [add_mul, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            ext w
            simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
              LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
              Finset.mul_sum]
            change ∑ i, ∑ j, G y i j * (c * v i) * w j = ∑ i, ∑ j, c * (G y i j * v i * w j)
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
    have hqy : IsInnerProductBilin qy := by
      refine ⟨fun v w => ?_, fun v hv => ?_⟩
      · change ∑ i, ∑ j, G y i j * v i * w j = ∑ i, ∑ j, G y i j * w i * v j
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hs : G y j i = G y i j := congr_fun (congr_fun (hsymm y hy) i) j
        rw [hs]
        ring
      · have hne : (fun i : Fin n => v i) ≠ 0 := fun h0 =>
          hv (by ext i; exact congr_fun h0 i)
        exact hpos y hy _ hne
    let e : Fin n → Euc n := fun i => EuclideanSpace.single i 1
    have hspan : ∀ w : Euc n, w ∈ Submodule.span ℝ (Set.range e) := fun w => by
      have hw : w = ∑ i : Fin n, w i • e i := by
        ext k
        simp [e, EuclideanSpace.single, Pi.single_apply]
      rw [hw]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hGeq : G y = fun i j => qy (e i) (e j) := by
      ext i j
      change G y i j = ∑ a, ∑ b, G y a b * (e i) a * (e j) b
      simp [e]
    rw [hGeq]
    exact (gram_det_pos_and_cometric hqy e hspan).2.1
  have hsqrt_cont : ContinuousOn (fun y => Real.sqrt (G y).det) K :=
    Real.continuous_sqrt.comp_continuousOn hdet_cont
  obtain ⟨y_min, hy_min, hmin_det⟩ := hK.exists_isMinOn hKne hsqrt_cont
  obtain ⟨y_max, hy_max, hmax_det⟩ := hK.exists_isMaxOn hKne hsqrt_cont
  have hinv_cont : ContinuousOn (fun y => (G y)⁻¹) K :=
    continuousOn_matrix_inv_real hcont fun y hy => (hdet_pos y hy).ne'
  have hinv_pos : ∀ y ∈ K, ∀ u : Fin n → ℝ, u ≠ 0 →
      0 < ∑ i, ∑ j, (G y)⁻¹ i j * u i * u j := by
    intro y hy u hu
    have hunit : IsUnit (G y).det := isUnit_iff_ne_zero.mpr (hdet_pos y hy).ne'
    let v : Fin n → ℝ := (G y)⁻¹.mulVec u
    have hGv : (G y).mulVec v = u := by
      simp [v, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit]
    have hv_ne : v ≠ 0 := fun h0 => hu (by rw [← hGv, h0, Matrix.mulVec_zero])
    have heq : ∑ i, ∑ j, (G y)⁻¹ i j * u i * u j = ∑ a, ∑ b, G y a b * v a * v b := by
      have hsym_inv : (G y)⁻¹.IsSymm := (hsymm y hy).inv
      calc
        ∑ i, ∑ j, (G y)⁻¹ i j * u i * u j
            = ∑ i, u i * (∑ j, (G y)⁻¹ i j * u j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i, ((G y).mulVec v i) * v i := by simp_rw [hGv]; rfl
        _ = ∑ a, ∑ b, G y a b * v a * v b := by
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [heq]
    exact hpos y hy v hv_ne
  let S : Set (Euc n) := Metric.sphere 0 1
  have hS_cpt : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single 0 1, by simp [S]⟩
  let Q : Y × Euc n → ℝ := fun p => ∑ i, ∑ j, (G p.1)⁻¹ i j * p.2 i * p.2 j
  have hQ_cont : ContinuousOn Q (K ×ˢ S) := by
    refine continuousOn_finsetSum Finset.univ fun i _ =>
      continuousOn_finsetSum Finset.univ fun j _ => ?_
    have hij : ContinuousOn (fun p : Y × Euc n => (G p.1)⁻¹ i j) (K ×ˢ S) := by
      have h1 : ContinuousOn (fun y : Y => (G y)⁻¹ i j) K :=
        (continuous_apply_apply i j).comp_continuousOn hinv_cont
      exact h1.comp continuous_fst.continuousOn (fun p hp => hp.1)
    have hci : ContinuousOn (fun p : Y × Euc n => p.2 i) (K ×ˢ S) :=
      ((PiLp.continuous_apply 2 _ i).comp continuous_snd).continuousOn
    have hcj : ContinuousOn (fun p : Y × Euc n => p.2 j) (K ×ˢ S) :=
      ((PiLp.continuous_apply 2 _ j).comp continuous_snd).continuousOn
    exact (hij.mul hci).mul hcj
  obtain ⟨p_min, hp_min, hmin_Q⟩ := (hK.prod hS_cpt).exists_isMinOn (hKne.prod hS_ne) hQ_cont
  obtain ⟨p_max, hp_max, hmax_Q⟩ := (hK.prod hS_cpt).exists_isMaxOn (hKne.prod hS_ne) hQ_cont
  have hp_min_pos : 0 < Q p_min := by
    refine hinv_pos p_min.1 hp_min.1 (fun i => p_min.2 i) fun h0 => ?_
    have hzero : p_min.2 = 0 := by ext i; exact congr_fun h0 i
    have h1 : ‖p_min.2‖ = 1 := by simpa [S] using hp_min.2
    simp [hzero] at h1
  let c₁ : ℝ := min (Real.sqrt (G y_min).det) (Q p_min)
  let c₂ : ℝ := max (Real.sqrt (G y_max).det) (Q p_max)
  have hc₁_pos : 0 < c₁ := lt_min (Real.sqrt_pos.mpr (hdet_pos y_min hy_min)) hp_min_pos
  have hc₁_le : c₁ ≤ c₂ :=
    (min_le_left _ _).trans ((hmax_det hy_min).trans (le_max_left _ _))
  refine ⟨c₁, c₂, hc₁_pos, hc₁_le, fun y hy => ?_, fun y hy u => ?_⟩
  · exact ⟨(min_le_left _ _).trans (hmin_det hy), (hmax_det hy).trans (le_max_left _ _)⟩
  · let r : ℝ := Real.sqrt (∑ i : Fin n, (u i) ^ 2)
    have hr_sq : r ^ 2 = ∑ i : Fin n, (u i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
    by_cases hr0 : r = 0
    · have hu0 : ∀ i : Fin n, u i = 0 := by
        intro i
        have hsum0 : ∑ j : Fin n, (u j) ^ 2 = 0 := by simpa [hr0] using hr_sq.symm
        have hi0 : (u i) ^ 2 ≤ 0 :=
          (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)).trans hsum0.le
        exact sq_eq_zero_iff.mp (le_antisymm hi0 (sq_nonneg _))
      simp [hu0]
    · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
      let w : Euc n := WithLp.toLp 2 (fun i => r⁻¹ * u i)
      have hw_mem : w ∈ S := by
        rw [mem_sphere_zero_iff_norm]
        have hnsq : ‖w‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [w, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum, ← hr_sq]
          field_simp [hr_pos.ne']
        nlinarith [norm_nonneg w]
      have hscale : ∑ i, ∑ j, (G y)⁻¹ i j * u i * u j = r ^ 2 * Q (y, w) := by
        simp only [Q, w, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        field_simp [hr_pos.ne']
      have hlo : c₁ ≤ Q (y, w) := le_trans (min_le_right _ _) (hmin_Q ⟨hy, hw_mem⟩)
      have hhi : Q (y, w) ≤ c₂ := le_trans (hmax_Q ⟨hy, hw_mem⟩) (le_max_right _ _)
      have hsr : 0 ≤ r ^ 2 := sq_nonneg r
      exact ⟨by rw [← hr_sq, hscale, mul_comm c₁]; exact mul_le_mul_of_nonneg_left hlo hsr,
        by rw [← hr_sq, hscale, mul_comm c₂]; exact mul_le_mul_of_nonneg_left hhi hsr⟩

/-! ## Section 2: Boundary charts, `riemannianVolume`, density ratio, and compact box cover -/

section ManifoldVolume

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]

lemma halfSpace_range : Set.range (𝓡∂ n) = {y : Euc n | 0 ≤ y 0} :=
  (𝓡∂ n).range_eq_target

lemma halfSpace_uniqueDiffOn : UniqueDiffOn ℝ (Set.range (𝓡∂ n)) :=
  (𝓡∂ n).uniqueDiffOn

lemma halfSpace_hyperplane_null : volume {y : Euc n | y 0 = 0} = 0 := by
  let L : Submodule ℝ (Euc n) := LinearMap.ker (EuclideanSpace.proj (𝕜 :=
    ℝ) (0 : Fin n)).toLinearMap
  have hne : L ≠ ⊤ := by
    intro htop
    have hm : EuclideanSpace.single (0 : Fin n) (1 : ℝ) ∈ L := htop ▸ Submodule.mem_top
    change (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) 0 = 0 at hm
    simp at hm
  exact Measure.addHaar_submodule volume L hne

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The coordinate frame `chartTangentVec n e z` spans `T_{e.symm z} M` for every atlas chart `e`
and `z ∈ e.target`, with dual action `(mfderiv e x) (chartTangentVec n e z i) = single i 1`. -/
lemma chartTangentVec_dual_and_span {e : OpenPartialHomeomorph M (EuclideanHalfSpace n)}
    (he : e ∈ atlas (EuclideanHalfSpace n) M) {z : EuclideanHalfSpace n} (hz : z ∈ e.target) :
    (∀ i : Fin n, mfderiv (𝓡∂ n) (𝓡∂ n) e (e.symm z) (chartTangentVec n e z i) =
      EuclideanSpace.single i 1) ∧
    (∀ v : TangentSpace (𝓡∂ n) (e.symm z),
      v = ∑ i : Fin n,
        WithLp.ofLp (mfderiv (𝓡∂ n) (𝓡∂ n) e (e.symm z) v) i • chartTangentVec n e z i) := by
  have hx : e.symm z ∈ e.source := e.map_target hz
  have hcomp1 : (mfderiv (𝓡∂ n) (𝓡∂ n) e (e.symm z)).comp
      (mfderiv (𝓡∂ n) (𝓡∂ n) e.symm z) = ContinuousLinearMap.id ℝ _ := by
    rw [← mfderiv_comp z ((contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas he) hx).mdifferentiableAt smooth_ne_zero)
      ((contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas he) hz).mdifferentiableAt smooth_ne_zero)]
    have heq : e ∘ e.symm =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem (e.open_target.mem_nhds hz) fun w hw => e.right_inv hw
    rw [heq.mfderiv_eq, mfderiv_id]
  have hcomp2 : (mfderiv (𝓡∂ n) (𝓡∂ n) e.symm z).comp
      (mfderiv (𝓡∂ n) (𝓡∂ n) e (e.symm z)) = ContinuousLinearMap.id ℝ _ := by
    have h1 := mfderiv_comp (e.symm z)
      ((contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I :=
        𝓡∂ n) he) (by rwa [e.right_inv hz])).mdifferentiableAt smooth_ne_zero)
      ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas he) hx).mdifferentiableAt smooth_ne_zero)
    rw [e.right_inv hz] at h1
    rw [← h1]
    have heq : e.symm ∘ e =ᶠ[𝓝 (e.symm z)] id :=
      Filter.eventually_of_mem (e.open_source.mem_nhds hx) fun u hu => e.left_inv hu
    rw [heq.mfderiv_eq, mfderiv_id]
  refine ⟨fun i => ?_, fun v => ?_⟩
  · exact congr_arg (fun L => L (EuclideanSpace.single i 1)) hcomp1
  · set w : Euc n := mfderiv (𝓡∂ n) (𝓡∂ n) e (e.symm z) v
    have hw : w = ∑ i : Fin n, (WithLp.ofLp w i) • EuclideanSpace.single i 1 := by
      ext k
      simp [EuclideanSpace.single, Pi.single_apply]
    have hv : mfderiv (𝓡∂ n) (𝓡∂ n) e.symm z w = v :=
      congr_arg (fun L => L v) hcomp2
    let L : Euc n →L[ℝ] TangentSpace (𝓡∂ n) (e.symm z) := mfderiv (𝓡∂ n) (𝓡∂ n) e.symm z
    change L w = _ at hv
    rw [← hv]
    conv_lhs => rw [hw]
    rw [map_sum L]
    exact Finset.sum_congr rfl fun i _ => L.map_smul _ _

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
lemma chartTangentVec_span {e : OpenPartialHomeomorph M (EuclideanHalfSpace n)}
    (he : e ∈ atlas (EuclideanHalfSpace n) M) {z : EuclideanHalfSpace n} (hz : z ∈ e.target)
    (v : TangentSpace (𝓡∂ n) (e.symm z)) :
    v ∈ Submodule.span ℝ (Set.range (chartTangentVec n e z)) := by
  rw [(chartTangentVec_dual_and_span he hz).2 v]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace
  (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] in
lemma extend_target_eq (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) :
    (e.extend (𝓡∂ n)).target = {y : Euc n | 0 ≤ y 0} ∩ (𝓡∂ n).symm ⁻¹' e.target := rfl

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace
  (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] in
lemma measurableSet_extend_target (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) :
    MeasurableSet (e.extend (𝓡∂ n)).target := by
  rw [extend_target_eq]
  have h1 : IsClosed {y : Euc n | 0 ≤ y 0} :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)
  have h2 : IsOpen ((𝓡∂ n).symm ⁻¹' e.target) := e.open_target.preimage (𝓡∂ n).continuous_symm
  exact h1.measurableSet.inter h2.measurableSet

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ n) ∞ M] in
lemma continuousOn_chartMetricMatrix {q : TangentBilin n M} (hq : IsRiemannianMetric n q)
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace n)} (he : e ∈ atlas (EuclideanHalfSpace n) M) :
    ContinuousOn (fun y : Euc n => chartMetricMatrix n q e ((𝓡∂ n).symm y))
      (e.extend (𝓡∂ n)).target := by
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  have h1 : ContinuousOn (fun z => chartMetricMatrix n q e z i j) e.target :=
    (hq.2 e he i j).continuousOn
  exact h1.comp (𝓡∂ n).continuous_symm.continuousOn fun y hy => hy.2

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ n) ∞ M] in
lemma continuousOn_chartDensity {q : TangentBilin n M} (hq : IsRiemannianMetric n q)
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace n)} (he : e ∈ atlas (EuclideanHalfSpace n) M) :
    ContinuousOn (fun y : Euc n =>
      Real.sqrt (chartMetricMatrix n q e ((𝓡∂ n).symm y)).det)
      (e.extend (𝓡∂ n)).target :=
  Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn
    (continuousOn_chartMetricMatrix hq he))

omit [CompactSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] in
lemma aemeasurable_extend_symm {e : OpenPartialHomeomorph M (EuclideanHalfSpace n)}
    (μ : Measure (Euc n)) (hμ : μ ((e.extend (𝓡∂ n)).target)ᶜ = 0) :
    AEMeasurable (e.extend (𝓡∂ n)).symm μ := by
  have hcont : ContinuousOn (e.extend (𝓡∂ n)).symm (e.extend (𝓡∂ n)).target :=
    e.continuousOn_symm.comp (𝓡∂ n).continuous_symm.continuousOn fun y hy => hy.2
  have hT : MeasurableSet (e.extend (𝓡∂ n)).target := measurableSet_extend_target e
  have hmeas_res : Measurable (fun y : (e.extend (𝓡∂ n)).target => (e.extend (𝓡∂ n)).symm y.1) :=
    (continuousOn_iff_continuous_domRestrict.mp hcont).measurable
  by_cases hne : Nonempty M
  · obtain ⟨x₀⟩ := hne
    classical
    let g : Euc n → M := fun y =>
      if hy : y ∈ (e.extend (𝓡∂ n)).target then (e.extend (𝓡∂ n)).symm y else x₀
    have hg_meas : Measurable g := by
      intro s hs
      have hpre : g ⁻¹' s =
          (Subtype.val '' ((fun y : (e.extend (𝓡∂ n)).target => (e.extend (𝓡∂ n)).symm y.1) ⁻¹' s))
            ∪ (if x₀ ∈ s then ((e.extend (𝓡∂ n)).target)ᶜ else ∅) := by
        ext y
        by_cases hy : y ∈ (e.extend (𝓡∂ n)).target
        · simp only [Set.mem_preimage, g, dif_pos hy, Set.mem_union, Set.mem_image, Subtype.exists]
          refine ⟨fun h => Or.inl ⟨y, hy, h, rfl⟩, fun h => ?_⟩
          rcases h with ⟨_, _, h, rfl⟩ | h
          · exact h
          · by_cases hx₀ : x₀ ∈ s
            · rw [if_pos hx₀] at h; exact False.elim (h hy)
            · rw [if_neg hx₀] at h; exact False.elim h
        · simp only [Set.mem_preimage, g, dif_neg hy, Set.mem_union, Set.mem_image, Subtype.exists]
          refine ⟨fun hx₀ => Or.inr (by rw [if_pos hx₀]; exact hy), fun h => ?_⟩
          rcases h with ⟨_, hy', _, rfl⟩ | h
          · exact False.elim (hy hy')
          · by_cases hx₀ : x₀ ∈ s
            · exact hx₀
            · rw [if_neg hx₀] at h; exact False.elim h
      rw [hpre]
      refine MeasurableSet.union ?_ ?_
      · exact (MeasurableEmbedding.subtype_coe hT).measurableSet_image.mpr (hmeas_res hs)
      · by_cases hx₀ : x₀ ∈ s
        · simpa [hx₀] using hT.compl
        · simp [hx₀]
    refine ⟨g, hg_meas, ?_⟩
    have hsub_ne : {y : Euc n | (e.extend (𝓡∂ n)).symm y ≠ g y} ⊆
        ((e.extend (𝓡∂ n)).target)ᶜ := fun y hy hmem => by
      have hg_eq : g y = (e.extend (𝓡∂ n)).symm y := dif_pos hmem
      exact hy hg_eq.symm
    exact measure_mono_null hsub_ne hμ
  · have hμ0 : μ = 0 := by
      have hemp : (e.extend (𝓡∂ n)).target = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro y hy
        exact hne ⟨(e.extend (𝓡∂ n)).symm y⟩
      rw [hemp, compl_empty] at hμ
      exact Measure.measure_univ_eq_zero.mp hμ
    rw [hμ0]
    exact aemeasurable_zero_measure

omit [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ n) ∞ M] in
lemma chartVolume_apply' {q : TangentBilin n M}
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace n)}
    {s : Set M} (hs : MeasurableSet s) :
    chartVolume n q e s =
      ∫⁻ y in (e.extend (𝓡∂ n)) '' (s ∩ e.source),
        ENNReal.ofReal (Real.sqrt (chartMetricMatrix n q e ((𝓡∂ n).symm y)).det) ∂volume := by
  let e' := e.extend (𝓡∂ n)
  let T : Set (Euc n) := e'.target
  have hT : MeasurableSet T := measurableSet_extend_target e
  let ρ : Euc n → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (Real.sqrt (chartMetricMatrix n q e ((𝓡∂ n).symm y)).det)
  let ν : Measure (Euc n) := (volume.restrict T).withDensity ρ
  have hν_compl : ν Tᶜ = 0 := by
    rw [withDensity_apply _ hT.compl, Measure.restrict_restrict hT.compl,
      Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  have haem : AEMeasurable e'.symm ν := aemeasurable_extend_symm ν hν_compl
  have hpre_eq : e'.symm ⁻¹' s ∩ T = e' '' (s ∩ e.source) := by
    ext y
    constructor
    · rintro ⟨hys, hyT⟩
      have hsrc : e'.source = e.source := by simp [e']
      exact ⟨e'.symm y, ⟨hys, hsrc ▸ e'.map_target hyT⟩, e'.right_inv hyT⟩
    · rintro ⟨x, ⟨hxs, hxe⟩, rfl⟩
      have hsrc : x ∈ e'.source := by simpa [e'] using hxe
      exact ⟨by simpa [e'.left_inv hsrc] using hxs, e'.map_source hsrc⟩
  have hpre_meas : MeasurableSet (e'.symm ⁻¹' s ∩ T) := by
    have hcont : ContinuousOn e'.symm T :=
      e.continuousOn_symm.comp (𝓡∂ n).continuous_symm.continuousOn fun y hy => hy.2
    have hm := (continuousOn_iff_continuous_domRestrict.mp hcont).measurable hs
    convert (MeasurableEmbedding.subtype_coe hT).measurableSet_image.mpr hm using 1
    ext y
    simp [and_comm]
  change ν.map e'.symm s = _
  rw [Measure.map_apply_of_aemeasurable haem hs]
  have hsplit : ν (e'.symm ⁻¹' s) = ν (e'.symm ⁻¹' s ∩ T) := by
    have hsub : e'.symm ⁻¹' s \ (e'.symm ⁻¹' s ∩ T) ⊆ Tᶜ := fun y hy => fun h => hy.2 ⟨hy.1, h⟩
    have h0 : ν (e'.symm ⁻¹' s \ (e'.symm ⁻¹' s ∩ T)) = 0 := measure_mono_null hsub hν_compl
    have hunion : e'.symm ⁻¹' s = (e'.symm ⁻¹' s ∩ T) ∪ (e'.symm ⁻¹' s \ (e'.symm ⁻¹' s ∩ T)) :=
      (Set.union_sdiff_cancel Set.inter_subset_left).symm
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    calc
      ν (e'.symm ⁻¹' s) ≤ ν (e'.symm ⁻¹' s ∩ T) + ν (e'.symm ⁻¹' s \ (e'.symm ⁻¹' s ∩ T)) := by
        conv_lhs => rw [hunion]
        exact measure_union_le _ _
      _ = ν (e'.symm ⁻¹' s ∩ T) := by rw [h0, add_zero]
  rw [hsplit, withDensity_apply _ hpre_meas, Measure.restrict_restrict hpre_meas,
    Set.inter_eq_left.mpr Set.inter_subset_right, hpre_eq]

omit [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ n) ∞ M] in
lemma chartVolume_outside_zero {q : TangentBilin n M}
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace n)}
    {s : Set M} (hs : MeasurableSet s) (hdisj : s ∩ e.source = ∅) :
    chartVolume n q e s = 0 := by
  rw [chartVolume_apply' hs, hdisj, Set.image_empty, Measure.restrict_empty, lintegral_zero_measure]

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- Transition map `Φ = e₂' ∘ e₁'.symm` between two atlas charts preserves the open half-space
`{y : Euc n | 0 < y 0}` and is `C^∞` on the open interior overlap. -/
lemma chart_transition_interior {e₁ e₂ : OpenPartialHomeomorph M (EuclideanHalfSpace n)}
    (he₁ : e₁ ∈ atlas (EuclideanHalfSpace n) M) (he₂ : e₂ ∈ atlas (EuclideanHalfSpace n) M) :
    let e₁' := e₁.extend (𝓡∂ n)
    let e₂' := e₂.extend (𝓡∂ n)
    let Φ : Euc n → Euc n := e₂' ∘ e₁'.symm
    let O₁ : Set (Euc n) := (e₁' '' (e₁.source ∩ e₂.source)) ∩ {y : Euc n | 0 < y 0}
    IsOpen O₁ ∧ ContDiffOn ℝ ∞ Φ O₁ ∧
      (∀ x ∈ e₁.source ∩ e₂.source, 0 < (e₁' x) 0 → 0 < (e₂' x) 0) ∧
      ∀ y ∈ O₁, ∀ i : Fin n,
        chartTangentVec n e₁ ((𝓡∂ n).symm y) i =
          ∑ k : Fin n, (fderiv ℝ Φ y (EuclideanSpace.single i 1)) k •
            chartTangentVec n e₂ ((𝓡∂ n).symm (Φ y)) k := by
  intro e₁' e₂' Φ O₁
  have htrans12 : e₁.symm.trans e₂ ∈ contDiffGroupoid ∞ (𝓡∂ n) :=
    StructureGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡∂ n)) he₁ he₂
  have htrans21 : e₂.symm.trans e₁ ∈ contDiffGroupoid ∞ (𝓡∂ n) :=
    StructureGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡∂ n)) he₂ he₁
  have hU₁_eq : e₁' '' (e₁.source ∩ e₂.source) =
      {y : Euc n | 0 ≤ y 0} ∩ (𝓡∂ n).symm ⁻¹' (e₁.symm.trans e₂).source := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      refine ⟨(e₁ x).2, ?_⟩
      have hlr : (𝓡∂ n).symm (e₁' x) = e₁ x := (𝓡∂ n).left_inv (e₁ x)
      change (𝓡∂ n).symm (e₁' x) ∈ (e₁.symm.trans e₂).source
      rw [hlr]
      exact ⟨e₁.map_source hx1, by simpa [e₁.left_inv hx1] using hx2⟩
    · rintro ⟨hy0, hyt, hys⟩
      have hy_r : y ∈ Set.range (𝓡∂ n) := by rw [halfSpace_range]; exact hy0
      refine ⟨e₁.symm ((𝓡∂ n).symm y), ⟨e₁.map_target hyt, hys⟩, ?_⟩
      change (𝓡∂ n) (e₁ (e₁.symm ((𝓡∂ n).symm y))) = y
      rw [e₁.right_inv hyt, (𝓡∂ n).right_inv hy_r]
  have hO₁_open : IsOpen O₁ := by
    have hO₁_eq : O₁ = ((𝓡∂ n).symm ⁻¹' (e₁.symm.trans e₂).source) ∩ {y : Euc n | 0 < y 0} := by
      ext y
      simp only [O₁, hU₁_eq, Set.mem_inter_iff]
      exact ⟨fun ⟨⟨_, h⟩, hp⟩ => ⟨h, hp⟩, fun ⟨h, hp⟩ => ⟨⟨show 0 ≤ y 0 from hp.le, h⟩, hp⟩⟩
    rw [hO₁_eq]
    exact ((e₁.symm.trans e₂).open_source.preimage (𝓡∂ n).continuous_symm).inter
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))
  have hcd12 : ContDiffOn ℝ ∞ Φ (e₁' '' (e₁.source ∩ e₂.source)) := by
    have h := mem_groupoid_of_pregroupoid.mp htrans12 |>.1
    have hsrc : (𝓡∂ n) '' (e₁.symm.trans e₂).source = e₁' '' (e₁.source ∩ e₂.source) := by
      rw [hU₁_eq]
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.2, by change (𝓡∂ n).symm ((𝓡∂ n) z) ∈ (e₁.symm.trans e₂).source; rwa
          [(𝓡∂ n).left_inv z]⟩
      · rintro ⟨hy0, hz⟩
        exact ⟨(𝓡∂ n).symm y, hz, (𝓡∂ n).right_inv (by rwa [halfSpace_range])⟩
    have hfun : ∀ y ∈ e₁' '' (e₁.source ∩ e₂.source),
        ((𝓡∂ n) ∘ (e₁.symm.trans e₂) ∘ (𝓡∂ n).symm) y = Φ y := fun _ _ => rfl
    refine (h.mono fun y hy => ?_).congr hfun
    rw [← hsrc] at hy; rcases hy with ⟨z, hz, rfl⟩
    exact ⟨by
      change (𝓡∂ n).symm ((𝓡∂ n) z) ∈ (e₁.symm.trans e₂).source
      rwa [(𝓡∂ n).left_inv z], ⟨z, rfl⟩⟩
  have hcd_O₁ : ContDiffOn ℝ ∞ Φ O₁ := hcd12.mono Set.inter_subset_left
  have hint_pres : ∀ x ∈ e₁.source ∩ e₂.source, 0 < (e₁' x) 0 → 0 < (e₂' x) 0 := by
    intro x hx hpos
    have hy1 : e₁' x ∈ O₁ := ⟨⟨x, hx, rfl⟩, hpos⟩
    let Ψ : Euc n → Euc n := e₁' ∘ e₂'.symm
    have hcd21 : ContDiffOn ℝ ∞ Ψ (e₂' '' (e₁.source ∩ e₂.source)) := by
      have h := mem_groupoid_of_pregroupoid.mp htrans21 |>.1
      have hsrc : (𝓡∂ n) '' (e₂.symm.trans e₁).source = e₂' '' (e₁.source ∩ e₂.source) := by
        ext y
        constructor
        · rintro ⟨z, ⟨hzt, hzs⟩, rfl⟩
          exact ⟨e₂.symm z, ⟨hzs, e₂.map_target hzt⟩,
            by change (𝓡∂ n) (e₂ (e₂.symm z)) = _; rw [e₂.right_inv hzt]⟩
        · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
          exact ⟨e₂ u, ⟨e₂.map_source hu2, by simpa [e₂.left_inv hu2] using hu1⟩, rfl⟩
      refine (h.mono fun y hy => ?_).congr fun _ _ => rfl
      rw [← hsrc] at hy; rcases hy with ⟨z, hz, rfl⟩
      exact ⟨by
        change (𝓡∂ n).symm ((𝓡∂ n) z) ∈ (e₂.symm.trans e₁).source
        rwa [(𝓡∂ n).left_inv z], ⟨z, rfl⟩⟩
    have hΦx : Φ (e₁' x) = e₂' x := by
      change e₂' (e₁'.symm (e₁' x)) = e₂' x
      have hx1' : x ∈ e₁'.source := by simpa [e₁', OpenPartialHomeomorph.extend_source] using hx.1
      rw [e₁'.left_inv hx1']
    have hstrict : HasStrictFDerivAt Φ (fderiv ℝ Φ (e₁' x)) (e₁' x) :=
      (hcd_O₁.contDiffAt (hO₁_open.mem_nhds hy1)).hasStrictFDerivAt (by simp)
    have hy2_mem : e₂' x ∈ e₂' '' (e₁.source ∩ e₂.source) := ⟨x, hx, rfl⟩
    have hU₂_sub : e₂' '' (e₁.source ∩ e₂.source) ⊆ Set.range (𝓡∂ n) := by
      rintro _ ⟨u, _, rfl⟩
      exact ⟨e₂ u, rfl⟩
    have hU₂_nhds : e₂' '' (e₁.source ∩ e₂.source) ∈ 𝓝[Set.range (𝓡∂ n)] (e₂' x) := by
      have hopen : IsOpen ((𝓡∂ n).symm ⁻¹' (e₂.symm.trans e₁).source) :=
        (e₂.symm.trans e₁).open_source.preimage (𝓡∂ n).continuous_symm
      have hmem : e₂' x ∈ (𝓡∂ n).symm ⁻¹' (e₂.symm.trans e₁).source := by
        change (𝓡∂ n).symm ((𝓡∂ n) (e₂ x)) ∈ (e₂.symm.trans e₁).source
        rw [(𝓡∂ n).left_inv (e₂ x)]
        exact ⟨e₂.map_source hx.2, by simpa [e₂.left_inv hx.2] using hx.1⟩
      refine mem_nhdsWithin.mpr ⟨_, hopen, hmem, fun y ⟨hym, hyr⟩ => ?_⟩
      refine ⟨e₂.symm ((𝓡∂ n).symm y), ⟨hym.2, e₂.map_target hym.1⟩, ?_⟩
      change (𝓡∂ n) (e₂ (e₂.symm ((𝓡∂ n).symm y))) = y
      rw [e₂.right_inv hym.1, (𝓡∂ n).right_inv hyr]
    have hΨ_fd : HasFDerivWithinAt Ψ
        (fderivWithin ℝ Ψ (e₂' '' (e₁.source ∩ e₂.source)) (e₂' x))
        (Set.range (𝓡∂ n)) (e₂' x) :=
      ((hcd21.differentiableOn smooth_ne_zero)
        (e₂' x) hy2_mem).hasFDerivWithinAt.mono_of_mem_nhdsWithin
        hU₂_nhds
    let L : Euc n →L[ℝ] Euc n := fderiv ℝ Φ (e₁' x)
    let R : Euc n →L[ℝ] Euc n := fderivWithin ℝ Ψ (e₂' '' (e₁.source ∩ e₂.source)) (e₂' x)
    have hΦ_maps : ∀ᶠ y in 𝓝 (e₁' x), Φ y ∈ Set.range (𝓡∂ n) := by
      refine Filter.eventually_of_mem (hO₁_open.mem_nhds hy1) fun y hy => ?_
      rcases hy.1 with ⟨u, ⟨hu1, hu2⟩, rfl⟩
      have hu1' : u ∈ e₁'.source := by simpa [e₁', OpenPartialHomeomorph.extend_source] using hu1
      change e₂' (e₁'.symm (e₁' u)) ∈ Set.range (𝓡∂ n)
      rw [e₁'.left_inv hu1']
      exact ⟨e₂ u, rfl⟩
    have hRL : R.comp L = ContinuousLinearMap.id ℝ (Euc n) := by
      have hcomp : HasFDerivAt (Ψ ∘ Φ) (R.comp L) (e₁' x) := by
        have hΨ_fd' : HasFDerivWithinAt Ψ R (Set.range (𝓡∂ n)) (Φ (e₁' x)) := hΦx.symm ▸ hΨ_fd
        exact hΨ_fd'.comp_hasFDerivAt (e₁' x) hstrict.hasFDerivAt hΦ_maps
      have hid : Ψ ∘ Φ =ᶠ[𝓝 (e₁' x)] id := by
        refine Filter.eventually_of_mem (hO₁_open.mem_nhds hy1) fun y hy => ?_
        rcases hy.1 with ⟨u, ⟨hu1, hu2⟩, rfl⟩
        have hu1' : u ∈ e₁'.source := by simpa [e₁', OpenPartialHomeomorph.extend_source] using hu1
        have hu2' : u ∈ e₂'.source := by simpa [e₂', OpenPartialHomeomorph.extend_source] using hu2
        change e₁' (e₂'.symm (e₂' (e₁'.symm (e₁' u)))) = e₁' u
        rw [e₁'.left_inv hu1', e₂'.left_inv hu2']
      exact (hcomp.congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id (e₁' x))
    have hinj : Function.Injective L := fun v₁ v₂ hv => by
      have := congr_arg R hv
      simpa using (congr_arg (fun T => T v₁) hRL).symm.trans
        (this.trans (congr_arg (fun T => T v₂) hRL))
    let Leq : Euc n ≃L[ℝ] Euc n :=
      (LinearEquiv.ofBijective L.toLinearMap
        ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
    have hstrict_eq : HasStrictFDerivAt Φ (Leq : Euc n →L[ℝ] Euc n) (e₁' x) := hstrict
    have hmap : Filter.map Φ (𝓝 (e₁' x)) = 𝓝 (e₂' x) := by
      rw [← hΦx]
      exact hstrict_eq.map_nhds_eq_of_equiv
    have hrange_nhds : Set.range (𝓡∂ n) ∈ 𝓝 (e₂' x) := by
      rw [← hmap]
      exact hΦ_maps
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hrange_nhds
    by_contra hle
    have h0 : (e₂' x) 0 = 0 := le_antisymm (le_of_not_gt hle) (e₂ x).2
    let w : Euc n := e₂' x - (ε / 2) • EuclideanSpace.single 0 1
    have hw_ball : w ∈ Metric.ball (e₂' x) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : w - e₂' x = -((ε / 2) • (EuclideanSpace.single 0 (1 : ℝ) : Euc n)) := by
        simp [w]
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε),
        PiLp.norm_single, norm_one, mul_one]
      linarith
    have hw_range : 0 ≤ w 0 := by
      have := hball hw_ball
      rwa [halfSpace_range] at this
    have hw_neg : w 0 = -(ε / 2) := by simp [w, h0]
    linarith
  refine ⟨hO₁_open, hcd_O₁, hint_pres, fun y hy i => ?_⟩
  rcases hy.1 with ⟨x, ⟨hx1, hx2⟩, rfl⟩
  let z₁ : EuclideanHalfSpace n := (𝓡∂ n).symm (e₁' x)
  have hz₁_eq : z₁ = e₁ x := (𝓡∂ n).left_inv (e₁ x)
  have hz₁ : z₁ ∈ e₁.target := hz₁_eq ▸ e₁.map_source hx1
  have hΦx : Φ (e₁' x) = e₂' x := by
    have hx1' : x ∈ e₁'.source := by simpa [e₁', OpenPartialHomeomorph.extend_source] using hx1
    exact congr_arg e₂' (e₁'.left_inv hx1')
  let z₂ : EuclideanHalfSpace n := (𝓡∂ n).symm (Φ (e₁' x))
  have hz₂_eq : z₂ = e₂ x := by dsimp [z₂]; rw [hΦx]; exact (𝓡∂ n).left_inv (e₂ x)
  have hz₂ : z₂ ∈ e₂.target := hz₂_eq ▸ e₂.map_source hx2
  have hsymm_eq : e₁.symm z₁ = e₂.symm z₂ := by
    rw [hz₁_eq, hz₂_eq, e₁.left_inv hx1, e₂.left_inv hx2]
  have hcomp_ev : (e₂ ∘ e₁.symm) =ᶠ[𝓝 z₁] fun z => e₂ (e₁.symm z) := Filter.EventuallyEq.rfl
  have he₁_ev : e₁.symm =ᶠ[𝓝 z₁] e₂.symm ∘ (e₂ ∘ e₁.symm) := by
    have hnhds : e₁.target ∩ e₁.symm ⁻¹' e₂.source ∈ 𝓝 z₁ :=
      (e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source).mem_nhds
        ⟨hz₁, by simpa [hz₁_eq, e₁.left_inv hx1] using hx2⟩
    refine Filter.eventually_of_mem hnhds fun z hz => ?_
    exact (e₂.left_inv hz.2).symm
  have hm_e₁ : MDifferentiableAt (𝓡∂ n) (𝓡∂ n) e₁.symm z₁ :=
    (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas he₁) hz₁).mdifferentiableAt smooth_ne_zero
  have hm_e₂ : MDifferentiableAt (𝓡∂ n) (𝓡∂ n) e₂ (e₁.symm z₁) :=
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he₂) (by
      simpa [hz₁_eq, e₁.left_inv hx1] using hx2)).mdifferentiableAt smooth_ne_zero
  have hm_e₂s : MDifferentiableAt (𝓡∂ n) (𝓡∂ n) e₂.symm (e₂ (e₁.symm z₁)) :=
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he₂) (by
      rw [hz₁_eq, e₁.left_inv hx1]
      exact e₂.map_source hx2)).mdifferentiableAt smooth_ne_zero
  have hchain : mfderiv (𝓡∂ n) (𝓡∂ n) e₁.symm z₁ =
      (mfderiv (𝓡∂ n) (𝓡∂ n) e₂.symm (e₂ (e₁.symm z₁))).comp
        (mfderiv (𝓡∂ n) (𝓡∂ n) (e₂ ∘ e₁.symm) z₁) := by
    rw [he₁_ev.mfderiv_eq]
    exact mfderiv_comp z₁ hm_e₂s (hm_e₂.comp z₁ hm_e₁)
  have hmd_eq : mfderiv (𝓡∂ n) (𝓡∂ n) (e₂ ∘ e₁.symm) z₁ = fderiv ℝ Φ (e₁' x) := by
    have hmd : MDifferentiableAt (𝓡∂ n) (𝓡∂ n) (e₂ ∘ e₁.symm) z₁ := hm_e₂.comp z₁ hm_e₁
    simp only [mfderiv, hmd, ↓reduceIte]
    have hfd : HasFDerivAt Φ (fderiv ℝ Φ (e₁' x)) (e₁' x) :=
      (hcd_O₁.contDiffAt (hO₁_open.mem_nhds hy)).differentiableAt (by simp) |>.hasFDerivAt
    have hfdw : HasFDerivWithinAt (writtenInExtChartAt (𝓡∂ n) (𝓡∂ n) z₁ (e₂ ∘ e₁.symm))
        (fderiv ℝ Φ (e₁' x)) (Set.range (𝓡∂ n)) (extChartAt (𝓡∂ n) z₁ z₁) := by
      have hext : extChartAt (𝓡∂ n) z₁ z₁ = e₁' x := by
        simp [z₁, hz₁_eq]; rfl
      rw [hext]
      exact hfd.hasFDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_eventually_nhds
          (Filter.eventually_of_mem (hO₁_open.mem_nhds hy) fun w _ => rfl)) rfl
    exact hfdw.fderivWithin (halfSpace_uniqueDiffOn _ (by simp))
  have hz₂_eq' : e₂ (e₁.symm z₁) = z₂ := by rw [hz₁_eq, e₁.left_inv hx1, hz₂_eq]
  have hv_exp : fderiv ℝ Φ (e₁' x) (EuclideanSpace.single i 1) =
      ∑ k : Fin n, WithLp.ofLp (fderiv ℝ Φ (e₁' x) (EuclideanSpace.single i 1)) k •
        (EuclideanSpace.single k 1 : Euc n) := by
    ext r; simp [EuclideanSpace.single, Pi.single_apply]
  have h1 := congr_arg (fun L => L (EuclideanSpace.single i 1)) hchain
  let L₂ : Euc n →L[ℝ] TangentSpace (𝓡∂ n) (e₂.symm (e₂ (e₁.symm z₁))) :=
    mfderiv (𝓡∂ n) (𝓡∂ n) e₂.symm (e₂ (e₁.symm z₁))
  have h1' : mfderiv (𝓡∂ n) (𝓡∂ n) e₁.symm z₁ (EuclideanSpace.single i 1) =
      L₂ (fderiv ℝ Φ (e₁' x) (EuclideanSpace.single i 1)) := by
    change mfderiv (𝓡∂ n) (𝓡∂ n) e₁.symm z₁ (EuclideanSpace.single i 1) =
      L₂ (mfderiv (𝓡∂ n) (𝓡∂ n) (e₂ ∘ e₁.symm) z₁ (EuclideanSpace.single i 1)) at h1
    rwa [hmd_eq] at h1
  rw [hv_exp, map_sum L₂] at h1'
  have h2 : mfderiv (𝓡∂ n) (𝓡∂ n) e₁.symm z₁ (EuclideanSpace.single i 1) =
      ∑ k : Fin n, WithLp.ofLp (fderiv ℝ Φ (e₁' x) (EuclideanSpace.single i 1)) k •
        mfderiv (𝓡∂ n) (𝓡∂ n) e₂.symm (e₂ (e₁.symm z₁)) (EuclideanSpace.single k 1) :=
    h1'.trans (Finset.sum_congr rfl fun k _ => L₂.map_smul _ _)
  clear h1 h1' L₂ hchain hm_e₂s
  rw [hz₂_eq'] at h2
  exact h2

omit [CompactSpace M] [T2Space M] in
/-- Two atlas charts assign the exact same Riemannian measure to every Borel subset of their
overlap. -/
lemma chartVolume_eq_on_overlap {q : TangentBilin n M} (hq : IsRiemannianMetric n q)
    {e₁ e₂ : OpenPartialHomeomorph M (EuclideanHalfSpace n)}
    (he₁ : e₁ ∈ atlas (EuclideanHalfSpace n) M) (he₂ : e₂ ∈ atlas (EuclideanHalfSpace n) M)
    {s : Set M} (hs : MeasurableSet s) (hsub : s ⊆ e₁.source ∩ e₂.source) :
    chartVolume n q e₁ s = chartVolume n q e₂ s := by
  obtain ⟨hO₁_open, hcd_O₁, hint12, hframe⟩ := chart_transition_interior he₁ he₂
  obtain ⟨_, _, hint21, _⟩ := chart_transition_interior he₂ he₁
  let e₁' := e₁.extend (𝓡∂ n)
  let e₂' := e₂.extend (𝓡∂ n)
  let Φ : Euc n → Euc n := e₂' ∘ e₁'.symm
  let ρ₁ : Euc n → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (Real.sqrt (chartMetricMatrix n q e₁ ((𝓡∂ n).symm y)).det)
  let ρ₂ : Euc n → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (Real.sqrt (chartMetricMatrix n q e₂ ((𝓡∂ n).symm y)).det)
  rw [chartVolume_apply' hs, chartVolume_apply' hs,
    Set.inter_eq_left.mpr (hsub.trans Set.inter_subset_left),
    Set.inter_eq_left.mpr (hsub.trans Set.inter_subset_right)]
  let S₁ : Set (Euc n) := (e₁' '' s) ∩ {y : Euc n | 0 < y 0}
  let S₂ : Set (Euc n) := (e₂' '' s) ∩ {y : Euc n | 0 < y 0}
  have hmeas_img : ∀ (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)),
      s ⊆ e.source → MeasurableSet ((e.extend (𝓡∂ n)) '' s) := by
    intro e hse
    let e' := e.extend (𝓡∂ n)
    have hT : MeasurableSet e'.target := measurableSet_extend_target e
    have heq : e' '' s = e'.symm ⁻¹' s ∩ e'.target := by
      ext y
      constructor
      · rintro ⟨x, hxs, rfl⟩
        have hx' : x ∈ e'.source := by simpa [e'] using hse hxs
        exact ⟨by simpa [e'.left_inv hx'] using hxs, e'.map_source hx'⟩
      · rintro ⟨hys, hyT⟩
        exact ⟨e'.symm y, hys, e'.right_inv hyT⟩
    rw [heq]
    have hcont : ContinuousOn e'.symm e'.target :=
      e.continuousOn_symm.comp (𝓡∂ n).continuous_symm.continuousOn fun y hy => hy.2
    have hm := (continuousOn_iff_continuous_domRestrict.mp hcont).measurable hs
    convert (MeasurableEmbedding.subtype_coe hT).measurableSet_image.mpr hm using 1
    ext y
    simp [and_comm]
  have hpos_meas : MeasurableSet {y : Euc n | 0 < y 0} :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).measurableSet
  have hS₁_meas : MeasurableSet S₁ :=
    (hmeas_img e₁ (hsub.trans Set.inter_subset_left)).inter hpos_meas
  have htrim : ∀ (A : Set (Euc n)) (f : Euc n → ℝ≥0∞),
      A ⊆ {y : Euc n | 0 ≤ y 0} → ∫⁻ y in A, f y = ∫⁻ y in A ∩ {y : Euc n | 0 < y 0}, f y := by
    intro A f hA
    have hdiff : A \ (A ∩ {y : Euc n | 0 < y 0}) ⊆ {y : Euc n | y 0 = 0} := by
      intro y ⟨hyA, hynot⟩
      have h0 : 0 ≤ y 0 := hA hyA
      have hle : y 0 ≤ 0 := le_of_not_gt fun hp => hynot ⟨hyA, hp⟩
      exact le_antisymm hle h0
    have hnull : volume (A \ (A ∩ {y : Euc n | 0 < y 0})) = 0 :=
      measure_mono_null hdiff halfSpace_hyperplane_null
    have hae : Measure.restrict volume A = Measure.restrict volume (A ∩ {y : Euc n | 0 < y 0}) :=
      Measure.restrict_congr_set (by
        refine measure_mono_null (fun y hy => ?_) hnull
        change ¬ (y ∈ A) = (y ∈ A ∩ {y : Euc n | 0 < y 0}) at hy
        simp only [eq_iff_iff, Set.mem_inter_iff] at hy
        exact ⟨by tauto, by tauto⟩)
    rw [hae]
  have hsub1 : e₁' '' s ⊆ {y : Euc n | 0 ≤ y 0} := by rintro _ ⟨x, _, rfl⟩; exact (e₁ x).2
  have hsub2 : e₂' '' s ⊆ {y : Euc n | 0 ≤ y 0} := by rintro _ ⟨x, _, rfl⟩; exact (e₂ x).2
  rw [htrim (e₁' '' s) ρ₁ hsub1, htrim (e₂' '' s) ρ₂ hsub2]
  have himg_eq : Φ '' S₁ = S₂ := by
    ext y
    constructor
    · rintro ⟨w, ⟨⟨x, hxs, rfl⟩, hwpos⟩, rfl⟩
      have hx1' : x ∈ e₁'.source := by
        simpa [e₁', OpenPartialHomeomorph.extend_source] using (hsub hxs).1
      have hΦx : Φ (e₁' x) = e₂' x := congr_arg e₂' (e₁'.left_inv hx1')
      rw [hΦx]
      exact ⟨⟨x, hxs, rfl⟩, hint12 x (hsub hxs) hwpos⟩
    · rintro ⟨⟨x, hxs, rfl⟩, hypos⟩
      have hx1' : x ∈ e₁'.source := by
        simpa [e₁', OpenPartialHomeomorph.extend_source] using (hsub hxs).1
      refine ⟨e₁' x, ⟨⟨x, hxs, rfl⟩, hint21 x ⟨(hsub hxs).2, (hsub hxs).1⟩ hypos⟩,
        congr_arg e₂' (e₁'.left_inv hx1')⟩
  have hS₁_sub : S₁ ⊆ (e₁' '' (e₁.source ∩ e₂.source)) ∩ {y : Euc n | 0 < y 0} :=
    Set.inter_subset_inter_left _ (Set.image_mono hsub)
  have hfd : ∀ y ∈ S₁, HasFDerivWithinAt Φ (fderiv ℝ Φ y) S₁ y := fun y hy =>
    ((hcd_O₁.contDiffAt (hO₁_open.mem_nhds (hS₁_sub hy))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn Φ S₁ := by
    rintro _ ⟨⟨x₁, hx₁, rfl⟩, _⟩ _ ⟨⟨x₂, hx₂, rfl⟩, _⟩ heq
    have h1' : x₁ ∈ e₁'.source := by
      simpa [e₁', OpenPartialHomeomorph.extend_source] using (hsub hx₁).1
    have h2' : x₂ ∈ e₁'.source := by
      simpa [e₁', OpenPartialHomeomorph.extend_source] using (hsub hx₂).1
    have h12' : x₁ ∈ e₂'.source := by
      simpa [e₂', OpenPartialHomeomorph.extend_source] using (hsub hx₁).2
    have h22' : x₂ ∈ e₂'.source := by
      simpa [e₂', OpenPartialHomeomorph.extend_source] using (hsub hx₂).2
    change e₂' (e₁'.symm (e₁' x₁)) = e₂' (e₁'.symm (e₁' x₂)) at heq
    rw [e₁'.left_inv h1', e₁'.left_inv h2'] at heq
    have hx_eq : x₁ = x₂ := by
      have := congr_arg e₂'.symm heq
      rwa [e₂'.left_inv h12', e₂'.left_inv h22'] at this
    rw [hx_eq]
  change ∫⁻ y in S₁, ρ₁ y = ∫⁻ y in S₂, ρ₂ y
  rw [← himg_eq, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS₁_meas hfd hinj ρ₂]
  refine setLIntegral_congr_fun hS₁_meas fun y hy => ?_
  have hyO := hS₁_sub hy
  rcases hyO.1 with ⟨x, ⟨hx1, hx2⟩, rfl⟩
  have hx1' : x ∈ e₁'.source := by simpa [e₁', OpenPartialHomeomorph.extend_source] using hx1
  have hΦx : Φ (e₁' x) = e₂' x := congr_arg e₂' (e₁'.left_inv hx1')
  let J : Matrix (Fin n) (Fin n) ℝ := fun k i => (fderiv ℝ Φ (e₁' x) (EuclideanSpace.single i 1)) k
  have hJ_det : (fderiv ℝ Φ (e₁' x)).toLinearMap.det = J.det := by
    let B : Module.Basis (Fin n) ℝ (Euc n) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    rw [← LinearMap.det_toMatrix B]
    refine congr_arg Matrix.det (Matrix.ext fun k i => ?_)
    simp [B, J, LinearMap.toMatrix_apply]
  have hsymm_x : e₁.symm ((𝓡∂ n).symm (e₁' x)) = e₂.symm ((𝓡∂ n).symm (Φ (e₁' x))) := by
    have h1 : (𝓡∂ n).symm (e₁' x) = e₁ x := (𝓡∂ n).left_inv (e₁ x)
    have h2 : (𝓡∂ n).symm (Φ (e₁' x)) = e₂ x := by rw [hΦx]; exact (𝓡∂ n).left_inv (e₂ x)
    rw [h1, h2, e₁.left_inv hx1, e₂.left_inv hx2]
  have hmat : chartMetricMatrix n q e₁ ((𝓡∂ n).symm (e₁' x)) =
      Jᵀ * chartMetricMatrix n q e₂ ((𝓡∂ n).symm (Φ (e₁' x))) * J := by
    ext i j
    have hi := hframe (e₁' x) hyO i
    have hj := hframe (e₁' x) hyO j
    unfold chartMetricMatrix
    have hqeq : q (e₁.symm ((𝓡∂ n).symm (e₁' x))) (chartTangentVec n e₁ ((𝓡∂ n).symm (e₁' x)) i)
        (chartTangentVec n e₁ ((𝓡∂ n).symm (e₁' x)) j) =
      ∑ k : Fin n, ∑ l : Fin n, J k i *
        q (e₂.symm ((𝓡∂ n).symm (Φ (e₁' x)))) (chartTangentVec n e₂ ((𝓡∂ n).symm (Φ (e₁' x))) k)
          (chartTangentVec n e₂ ((𝓡∂ n).symm (Φ (e₁' x))) l) * J l j := by
      set v₁ := chartTangentVec n e₁ ((𝓡∂ n).symm (e₁' x)) i
      set v₂ := chartTangentVec n e₁ ((𝓡∂ n).symm (e₁' x)) j
      set w := chartTangentVec n e₂ ((𝓡∂ n).symm (Φ (e₁' x)))
      have h1 : v₁ = ∑ k : Fin n, J k i • w k := hi
      have h2 : v₂ = ∑ l : Fin n, J l j • w l := hj
      let q₁x : Euc n →L[ℝ] Euc n →L[ℝ] ℝ := q (e₁.symm ((𝓡∂ n).symm (e₁' x)))
      let q₂x : Euc n →L[ℝ] Euc n →L[ℝ] ℝ := q (e₂.symm ((𝓡∂ n).symm (Φ (e₁' x))))
      have hq12 : q₁x = q₂x := by dsimp [q₁x, q₂x]; rw [hsymm_x]
      change q₁x v₁ v₂ = ∑ k : Fin n, ∑ l : Fin n, J k i * q₂x (w k) (w l) * J l j
      let wk : Fin n → Euc n := fun k => w k
      have h1' : (v₁ : Euc n) = ∑ k : Fin n, J k i • wk k := h1
      have h2' : (v₂ : Euc n) = ∑ l : Fin n, J l j • wk l := h2
      have hbl : q₂x (∑ k : Fin n, J k i • wk k) (∑ l : Fin n, J l j • wk l) =
          ∑ k : Fin n, ∑ l : Fin n, J k i * q₂x (wk k) (wk l) * J l j := by
        rw [map_sum q₂x, sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [q₂x.map_smul, smul_apply, smul_eq_mul, map_sum (q₂x (wk k)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [(q₂x (wk k)).map_smul, smul_eq_mul]
        ring
      rw [hq12]; exact (congr_arg₂ (fun a b => q₂x a b) h1' h2').trans hbl
    rw [hqeq]
    change ∑ k : Fin n, ∑ l : Fin n, J k i *
        chartMetricMatrix n q e₂ ((𝓡∂ n).symm (Φ (e₁' x))) k l * J l j =
      ∑ l : Fin n, (∑ k : Fin n, J k i *
        chartMetricMatrix n q e₂ ((𝓡∂ n).symm (Φ (e₁' x))) k l) * J l j
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
  have hG₂_nonneg : 0 ≤ (chartMetricMatrix n q e₂ ((𝓡∂ n).symm (Φ (e₁' x)))).det := by
    have hz₂ : (𝓡∂ n).symm (Φ (e₁' x)) ∈ e₂.target := by
      rw [hΦx]
      change (𝓡∂ n).symm ((𝓡∂ n) (e₂ x)) ∈ e₂.target
      rw [(𝓡∂ n).left_inv (e₂ x)]
      exact e₂.map_source hx2
    exact (gram_det_pos_and_cometric (hq.1 _) _ (chartTangentVec_span he₂ hz₂)).2.1.le
  have hsqrt_eq : Real.sqrt (chartMetricMatrix n q e₁ ((𝓡∂ n).symm (e₁' x))).det =
      |(fderiv ℝ Φ (e₁' x)).det| *
        Real.sqrt (chartMetricMatrix n q e₂ ((𝓡∂ n).symm (Φ (e₁' x)))).det := by
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm, ← sq,
      Real.sqrt_mul (sq_nonneg J.det), Real.sqrt_sq_eq_abs]
    congr 2
    exact hJ_det.symm
  dsimp only [ρ₁, ρ₂]
  rw [hsqrt_eq, ENNReal.ofReal_mul (abs_nonneg _)]

omit [T2Space M] in
/-- On a compact manifold `M`, `riemannianVolume n q` restricts to `chartVolume n q e` on every
atlas chart `e`, hence decomposes over any finite atlas cover. -/
lemma riemannianVolume_eq_chart {q : TangentBilin n M} (hq : IsRiemannianMetric n q)
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace n)} (he : e ∈ atlas (EuclideanHalfSpace n) M)
    {s : Set M} (hs : MeasurableSet s) (hse : s ⊆ e.source) :
    riemannianVolume n q s = chartVolume n q e s := by
  have hcov : Set.univ ⊆ ⋃ x : M, (chartAt (EuclideanHalfSpace n) x).source := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, mem_chart_source (EuclideanHalfSpace n) x⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt (EuclideanHalfSpace n) x).source)
    (fun x => (chartAt (EuclideanHalfSpace n) x).open_source) hcov
  let N : ℕ := F.card
  let pts : Fin N → M := fun m => (F.equivFin.symm m).1
  let ch : Fin N → OpenPartialHomeomorph M (EuclideanHalfSpace n) :=
    fun m => chartAt (EuclideanHalfSpace n) (pts m)
  have hch_mem : ∀ m : Fin N, ch m ∈ atlas (EuclideanHalfSpace n) M :=
    fun m => chart_mem_atlas (EuclideanHalfSpace n) (pts m)
  let V : Fin N → Set M := fun m =>
    (ch m).source \ ⋃ j ∈ Finset.univ.filter (fun j : Fin N => j < m), (ch j).source
  have hV_meas : ∀ m : Fin N, MeasurableSet (V m) := fun m =>
    (ch m).open_source.measurableSet.diff
      (Finset.measurableSet_biUnion _ fun j _ => (ch j).open_source.measurableSet)
  have hV_disj : Pairwise (fun m₁ m₂ : Fin N => Disjoint (V m₁) (V m₂)) := by
    intro m₁ m₂ hne
    refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hx2.2 (Set.mem_iUnion₂.mpr ⟨m₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hx1.1⟩)
    · exact hx1.2 (Set.mem_iUnion₂.mpr ⟨m₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hx2.1⟩)
  have hV_union : (⋃ m : Fin N, V m) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
    have hxF := hF (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hxF
    rcases hxF with ⟨p, hpF, hxp⟩
    classical
    let S : Finset (Fin N) := Finset.univ.filter (fun m => x ∈ (ch m).source)
    have hSne : S.Nonempty := ⟨F.equivFin ⟨p, hpF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa [ch, pts] using hxp⟩⟩
    refine ⟨S.min' hSne, (Finset.mem_filter.mp (S.min'_mem hSne)).2, ?_⟩
    intro hmem
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨j, hjlt, hjx⟩
    exact not_lt_of_ge (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjx⟩)) hjlt
  let μ : Measure M := Measure.sum (fun m : Fin N => (chartVolume n q (ch m)).restrict (V m))
  have hμ_eq : riemannianVolume n q = μ := by
    apply le_antisymm
    · refine iSup₂_le fun e' he' => Measure.le_iff.mpr fun t ht => ?_
      have ht_part : t = ⋃ m : Fin N, t ∩ V m := by
        rw [← Set.inter_iUnion, hV_union, Set.inter_univ]
      have ht_disj : Pairwise (fun m₁ m₂ : Fin N => Disjoint (t ∩ V m₁) (t ∩ V m₂)) :=
        fun m₁ m₂ hne => (hV_disj hne).mono Set.inter_subset_right Set.inter_subset_right
      calc
        chartVolume n q e' t = ∑' m : Fin N, chartVolume n q e' (t ∩ V m) := by
          conv_lhs => rw [ht_part]
          exact measure_iUnion ht_disj fun m => ht.inter (hV_meas m)
        _ ≤ ∑' m : Fin N, chartVolume n q (ch m) (t ∩ V m) := by
          refine ENNReal.tsum_le_tsum fun m => ?_
          have htm : MeasurableSet (t ∩ V m) := ht.inter (hV_meas m)
          have hsp : t ∩ V m = (t ∩ V m ∩ e'.source) ∪ ((t ∩ V m) \ e'.source) :=
            (Set.inter_union_sdiff _ _).symm
          have hd : Disjoint (t ∩ V m ∩ e'.source) ((t ∩ V m) \ e'.source) :=
            disjoint_sdiff_self_right.mono_left Set.inter_subset_right
          have h1 : chartVolume n q e' (t ∩ V m) = chartVolume n q e' (t ∩ V m ∩ e'.source) := by
            conv_lhs => rw [hsp]
            rw [measure_union hd (htm.diff e'.open_source.measurableSet),
              chartVolume_outside_zero (htm.diff e'.open_source.measurableSet) (by ext; simp),
              add_zero]
          rw [h1, chartVolume_eq_on_overlap hq he' (hch_mem m)
            (htm.inter e'.open_source.measurableSet)
            (fun y ⟨⟨_, hyV⟩, hye'⟩ => ⟨hye', hyV.1⟩)]
          exact measure_mono Set.inter_subset_left
        _ = μ t := by
          simp [μ, Measure.restrict_apply ht]
    · refine Measure.le_iff.mpr fun t ht => ?_
      have ht_part : t = ⋃ m : Fin N, t ∩ V m := by
        rw [← Set.inter_iUnion, hV_union, Set.inter_univ]
      have ht_disj : Pairwise (fun m₁ m₂ : Fin N => Disjoint (t ∩ V m₁) (t ∩ V m₂)) :=
        fun m₁ m₂ hne => (hV_disj hne).mono Set.inter_subset_right Set.inter_subset_right
      calc
        μ t = ∑' m : Fin N, chartVolume n q (ch m) (t ∩ V m) := by
          simp [μ, Measure.restrict_apply ht]
        _ ≤ ∑' m : Fin N, riemannianVolume n q (t ∩ V m) := by
          refine ENNReal.tsum_le_tsum fun m => ?_
          have hle : chartVolume n q (ch m) ≤ riemannianVolume n q :=
            le_iSup₂ (f := fun e' _ => chartVolume n q e') (ch m) (hch_mem m)
          exact hle (t ∩ V m)
        _ = riemannianVolume n q t := by
          rw [← measure_iUnion ht_disj fun m => ht.inter (hV_meas m), ← ht_part]
  rw [hμ_eq, Measure.sum_apply _ hs]
  have hs_part : s = ⋃ m : Fin N, s ∩ V m := by
    rw [← Set.inter_iUnion, hV_union, Set.inter_univ]
  have hs_disj : Pairwise (fun m₁ m₂ : Fin N => Disjoint (s ∩ V m₁) (s ∩ V m₂)) :=
    fun m₁ m₂ hne => (hV_disj hne).mono Set.inter_subset_right Set.inter_subset_right
  calc
    ∑' m : Fin N, ((chartVolume n q (ch m)).restrict (V m)) s
        = ∑' m : Fin N, chartVolume n q e (s ∩ V m) := by
      refine tsum_congr fun m => ?_
      rw [Measure.restrict_apply hs]
      exact chartVolume_eq_on_overlap hq (hch_mem m) he (hs.inter (hV_meas m))
        (fun y ⟨hys, hyV⟩ => ⟨hyV.1, hse hys⟩)
    _ = chartVolume n q e s := by
      rw [← measure_iUnion hs_disj fun m => hs.inter (hV_meas m), ← hs_part]

omit [T2Space M] [IsManifold (𝓡∂ n) ∞ M] in
/-- Finite disjoint Borel partition of `M` subordinate to atlas charts. -/
lemma exists_finite_atlas_partition :
    ∃ (N : ℕ) (ch : Fin N → OpenPartialHomeomorph M (EuclideanHalfSpace n))
      (V : Fin N → Set M),
      (∀ m : Fin N, ch m ∈ atlas (EuclideanHalfSpace n) M) ∧
      (∀ m : Fin N, MeasurableSet (V m) ∧ V m ⊆ (ch m).source) ∧
      Pairwise (fun m₁ m₂ : Fin N => Disjoint (V m₁) (V m₂)) ∧
      (⋃ m : Fin N, V m) = Set.univ := by
  have hcov : Set.univ ⊆ ⋃ x : M, (chartAt (EuclideanHalfSpace n) x).source := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, mem_chart_source (EuclideanHalfSpace n) x⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt (EuclideanHalfSpace n) x).source)
    (fun x => (chartAt (EuclideanHalfSpace n) x).open_source) hcov
  let N : ℕ := F.card
  let ch : Fin N → OpenPartialHomeomorph M (EuclideanHalfSpace n) :=
    fun m => chartAt (EuclideanHalfSpace n) (F.equivFin.symm m).1
  let V : Fin N → Set M := fun m =>
    (ch m).source \ ⋃ j ∈ Finset.univ.filter (fun j : Fin N => j < m), (ch j).source
  refine ⟨N, ch, V, fun m => chart_mem_atlas _ _, fun m => ⟨?_, Set.sdiff_subset⟩, ?_, ?_⟩
  · exact (ch m).open_source.measurableSet.diff
      (Finset.measurableSet_biUnion _ fun j _ => (ch j).open_source.measurableSet)
  · intro m₁ m₂ hne
    refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hx2.2 (Set.mem_iUnion₂.mpr ⟨m₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hx1.1⟩)
    · exact hx1.2 (Set.mem_iUnion₂.mpr ⟨m₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hx2.1⟩)
  · ext x
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
    rcases Set.mem_iUnion.mp (hF (Set.mem_univ x)) with ⟨p, hp⟩
    rcases Set.mem_iUnion.mp hp with ⟨hpF, hxp⟩
    classical
    let S : Finset (Fin N) := Finset.univ.filter (fun m => x ∈ (ch m).source)
    have hSne : S.Nonempty := ⟨F.equivFin ⟨p, hpF⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ch] using hxp⟩⟩
    refine ⟨S.min' hSne, (Finset.mem_filter.mp (S.min'_mem hSne)).2, fun hmem => ?_⟩
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨j, hjlt, hjx⟩
    exact not_lt_of_ge (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjx⟩)) hjlt

omit [T2Space M] in
/-- Exact change of Riemannian volume measure: `dV_{q₂} = volRatio(q₁, q₂) · dV_{q₁}`, with
`x ↦ volRatio (q₁ x) (q₂ x)` continuous and strictly positive on compact `M`. -/
lemma riemannianVolume_withDensity_volRatio {q₁ q₂ : TangentBilin n M}
    (hq₁ : IsRiemannianMetric n q₁) (hq₂ : IsRiemannianMetric n q₂) :
    Continuous (fun x : M => volRatio (q₁ x) (q₂ x)) ∧
    (∀ x : M, 0 < volRatio (q₁ x) (q₂ x)) ∧
    riemannianVolume n q₂ =
      (riemannianVolume n q₁).withDensity
        (fun x : M => ENNReal.ofReal (volRatio (q₁ x) (q₂ x))) := by
  have hpos : ∀ x : M, 0 < volRatio (q₁ x) (q₂ x) := by
    intro x
    let e := chartAt (EuclideanHalfSpace n) x
    have he : e ∈ atlas (EuclideanHalfSpace n) M := chart_mem_atlas _ x
    have hx : x ∈ e.source := mem_chart_source _ x
    have hz : e x ∈ e.target := e.map_source hx
    have h1 := (volRatio_eq_chart (hq₁.1 (e.symm (e x))) (hq₂.1 (e.symm (e x)))
      (chartTangentVec n e (e x)) (chartTangentVec_span he hz)).1
    rwa [e.left_inv hx] at h1
  have hcont : Continuous (fun x : M => volRatio (q₁ x) (q₂ x)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    let e := chartAt (EuclideanHalfSpace n) x
    have he : e ∈ atlas (EuclideanHalfSpace n) M := chart_mem_atlas _ x
    have hx : x ∈ e.source := mem_chart_source _ x
    let num : EuclideanHalfSpace n → ℝ := fun z => Real.sqrt (chartMetricMatrix n q₂ e z).det
    let den : EuclideanHalfSpace n → ℝ := fun z => Real.sqrt (chartMetricMatrix n q₁ e z).det
    have hnum_c : ContinuousOn num e.target :=
      Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn
        (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
          (hq₂.2 e he i j).continuousOn))
    have hden_c : ContinuousOn den e.target :=
      Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn
        (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
          (hq₁.2 e he i j).continuousOn))
    have hden_ne : ∀ z ∈ e.target, den z ≠ 0 := fun z hz =>
      (Real.sqrt_pos.mpr
        (gram_det_pos_and_cometric (hq₁.1 _) _ (chartTangentVec_span he hz)).2.1).ne'
    have hquot : ContinuousOn (fun u : M => num (e u) / den (e u)) e.source :=
      (hnum_c.div hden_c hden_ne).comp e.continuousOn e.mapsTo
    have heq : (fun u : M => num (e u) / den (e u)) =ᶠ[𝓝 x]
        fun u : M => volRatio (q₁ u) (q₂ u) := by
      refine Filter.eventually_of_mem (e.open_source.mem_nhds hx) fun u hu => ?_
      have hz : e u ∈ e.target := e.map_source hu
      have hrel := (volRatio_eq_chart (hq₁.1 (e.symm (e u))) (hq₂.1 (e.symm (e u)))
        (chartTangentVec n e (e u)) (chartTangentVec_span he hz)).2
      have hdne : den (e u) ≠ 0 := hden_ne (e u) hz
      have hrel' : num (e u) = volRatio (q₁ (e.symm (e u))) (q₂ (e.symm (e u))) * den (e u) := hrel
      change num (e u) / den (e u) = volRatio (q₁ u) (q₂ u)
      rw [hrel', e.left_inv hu, mul_div_cancel_right₀ _ hdne]
    exact (hquot.continuousAt (e.open_source.mem_nhds hx)).congr heq
  refine ⟨hcont, hpos, Measure.ext fun s hs => ?_⟩
  obtain ⟨N, ch, V, hch, hV, hdisj, hunion⟩ := exists_finite_atlas_partition (n := n) (M := M)
  have hs_part : s = ⋃ m : Fin N, s ∩ V m := by
    rw [← Set.inter_iUnion, hunion, Set.inter_univ]
  have hs_disj : Pairwise (fun m₁ m₂ : Fin N => Disjoint (s ∩ V m₁) (s ∩ V m₂)) :=
    fun m₁ m₂ hne => (hdisj hne).mono Set.inter_subset_right Set.inter_subset_right
  let φ : M → ℝ≥0∞ := fun x => ENNReal.ofReal (volRatio (q₁ x) (q₂ x))
  suffices hpiece : ∀ m : Fin N,
      riemannianVolume n q₂ (s ∩ V m) = ((riemannianVolume n q₁).withDensity φ) (s ∩ V m) by
    conv_lhs => rw [hs_part]
    conv_rhs => rw [hs_part]
    rw [measure_iUnion hs_disj fun m => hs.inter (hV m).1,
      measure_iUnion hs_disj fun m => hs.inter (hV m).1]
    exact tsum_congr hpiece
  intro m
  set t := s ∩ V m
  have ht : MeasurableSet t := hs.inter (hV m).1
  have hsub : t ⊆ (ch m).source := Set.inter_subset_right.trans (hV m).2
  let e := ch m
  have he : e ∈ atlas (EuclideanHalfSpace n) M := hch m
  let e' := e.extend (𝓡∂ n)
  let ρ₁ : Euc n → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (Real.sqrt (chartMetricMatrix n q₁ e ((𝓡∂ n).symm y)).det)
  let ρ₂ : Euc n → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (Real.sqrt (chartMetricMatrix n q₂ e ((𝓡∂ n).symm y)).det)
  rw [riemannianVolume_eq_chart hq₂ he ht hsub, withDensity_apply _ ht]
  have hrestr : (riemannianVolume n q₁).restrict t = (chartVolume n q₁ e).restrict t := by
    refine Measure.ext fun u hu => ?_
    rw [Measure.restrict_apply hu, Measure.restrict_apply hu]
    exact riemannianVolume_eq_chart hq₁ he (hu.inter ht) (Set.inter_subset_right.trans hsub)
  rw [hrestr, ← withDensity_apply _ ht]
  let T : Set (Euc n) := e'.target
  have hT : MeasurableSet T := measurableSet_extend_target e
  let ν₁ : Measure (Euc n) := (volume.restrict T).withDensity ρ₁
  have haem : AEMeasurable e'.symm ν₁ :=
    aemeasurable_extend_symm ν₁ (by rw [withDensity_apply _ hT.compl,
      Measure.restrict_restrict hT.compl, Set.compl_inter_self, Measure.restrict_empty,
      lintegral_zero_measure])
  have hφ_meas : Measurable φ := hcont.measurable.ennreal_ofReal
  have hlhs : chartVolume n q₂ e t = ∫⁻ y in e' '' t, ρ₂ y ∂volume := by
    rw [chartVolume_apply' ht, Set.inter_eq_left.mpr hsub]
  have hrhs : ((chartVolume n q₁ e).withDensity φ) t =
      ∫⁻ y in e' '' t, φ (e'.symm y) * ρ₁ y ∂volume := by
    rw [withDensity_apply _ ht]
    rw [← lintegral_indicator ht]
    change ∫⁻ x, t.indicator φ x ∂(ν₁.map e'.symm) = _
    rw [lintegral_map' (hφ_meas.indicator ht).aemeasurable haem]
    have hρ₁_meas : AEMeasurable ρ₁ (volume.restrict T) :=
      ((continuousOn_chartDensity hq₁ he).aemeasurable hT).ennreal_ofReal
    have hwd := lintegral_withDensity_eq_lintegral_mul₀ (μ := volume.restrict T) hρ₁_meas
      (g := fun y => t.indicator φ (e'.symm y))
      ((hφ_meas.indicator ht).comp_aemeasurable
        (aemeasurable_extend_symm (volume.restrict T)
          (by rw [Measure.restrict_apply hT.compl, Set.compl_inter_self, measure_empty])))
    rw [hwd]
    have hpre_eq : e'.symm ⁻¹' t ∩ T = e' '' t := by
      ext y
      constructor
      · rintro ⟨hyt, hyT⟩
        exact ⟨e'.symm y, hyt, e'.right_inv hyT⟩
      · rintro ⟨x, hxt, rfl⟩
        have hx' : x ∈ e'.source := by
          simpa [e'] using hsub hxt
        exact ⟨by simpa [e'.left_inv hx'] using hxt, e'.map_source hx'⟩
    have himg_meas : MeasurableSet (e' '' t) := by
      rw [← hpre_eq]
      have hcont_s : ContinuousOn e'.symm T :=
        e.continuousOn_symm.comp (𝓡∂ n).continuous_symm.continuousOn fun y hy => hy.2
      have hm := (continuousOn_iff_continuous_domRestrict.mp hcont_s).measurable ht
      convert (MeasurableEmbedding.subtype_coe hT).measurableSet_image.mpr hm using 1
      ext y
      simp [and_comm]
    have hind : ∀ y ∈ T, (t.indicator φ (e'.symm y)) * ρ₁ y =
        (e' '' t).indicator (fun w => φ (e'.symm w) * ρ₁ w) y := by
      intro y hyT
      by_cases hyt : e'.symm y ∈ t
      · have hmem : y ∈ e' '' t := hpre_eq ▸ ⟨hyt, hyT⟩
        simp [Set.indicator_of_mem hyt, Set.indicator_of_mem hmem]
      · have hnot : y ∉ e' '' t := fun hm => hyt (hpre_eq.symm ▸ hm).1
        simp [Set.indicator_of_notMem hyt, Set.indicator_of_notMem hnot]
    have hsc : ∫⁻ a in T, (ρ₁ * fun y => t.indicator φ (e'.symm y)) a = ∫⁻ a in T,
      (e' '' t).indicator (fun w => φ (e'.symm w) * ρ₁ w) a :=
      setLIntegral_congr_fun hT fun y hy => (mul_comm _ _).trans (hind y hy)
    rw [hsc, lintegral_indicator himg_meas,
      Measure.restrict_restrict himg_meas,
      Set.inter_eq_left.mpr (by rw [← hpre_eq]; exact Set.inter_subset_right)]
  rw [hlhs, hrhs]
  have himg_meas : MeasurableSet (e' '' t) := by
    have hpre_eq : e' '' t = e'.symm ⁻¹' t ∩ T := by
      ext y
      constructor
      · rintro ⟨x, hxt, rfl⟩
        have hx' : x ∈ e'.source := by
          simpa [e'] using hsub hxt
        exact ⟨by simpa [e'.left_inv hx'] using hxt, e'.map_source hx'⟩
      · rintro ⟨hyt, hyT⟩
        exact ⟨e'.symm y, hyt, e'.right_inv hyT⟩
    rw [hpre_eq]
    have hcont_s : ContinuousOn e'.symm T :=
      e.continuousOn_symm.comp (𝓡∂ n).continuous_symm.continuousOn fun y hy => hy.2
    have hm := (continuousOn_iff_continuous_domRestrict.mp hcont_s).measurable ht
    convert (MeasurableEmbedding.subtype_coe hT).measurableSet_image.mpr hm using 1
    ext y
    simp [and_comm]
  refine setLIntegral_congr_fun himg_meas fun y hy => ?_
  rcases hy with ⟨x, hxt, rfl⟩
  have hxe : x ∈ e.source := hsub hxt
  have hx' : x ∈ e'.source := by simpa [e'] using hxe
  have hlr_x : (𝓡∂ n).symm (e' x) = e x := (𝓡∂ n).left_inv (e x)
  have hz : (𝓡∂ n).symm (e' x) ∈ e.target := hlr_x ▸ e.map_source hxe
  have hrel := (volRatio_eq_chart (hq₁.1 (e.symm ((𝓡∂ n).symm (e' x))))
    (hq₂.1 (e.symm ((𝓡∂ n).symm (e' x))))
    (chartTangentVec n e ((𝓡∂ n).symm (e' x))) (chartTangentVec_span he hz)).2
  have hsym : e.symm ((𝓡∂ n).symm (e' x)) = x := by
    rw [hlr_x, e.left_inv hxe]
  have hsym' : e'.symm (e' x) = x := e'.left_inv hx'
  dsimp only [ρ₁, ρ₂, φ]
  rw [hsym', ← ENNReal.ofReal_mul (hpos x).le]
  congr 1
  have hvr : volRatio (q₁ (e.symm ((𝓡∂ n).symm (e' x)))) (q₂ (e.symm ((𝓡∂ n).symm (e' x)))) =
      volRatio (q₁ x) (q₂ x) := by rw [hsym]
  exact hvr ▸ hrel

/-- Compact axis-aligned chart box cover of `M`: covers `M` by finitely many open sets `U m` whose
chart images lie inside closed cubes `box m ⊆ (e m).extend.target` of positive side `L m`. -/
def eucBox (a : Fin n → ℝ) (L : ℝ) : Set (Euc n) :=
  {y : Euc n | ∀ i : Fin n, y i ∈ Icc (a i) (a i + L)}

omit [NeZero n] in
lemma isCompact_eucBox (a : Fin n → ℝ) (L : ℝ) : IsCompact (eucBox a L) := by
  have heq : eucBox a L = (WithLp.toLp 2) '' (Set.pi Set.univ fun i : Fin n => Icc (a i) (a i +
    L)) := by
    ext y
    constructor
    · intro hy
      exact ⟨y.ofLp, fun i _ => hy i, rfl⟩
    · rintro ⟨u, hu, rfl⟩ i
      exact hu i trivial
  rw [heq]
  exact (isCompact_univ_pi fun i => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

omit [NeZero n] in
lemma measurableSet_eucBox (a : Fin n → ℝ) (L : ℝ) : MeasurableSet (eucBox a L) :=
  (isCompact_eucBox a L).isClosed.measurableSet

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ n) ∞ M] in
lemma exists_chart_box_cover :
    ∃ (N : ℕ) (ch : Fin N → OpenPartialHomeomorph M (EuclideanHalfSpace n))
      (U : Fin N → Set M) (a : Fin N → Fin n → ℝ) (L : Fin N → ℝ),
      (∀ m : Fin N, ch m ∈ atlas (EuclideanHalfSpace n) M) ∧
      (∀ m : Fin N, IsOpen (U m) ∧ U m ⊆ (ch m).source) ∧
      (⋃ m : Fin N, U m) = Set.univ ∧
      (∀ m : Fin N, 0 < L m) ∧
      (∀ m : Fin N, ((ch m).extend (𝓡∂ n)) '' U m ⊆ eucBox (a m) (L m)) ∧
      ∀ m : Fin N, eucBox (a m) (L m) ⊆ ((ch m).extend (𝓡∂ n)).target := by
  have hlocal : ∀ x : M,
      ∃ (U : Set M) (a : Fin n → ℝ) (L : ℝ),
        let e := chartAt (EuclideanHalfSpace n) x
        x ∈ U ∧ IsOpen U ∧ U ⊆ e.source ∧ 0 < L ∧
        (e.extend (𝓡∂ n)) '' U ⊆ eucBox a L ∧
        eucBox a L ⊆ (e.extend (𝓡∂ n)).target := by
    intro x
    let e := chartAt (EuclideanHalfSpace n) x
    let e' := e.extend (𝓡∂ n)
    have hx : x ∈ e.source := mem_chart_source _ x
    let y₀ : Euc n := e' x
    have hy₀_open : IsOpen ((𝓡∂ n).symm ⁻¹' e.target) :=
      e.open_target.preimage (𝓡∂ n).continuous_symm
    have hy₀_mem : y₀ ∈ (𝓡∂ n).symm ⁻¹' e.target := by
      change (𝓡∂ n).symm ((𝓡∂ n) (e x)) ∈ e.target
      rw [(𝓡∂ n).left_inv (e x)]
      exact e.map_source hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hy₀_open y₀ hy₀_mem
    let r : ℝ := ε / (4 * ((n : ℝ) + 1))
    have hr_pos : 0 < r := by positivity
    have hnorm_box : ∀ y : Euc n, (∀ i : Fin n, |y i - y₀ i| ≤ 2 * r) → y ∈ Metric.ball y₀ ε := by
      intro y hy
      rw [mem_ball, dist_eq_norm]
      have hsq : ‖y - y₀‖ ^ 2 ≤ (n : ℝ) * (2 * r) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc
          ∑ i : Fin n, ‖(y - y₀) i‖ ^ 2 ≤ ∑ _i : Fin n, (2 * r) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi := hy i
            rw [PiLp.sub_apply, Real.norm_eq_abs]
            nlinarith [abs_nonneg (y i - y₀ i)]
          _ = (n : ℝ) * (2 * r) ^ 2 := by simp
      have hlt : (n : ℝ) * (2 * r) ^ 2 < ε ^ 2 := by
        have hn1 : (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have h2r : (2 * r) ^ 2 = ε ^ 2 / (4 * ((n : ℝ) + 1) ^ 2) := by
          dsimp [r]
          field_simp
          ring
        rw [h2r]
        have hpos_d : (0 : ℝ) < 4 * ((n : ℝ) + 1) ^ 2 := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hpos_d]
        nlinarith [sq_pos_of_pos hε]
      nlinarith [norm_nonneg (y - y₀)]
    by_cases hbd : y₀ 0 = 0
    · let a : Fin n → ℝ := fun i => if i = 0 then 0 else y₀ i - r
      let W : Set (Euc n) := {y : Euc n | y 0 < 2 * r ∧ ∀ i : Fin n, i ≠ 0 → y i ∈ Ioo (y₀ i -
        r) (y₀ i + r)}
      have hW_open : IsOpen W := by
        have h0 : IsOpen {y : Euc n | y 0 < 2 * r} :=
          isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const
        have hrest : IsOpen {y : Euc n | ∀ i : Fin n, i ≠ 0 → y i ∈ Ioo (y₀ i - r) (y₀ i + r)} := by
          have : {y : Euc n | ∀ i : Fin n, i ≠ 0 → y i ∈ Ioo (y₀ i - r) (y₀ i + r)} =
              ⋂ i ∈ Finset.univ.filter (fun i : Fin n => i ≠ 0),
                (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i |> fun _ =>
                  (fun y : Euc n => y i) ⁻¹' Ioo (y₀ i - r) (y₀ i + r)) := by
            ext y
            simp
          rw [this]
          exact isOpen_biInter_finset fun i _ =>
            isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
        exact h0.inter hrest
      let U : Set M := e.source ∩ e' ⁻¹' W
      have hU_open : IsOpen U :=
        e.continuousOn.isOpen_inter_preimage e.open_source
          (hW_open.preimage (𝓡∂ n).continuous)
      have hxU : x ∈ U := ⟨hx, by linarith, fun i _ => ⟨by linarith, by linarith⟩⟩
      refine ⟨U, a, 2 * r, hxU, hU_open, Set.inter_subset_left, by positivity, ?_, ?_⟩
      · rintro _ ⟨u, ⟨_, huW⟩, rfl⟩ i
        by_cases hi : i = 0
        · subst hi
          refine ⟨by simp [a]; exact (e u).2, ?_⟩
          have h1 : (e' u) 0 < 2 * r := huW.1
          change (e' u) 0 ≤ (if (0 : Fin n) = 0 then 0 else y₀ 0 - r) + 2 * r
          simp [h1.le]
        · have hmem := huW.2 i hi
          simp only [a, if_neg hi]
          exact ⟨hmem.1.le, by linarith [hmem.2]⟩
      · intro y hy
        have hy0 : 0 ≤ y 0 := by simpa [a] using (hy 0).1
        refine ⟨hy0, hball (hnorm_box y fun i => ?_)⟩
        by_cases hi : i = 0
        · subst hi
          have h0 := hy 0
          simp only [a, ↓reduceIte, zero_add] at h0
          rw [hbd, sub_zero, abs_of_nonneg h0.1]
          exact h0.2
        · have hi' := hy i
          simp only [a, if_neg hi] at hi'
          rw [abs_le]
          exact ⟨by linarith [hi'.1], by linarith [hi'.2]⟩
    · have hy₀_pos : 0 < y₀ 0 := lt_of_le_of_ne (e x).2 (Ne.symm hbd)
      let δ : ℝ := min r (y₀ 0 / 2)
      have hδ_pos : 0 < δ := lt_min hr_pos (half_pos hy₀_pos)
      have hδ_le : δ ≤ r := min_le_left _ _
      let a : Fin n → ℝ := fun i => y₀ i - δ
      let W : Set (Euc n) := {y : Euc n | ∀ i : Fin n, y i ∈ Ioo (y₀ i - δ) (y₀ i + δ)}
      have hW_open : IsOpen W := by
        have : W = ⋂ i : Fin n, (fun y : Euc n => y i) ⁻¹' Ioo (y₀ i - δ) (y₀ i + δ) := by
          ext y
          simp [W]
        rw [this]
        exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
      let U : Set M := e.source ∩ e' ⁻¹' W
      have hU_open : IsOpen U :=
        e.continuousOn.isOpen_inter_preimage e.open_source (hW_open.preimage (𝓡∂ n).continuous)
      have hxU : x ∈ U := ⟨hx, fun i => ⟨by linarith, by linarith⟩⟩
      refine ⟨U, a, 2 * δ, hxU, hU_open, Set.inter_subset_left, by positivity, ?_, ?_⟩
      · rintro _ ⟨u, ⟨_, huW⟩, rfl⟩ i
        have hi := huW i
        refine ⟨hi.1.le, ?_⟩
        have h2 : (e' u) i < y₀ i + δ := hi.2
        change (e' u) i ≤ y₀ i - δ + 2 * δ
        linarith
      · intro y hy
        have h0 := hy 0
        have hδ0 : δ ≤ y₀ 0 / 2 := min_le_right _ _
        refine ⟨le_trans (sub_nonneg.mpr (hδ0.trans (half_le_self hy₀_pos.le))) h0.1,
          hball (hnorm_box y fun i => ?_)⟩
        have hi := hy i
        dsimp [a] at hi
        rw [abs_le]
        exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  choose U a L hU using hlocal
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U (fun x => (hU x).2.1)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, (hU x).1⟩)
  let N : ℕ := F.card
  let pt : Fin N → M := fun m => (F.equivFin.symm m).1
  refine ⟨N, fun m => chartAt _ (pt m), fun m => U (pt m), fun m => a (pt m), fun m => L (pt m),
    fun m => chart_mem_atlas _ _, fun m => ⟨(hU (pt m)).2.1, (hU (pt m)).2.2.1⟩, ?_,
    fun m => (hU (pt m)).2.2.2.1, fun m => (hU (pt m)).2.2.2.2.1,
    fun m => (hU (pt m)).2.2.2.2.2⟩
  ext x
  simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
  rcases Set.mem_iUnion.mp (hF (Set.mem_univ x)) with ⟨p, hp⟩
  rcases Set.mem_iUnion.mp hp with ⟨hpF, hxp⟩
  exact ⟨F.equivFin ⟨p, hpF⟩, by simpa [pt] using hxp⟩

omit [T2Space M] in
lemma isFiniteMeasure_riemannianVolume {q : TangentBilin n M} (hq : IsRiemannianMetric n q) :
    IsFiniteMeasure (riemannianVolume n q) := by
  obtain ⟨N, ch, U, a, L, hch, hU, hunion, _, hUbox, hboxT⟩ :=
    exists_chart_box_cover (n := n) (M := M)
  refine ⟨?_⟩
  have huniv : riemannianVolume n q Set.univ ≤ ∑ m : Fin N, riemannianVolume n q (U m) := by
    rw [← hunion]
    exact measure_iUnion_fintype_le _ _
  refine lt_of_le_of_lt huniv (ENNReal.sum_lt_top.mpr fun m _ => ?_)
  rw [riemannianVolume_eq_chart hq (hch m) (hU m).1.measurableSet (hU m).2,
    chartVolume_apply' (hU m).1.measurableSet, Set.inter_eq_left.mpr (hU m).2]
  have hle : ∫⁻ y in ((ch m).extend (𝓡∂ n)) '' U m,
      ENNReal.ofReal (Real.sqrt (chartMetricMatrix n q (ch m) ((𝓡∂ n).symm y)).det) ≤
    ∫⁻ y in eucBox (a m) (L m),
      ENNReal.ofReal (Real.sqrt (chartMetricMatrix n q (ch m) ((𝓡∂ n).symm y)).det) :=
    lintegral_mono_set (hUbox m)
  refine lt_of_le_of_lt hle ?_
  have hcpt : IsCompact (eucBox (a m) (L m)) := isCompact_eucBox (a m) (L m)
  have hcont : ContinuousOn
      (fun y : Euc n => Real.sqrt (chartMetricMatrix n q (ch m) ((𝓡∂ n).symm y)).det)
      (eucBox (a m) (L m)) :=
    (continuousOn_chartDensity hq (hch m)).mono (hboxT m)
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hcont
  let M₀ : ℝ := max C 0
  have hleC : ∫⁻ y in eucBox (a m) (L m),
      ENNReal.ofReal (Real.sqrt (chartMetricMatrix n q (ch m) ((𝓡∂ n).symm y)).det) ≤
    ∫⁻ _y in eucBox (a m) (L m), ENNReal.ofReal M₀ := by
    refine setLIntegral_mono' (measurableSet_eucBox _ _) fun y hy => ENNReal.ofReal_le_ofReal ?_
    have := (le_abs_self _).trans (hC y hy)
    exact this.trans (le_max_left _ _)
  refine lt_of_le_of_lt hleC ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcpt.measure_lt_top

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- Local-coordinate formula for `cometric (q x) (df₁ x) (df₂ x)` on an atlas chart `e`, plus
smoothness of `f ∘ e'.symm` on any compact box `box ⊆ e'.target` and global continuity of the
Dirichlet energy density. -/
lemma chart_cometric_formula {q : TangentBilin n M} (hq : IsRiemannianMetric n q)
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace n)} (he : e ∈ atlas (EuclideanHalfSpace n) M)
    (f₁ f₂ : smoothScalarSubmodule n M) {y : Euc n} (hy : y ∈ (e.extend (𝓡∂ n)).target) :
    let e' := e.extend (𝓡∂ n)
    let z := (𝓡∂ n).symm y
    let G := chartMetricMatrix n q e z
    let d₁ : Fin n → ℝ := fun i =>
      fderivWithin ℝ (f₁.1 ∘ e'.symm) (Set.range (𝓡∂ n)) y (EuclideanSpace.single i 1)
    let d₂ : Fin n → ℝ := fun i =>
      fderivWithin ℝ (f₂.1 ∘ e'.symm) (Set.range (𝓡∂ n)) y (EuclideanSpace.single i 1)
    cometric (q (e'.symm y)) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₁.1 (e'.symm y))
        (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₂.1 (e'.symm y)) =
      ∑ i : Fin n, ∑ j : Fin n, G⁻¹ i j * d₁ i * d₂ j := by
  intro e' z G d₁ d₂
  have hz : z ∈ e.target := hy.2
  have hy_r : y ∈ Set.range (𝓡∂ n) := by rw [halfSpace_range]; exact hy.1
  have hsym : e'.symm y = e.symm z := rfl
  have hderiv : ∀ (f : smoothScalarSubmodule n M) (i : Fin n),
      mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 (e.symm z) (chartTangentVec n e z i) =
        fderivWithin ℝ (f.1 ∘ e'.symm) (Set.range (𝓡∂ n)) y (EuclideanSpace.single i 1) := by
    intro f i
    have hcomp := mfderiv_comp z (f.2.mdifferentiable (by simp) (e.symm z))
      ((contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas he) hz).mdifferentiableAt smooth_ne_zero)
    have happ := congr_arg (fun L => L (EuclideanSpace.single i 1)) hcomp.symm
    change mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 (e.symm z) (chartTangentVec n e z i) =
      mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) (f.1 ∘ e.symm) z (EuclideanSpace.single i 1) at happ
    rw [happ]
    have hmd : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℝ) (f.1 ∘ e.symm) z :=
      (f.2.mdifferentiable smooth_ne_zero (e.symm z)).comp z
        ((contMDiffAt_symm_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas he) hz).mdifferentiableAt smooth_ne_zero)
    simp only [mfderiv, hmd, ↓reduceIte]
    have hz_val : (extChartAt (𝓡∂ n) z) z = y := (𝓡∂ n).right_inv hy_r
    have hw_eq : writtenInExtChartAt (𝓡∂ n) 𝓘(ℝ, ℝ) z (f.1 ∘ e.symm) = f.1 ∘ e'.symm := rfl
    rw [hz_val, hw_eq]; rfl
  obtain ⟨_, _, hcom⟩ := gram_det_pos_and_cometric (hq.1 (e.symm z))
    (chartTangentVec n e z) (chartTangentVec_span he hz)
  exact (hcom (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₁.1 (e.symm z)) (mfderiv (𝓡∂ n) 𝓘(ℝ,
    ℝ) f₂.1 (e.symm z))).trans
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      have h1 : (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₁.1 (e.symm z) (chartTangentVec n e z i) : ℝ) = d₁ i :=
        hderiv f₁ i
      have h2 : (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₂.1 (e.symm z) (chartTangentVec n e z j) : ℝ) = d₂ j :=
        hderiv f₂ j
      exact congr_arg₂ (· * ·) (congr_arg (G⁻¹ i j * ·) h1) h2)

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
lemma contDiffOn_comp_extend_symm {e : OpenPartialHomeomorph M (EuclideanHalfSpace n)}
    (he : e ∈ atlas (EuclideanHalfSpace n) M) (f : smoothScalarSubmodule n M) :
    ContDiffOn ℝ ∞ (f.1 ∘ (e.extend (𝓡∂ n)).symm) (e.extend (𝓡∂ n)).target := by
  have hcs : ContMDiffOn (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ (f.1 ∘ e.symm) e.target :=
    f.2.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he))
  intro y hy
  have hz : (𝓡∂ n).symm y ∈ e.target := hy.2
  have hy_r : y ∈ Set.range (𝓡∂ n) := by rw [halfSpace_range]; exact hy.1
  have h1 := (contMDiffWithinAt_iff.mp (hcs ((𝓡∂ n).symm y) hz)).2
  have hz_val : extChartAt (𝓡∂ n) ((𝓡∂ n).symm y) ((𝓡∂ n).symm y) = y :=
    (𝓡∂ n).right_inv hy_r
  rw [hz_val] at h1
  have hsub : (e.extend (𝓡∂ n)).target ⊆
      (𝓡∂ n).symm ⁻¹' e.target ∩ Set.range (𝓡∂ n) := fun w hw =>
    ⟨hw.2, by rw [halfSpace_range]; exact hw.1⟩
  have h1' : ContDiffWithinAt ℝ ∞ (f.1 ∘ (e.extend (𝓡∂ n)).symm)
      ((𝓡∂ n).symm ⁻¹' e.target ∩ Set.range (𝓡∂ n)) y := by
    have hcs_at := (contMDiffWithinAt_iff.mp (hcs ((𝓡∂ n).symm y) hz)).2
    have hpt : extChartAt (𝓡∂ n) ((𝓡∂ n).symm y) ((𝓡∂ n).symm y) = y := (𝓡∂ n).right_inv hy_r
    rw [hpt] at hcs_at
    refine hcs_at.mono fun w ⟨hw1, hw2⟩ => ⟨hw1, ?_⟩
    exact hw2
  exact h1'.mono hsub

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
lemma continuous_cometric_smooth {q : TangentBilin n M} (hq : IsRiemannianMetric n q)
    (f₁ f₂ : smoothScalarSubmodule n M) :
    Continuous (fun x : M =>
      cometric (q x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₁.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₂.1 x)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let e := chartAt (EuclideanHalfSpace n) x
  have he : e ∈ atlas (EuclideanHalfSpace n) M := chart_mem_atlas _ x
  let e' := e.extend (𝓡∂ n)
  let T : Set (Euc n) := e'.target
  have hT_nhds : ∀ y ∈ T, T ∈ 𝓝[Set.range (𝓡∂ n)] y := fun y hy =>
    mem_nhdsWithin.mpr ⟨(𝓡∂ n).symm ⁻¹' e.target,
      e.open_target.preimage (𝓡∂ n).continuous_symm, hy.2,
      fun w ⟨hw1, hw2⟩ => ⟨by rwa [halfSpace_range] at hw2, hw1⟩⟩
  have hd_cont : ∀ (f : smoothScalarSubmodule n M) (i : Fin n),
      ContinuousOn (fun y : Euc n =>
        fderivWithin ℝ (f.1 ∘ e'.symm) (Set.range (𝓡∂ n)) y (EuclideanSpace.single i 1)) T := by
    intro f i
    have hcd : ContDiffOn ℝ 1 (f.1 ∘ e'.symm) T :=
      (contDiffOn_comp_extend_symm he f).of_le (by simp)
    have hT_ud : UniqueDiffOn ℝ T := by
      have hTeq : T = Set.range (𝓡∂ n) ∩ (𝓡∂ n).symm ⁻¹' e.target := by
        ext y
        rw [show T = {w : Euc n | 0 ≤ w 0} ∩ (𝓡∂ n).symm ⁻¹' e.target from extend_target_eq e,
          halfSpace_range]
      rw [hTeq]
      exact halfSpace_uniqueDiffOn.inter (e.open_target.preimage (𝓡∂ n).continuous_symm)
    have hfc : ContinuousOn (fderivWithin ℝ (f.1 ∘ e'.symm) T) T :=
      hcd.continuousOn_fderivWithin hT_ud le_rfl
    have heq : ∀ y ∈ T, fderivWithin ℝ (f.1 ∘ e'.symm) (Set.range (𝓡∂ n)) y =
        fderivWithin ℝ (f.1 ∘ e'.symm) T y := fun y hy =>
      (hcd.differentiableOn (by simp) y hy).hasFDerivWithinAt.mono_of_mem_nhdsWithin (hT_nhds y hy)
        |>.fderivWithin (halfSpace_uniqueDiffOn y (by rw [halfSpace_range]; exact hy.1))
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp_continuousOn
      hfc).congr fun y hy => congr_arg (fun L => L (EuclideanSpace.single i 1)) (heq y hy)
  have hinv_cont : ContinuousOn
      (fun y : Euc n => (chartMetricMatrix n q e ((𝓡∂ n).symm y))⁻¹) T :=
    continuousOn_matrix_inv_real (continuousOn_chartMetricMatrix hq he) fun y hy =>
      (gram_det_pos_and_cometric (hq.1 _) _ (chartTangentVec_span he hy.2)).2.1.ne'
  let F : Euc n → ℝ := fun y =>
    ∑ i : Fin n, ∑ j : Fin n,
      (chartMetricMatrix n q e ((𝓡∂ n).symm y))⁻¹ i j *
        fderivWithin ℝ (f₁.1 ∘ e'.symm) (Set.range (𝓡∂ n)) y (EuclideanSpace.single i 1) *
        fderivWithin ℝ (f₂.1 ∘ e'.symm) (Set.range (𝓡∂ n)) y (EuclideanSpace.single j 1)
  have hF_cont : ContinuousOn F T :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (((continuous_apply_apply i j).comp_continuousOn hinv_cont).mul (hd_cont f₁ i)).mul
        (hd_cont f₂ j)
  have he'_cont : ContinuousOn e' e.source := (𝓡∂ n).continuous.comp_continuousOn e.continuousOn
  have hcomp : ContinuousOn (F ∘ e') e.source :=
    hF_cont.comp he'_cont fun u hu => ⟨(e u).2, by
      change (𝓡∂ n).symm ((𝓡∂ n) (e u)) ∈ e.target
      rw [(𝓡∂ n).left_inv (e u)]
      exact e.map_source hu⟩
  have hx : x ∈ e.source := mem_chart_source _ x
  refine (hcomp.continuousAt (e.open_source.mem_nhds hx)).congr ?_
  refine Filter.eventually_of_mem (e.open_source.mem_nhds hx) fun u hu => ?_
  have hu' : u ∈ e'.source := by simpa [e'] using hu
  have hform := chart_cometric_formula hq he f₁ f₂ (e'.map_source hu')
  have hl : e'.symm (e' u) = u := e'.left_inv hu'
  change cometric (q (e'.symm (e' u))) _ _ = F (e' u) at hform
  rw [hl] at hform
  exact hform.symm

omit [T2Space M] in
/-- Global comparability of Dirichlet energies for any two smooth Riemannian metrics `q₁, q₂` on
compact `M`, and chart-box control of `L²` and `H¹` norms. -/
lemma dirichletEnergy_comparable {q₁ q₂ : TangentBilin n M}
    (hq₁ : IsRiemannianMetric n q₁) (hq₂ : IsRiemannianMetric n q₂) :
    ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧
      ∀ f : smoothScalarSubmodule n M,
        α * dirichletEnergy n q₁ f.1 f.1 ≤ dirichletEnergy n q₂ f.1 f.1 ∧
          dirichletEnergy n q₂ f.1 f.1 ≤ β * dirichletEnergy n q₁ f.1 f.1 := by
  have : IsFiniteMeasure (riemannianVolume n q₁) := isFiniteMeasure_riemannianVolume hq₁
  have : IsFiniteMeasure (riemannianVolume n q₂) := isFiniteMeasure_riemannianVolume hq₂
  obtain ⟨N, ch, U, a, L, hch, hU, hunion, _, hUbox, hboxT⟩ :=
    exists_chart_box_cover (n := n) (M := M)
  obtain ⟨hvr_cont, hvr_pos, hvol_eq⟩ := riemannianVolume_withDensity_volRatio hq₁ hq₂
  have hbox_cmp : ∀ m : Fin N, ∃ a_m b_m : ℝ, 0 < a_m ∧ a_m ≤ b_m ∧
      ∀ x ∈ U m, ∀ f : smoothScalarSubmodule n M,
        a_m * cometric (q₁ x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) ≤
          volRatio (q₁ x) (q₂ x) *
            cometric (q₂ x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) ∧
        volRatio (q₁ x) (q₂ x) *
            cometric (q₂ x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) ≤
          b_m * cometric (q₁ x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) := by
    intro m
    let K := eucBox (a m) (L m)
    have hK : IsCompact K := isCompact_eucBox (a m) (L m)
    have hpos_mat : ∀ (q : TangentBilin n M), IsRiemannianMetric n q →
        ∀ y ∈ K, ∀ u : Fin n → ℝ, u ≠ 0 →
          0 < ∑ i, ∑ j, chartMetricMatrix n q (ch m) ((𝓡∂ n).symm y) i j * u i * u j := by
      intro q hq y hy u hu
      have hz : (𝓡∂ n).symm y ∈ (ch m).target := (hboxT m hy).2
      let v := ∑ i : Fin n, u i • chartTangentVec n (ch m) ((𝓡∂ n).symm y) i
      have hv_ne : v ≠ 0 := by
        intro h0
        obtain ⟨hdual, _⟩ := chartTangentVec_dual_and_span (hch m) hz
        refine hu (funext fun k => ?_)
        have := congr_arg (fun w => WithLp.ofLp (mfderiv (𝓡∂ n) (𝓡∂ n) (ch m) _ w) k) h0
        have hsum_k : WithLp.ofLp (∑ x : Fin n,
          u x • (EuclideanSpace.single x (1 : ℝ) : Euc n)) k = u k := by
          simp [EuclideanSpace.single, Pi.single_apply]
        let Le : TangentSpace (𝓡∂ n) ((ch m).symm ((𝓡∂ n).symm y)) →L[ℝ] Euc n :=
          mfderiv (𝓡∂ n) (𝓡∂ n) (ch m) _
        have hv_eq : Le v = ∑ x : Fin n, u x • EuclideanSpace.single x 1 := by
          dsimp only [v]
          rw [map_sum Le]
          exact Finset.sum_congr rfl fun x _ =>
            (map_smul Le _ _).trans (congr_arg (u x • ·) (hdual x))
        have h0' : WithLp.ofLp (Le v) k = 0 := by rw [h0, map_zero]; rfl
        rwa [hv_eq, hsum_k] at h0'
      have heq : q _ v v =
          ∑ i, ∑ j, chartMetricMatrix n q (ch m) ((𝓡∂ n).symm y) i j * u i * u j := by
        simp only [v, map_sum, map_smul, sum_apply,
          smul_apply, smul_eq_mul, chartMetricMatrix]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      exact heq ▸ (hq.1 _).2 v hv_ne
    obtain ⟨c₁, d₁, hc₁, hcd₁, hd₁_det, hq₁_bd⟩ := compact_cometric_bounds hK
      ((continuousOn_chartMetricMatrix hq₁ (hch m)).mono (hboxT m))
      (fun y _ => Matrix.ext fun i j => (hq₁.1 _).1 _ _) (hpos_mat q₁ hq₁)
    obtain ⟨c₂, d₂, hc₂, hcd₂, hd₂_det, hq₂_bd⟩ := compact_cometric_bounds hK
      ((continuousOn_chartMetricMatrix hq₂ (hch m)).mono (hboxT m))
      (fun y _ => Matrix.ext fun i j => (hq₂.1 _).1 _ _) (hpos_mat q₂ hq₂)
    have hd₁ : 0 < d₁ := lt_of_lt_of_le hc₁ hcd₁
    have hd₂ : 0 < d₂ := lt_of_lt_of_le hc₂ hcd₂
    refine ⟨(c₂ / d₁) * (c₂ / d₁), (d₂ / c₁) * (d₂ / c₁), by positivity, ?_, fun x hx f => ?_⟩
    · have h1 : c₂ / d₁ ≤ d₂ / c₁ := div_le_div₀ hd₂.le hcd₂ hc₁ hcd₁
      exact mul_le_mul h1 h1 (by positivity) (by positivity)
    · let e' := (ch m).extend (𝓡∂ n)
      have hxe : x ∈ (ch m).source := (hU m).2 hx
      have hx' : x ∈ e'.source := by simpa [e'] using hxe
      have hyK : e' x ∈ K := hUbox m ⟨x, hx, rfl⟩
      have hyT : e' x ∈ e'.target := hboxT m hyK
      have hf1 := chart_cometric_formula hq₁ (hch m) f f hyT
      have hf2 := chart_cometric_formula hq₂ (hch m) f f hyT
      set df : Fin n → ℝ := fun i =>
        fderivWithin ℝ (f.1 ∘ e'.symm) (Set.range (𝓡∂ n)) (e' x) (EuclideanSpace.single i 1)
      have hl : e'.symm (e' x) = x := e'.left_inv hx'
      have hf1' : cometric (q₁ x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) =
          ∑ i, ∑ j, (chartMetricMatrix n q₁ (ch m) ((𝓡∂ n).symm (e' x)))⁻¹ i j * df i * df j := by
        have h := hf1; change cometric (q₁ (e'.symm (e' x))) _ _ = _ at h; rwa [hl] at h
      have hf2' : cometric (q₂ x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) =
          ∑ i, ∑ j, (chartMetricMatrix n q₂ (ch m) ((𝓡∂ n).symm (e' x)))⁻¹ i j * df i * df j := by
        have h := hf2; change cometric (q₂ (e'.symm (e' x))) _ _ = _ at h; rwa [hl] at h
      set S : ℝ := ∑ i : Fin n, (df i) ^ 2
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hb1 := hq₁_bd (e' x) hyK df
      have hb2 := hq₂_bd (e' x) hyK df
      have hdet1 := hd₁_det (e' x) hyK
      have hdet2 := hd₂_det (e' x) hyK
      have hz : (𝓡∂ n).symm (e' x) ∈ (ch m).target := hyT.2
      have hrel := (volRatio_eq_chart (hq₁.1 ((ch m).symm ((𝓡∂ n).symm (e' x))))
        (hq₂.1 ((ch m).symm ((𝓡∂ n).symm (e' x))))
        (chartTangentVec n (ch m) ((𝓡∂ n).symm (e' x))) (chartTangentVec_span (hch m) hz)).2
      have hsym : (ch m).symm ((𝓡∂ n).symm (e' x)) = x := e'.left_inv hx'
      have hvr_lb : c₂ / d₁ ≤ volRatio (q₁ x) (q₂ x) := by
        rw [div_le_iff₀ (by linarith)]
        have : c₂ ≤ volRatio (q₁ x) (q₂ x) * Real.sqrt (chartMetricMatrix n q₁ (ch m)
            ((𝓡∂ n).symm (e' x))).det := by
          have hvr : volRatio (q₁ ((ch m).symm ((𝓡∂ n).symm (e' x)))) (q₂ ((ch m).symm ((𝓡∂ n).symm
            (e' x)))) = volRatio (q₁ x) (q₂ x) := by rw [hsym]
          exact hvr ▸ hdet2.1.trans hrel.le
        exact this.trans (mul_le_mul_of_nonneg_left hdet1.2 (hvr_pos x).le)
      have hvr_ub : volRatio (q₁ x) (q₂ x) ≤ d₂ / c₁ := by
        rw [le_div_iff₀ hc₁]
        have : volRatio (q₁ x) (q₂ x) * Real.sqrt (chartMetricMatrix n q₁ (ch m)
            ((𝓡∂ n).symm (e' x))).det ≤ d₂ := by
          have hvr : volRatio (q₁ ((ch m).symm ((𝓡∂ n).symm (e' x))))
              (q₂ ((ch m).symm ((𝓡∂ n).symm (e' x)))) = volRatio (q₁ x) (q₂ x) := by rw [hsym]
          exact hvr ▸ (hrel.symm.le.trans hdet2.2)
        exact (mul_le_mul_of_nonneg_left hdet1.1 (hvr_pos x).le).trans this
      rw [hf1', hf2']
      have hE1_pos : 0 ≤ ∑ i, ∑ j,
          (chartMetricMatrix n q₁ (ch m) ((𝓡∂ n).symm (e' x)))⁻¹ i j * df i * df j :=
        (mul_nonneg hc₁.le hS0).trans hb1.1
      have hE2_pos : 0 ≤ ∑ i, ∑ j,
          (chartMetricMatrix n q₂ (ch m) ((𝓡∂ n).symm (e' x)))⁻¹ i j * df i * df j :=
        (mul_nonneg hc₂.le hS0).trans hb2.1
      have hcmp_l : (c₂ / d₁) * (∑ i, ∑ j,
            (chartMetricMatrix n q₁ (ch m) ((𝓡∂ n).symm (e' x)))⁻¹ i j * df i * df j) ≤
          ∑ i, ∑ j, (chartMetricMatrix n q₂ (ch m) ((𝓡∂ n).symm (e' x)))⁻¹ i j * df i * df j := by
        calc
          (c₂ / d₁) * _ ≤ (c₂ / d₁) * (d₁ * S) :=
            mul_le_mul_of_nonneg_left hb1.2 (by positivity)
          _ = c₂ * S := by field_simp [show d₁ ≠ 0 by linarith]
          _ ≤ _ := hb2.1
      have hcmp_u : ∑ i, ∑ j,
            (chartMetricMatrix n q₂ (ch m) ((𝓡∂ n).symm (e' x)))⁻¹ i j * df i * df j ≤
          (d₂ / c₁) * (∑ i, ∑ j,
            (chartMetricMatrix n q₁ (ch m) ((𝓡∂ n).symm (e' x)))⁻¹ i j * df i * df j) := by
        calc
          _ ≤ d₂ * S := hb2.2
          _ = (d₂ / c₁) * (c₁ * S) := by field_simp [hc₁.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hb1.1 (by positivity)
      refine ⟨?_, ?_⟩
      · rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hcmp_l (by positivity)).trans
          (mul_le_mul_of_nonneg_right hvr_lb hE2_pos)
      · rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_right hvr_ub hE2_pos).trans
          (mul_le_mul_of_nonneg_left hcmp_u (by positivity))
  choose a_m b_m ha_pos hab hcmp using hbox_cmp
  by_cases hN : Nonempty (Fin N)
  · have := hN
    let α : ℝ := Finset.univ.inf' Finset.univ_nonempty a_m
    let β : ℝ := Finset.univ.sup' Finset.univ_nonempty b_m
    have hα_pos : 0 < α := (Finset.lt_inf'_iff _).mpr fun m _ => ha_pos m
    have hαβ : α ≤ β := by
      obtain ⟨m₀⟩ := hN
      exact (Finset.inf'_le _ (Finset.mem_univ m₀)).trans
        ((hab m₀).trans (Finset.le_sup' b_m (Finset.mem_univ m₀)))
    refine ⟨α, β, hα_pos, hαβ, fun f => ?_⟩
    have hc1 := continuous_cometric_smooth hq₁ f f
    have hc2 := continuous_cometric_smooth hq₂ f f
    have hint1 : Integrable (fun x : M =>
        cometric (q₁ x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x))
        (riemannianVolume n q₁) :=
          hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun x : M =>
        volRatio (q₁ x) (q₂ x) *
          cometric (q₂ x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x))
        (riemannianVolume n q₁) :=
      (hvr_cont.mul hc2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hE2_eq : dirichletEnergy n q₂ f.1 f.1 =
        ∫ x : M, volRatio (q₁ x) (q₂ x) *
          cometric (q₂ x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x)
          ∂(riemannianVolume n q₁) := by
      unfold dirichletEnergy
      rw [hvol_eq, integral_withDensity_eq_integral_toReal_smul hvr_cont.measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hvr_pos x).le, smul_eq_mul]
    have hpt : ∀ x : M,
        α * cometric (q₁ x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) ≤
          volRatio (q₁ x) (q₂ x) *
            cometric (q₂ x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) ∧
        volRatio (q₁ x) (q₂ x) *
            cometric (q₂ x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) ≤
          β * cometric (q₁ x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) := by
      intro x
      obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp (hunion ▸ Set.mem_univ x)
      have hnn : 0 ≤ cometric (q₁ x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x)
          (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x) := cometric_nonneg_of_euc (hq₁.1 x) _
      refine ⟨(mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ m)) hnn).trans
          (hcmp m x hxm f).1,
        (hcmp m x hxm f).2.trans
          (mul_le_mul_of_nonneg_right (Finset.le_sup' b_m (Finset.mem_univ m)) hnn)⟩
    rw [hE2_eq]
    unfold dirichletEnergy
    exact ⟨by
      rw [← integral_const_mul]
      exact integral_mono (hint1.const_mul α) hint2 fun x => (hpt x).1,
      by rw [← integral_const_mul]; exact integral_mono hint2 (hint1.const_mul β) fun x =>
        (hpt x).2⟩
  · have hemp : IsEmpty M := ⟨fun x => by
      obtain ⟨m, _⟩ := Set.mem_iUnion.mp (hunion ▸ Set.mem_univ x)
      exact hN ⟨m⟩⟩
    have : IsEmpty M := ⟨fun x => by
      obtain ⟨m, _⟩ := Set.mem_iUnion.mp (hunion ▸ Set.mem_univ x)
      exact hN ⟨m⟩⟩
    exact ⟨1, 1, zero_lt_one, le_rfl, fun f => by
      have hz : ∀ q, dirichletEnergy n q f.1 f.1 = 0 := fun q => by
        unfold dirichletEnergy
        rw [Measure.eq_zero_of_isEmpty (riemannianVolume n q), integral_zero_measure]
      simp [hz]⟩

end ManifoldVolume

/-! ## Section 3: Sharp subcube Rellich compactness and Poincaré coercivity on `W = Zᗮ` -/

/-- Closed cube `∏_i [a_i, a_i + δ]` in `Fin m → ℝ`. -/
def piCube {m : ℕ} (a : Fin m → ℝ) (δ : ℝ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun i : Fin m => Icc (a i) (a i + δ)

lemma isCompact_piCube {m : ℕ} (a : Fin m → ℝ) (δ : ℝ) : IsCompact (piCube a δ) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma measurableSet_piCube {m : ℕ} (a : Fin m → ℝ) (δ : ℝ) : MeasurableSet (piCube a δ) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma volume_real_piCube {m : ℕ} (a : Fin m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume.real (piCube a δ) = δ ^ m := by
  rw [measureReal_def, piCube, volume_pi_pi]
  simp_rw [Real.volume_Icc]
  have hprod : ∏ i : Fin m, ENNReal.ofReal (a i + δ - a i) = ENNReal.ofReal (δ ^ m) := by
    simp [add_sub_cancel_left, ENNReal.ofReal_pow hδ]
  rw [hprod, ENNReal.toReal_ofReal (pow_nonneg hδ m)]

/-- One-dimensional double-integral Poincaré inequality on `[a, a + δ]`. -/
lemma poincare_double_1d (a δ : ℝ) (hδ : 0 < δ) {g g' : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a (a + δ))) (hg' : ContinuousOn g' (Icc a (a + δ)))
    (hderiv : ∀ t ∈ Icc a (a + δ), HasDerivWithinAt g (g' t) (Icc a (a + δ)) t) :
    ∫ x in Icc a (a + δ), ∫ z in Icc a (a + δ), (g x - g z) ^ 2 ≤
      δ ^ 3 * ∫ s in Icc a (a + δ), (g' s) ^ 2 := by
  have hint_sq : IntegrableOn (fun s => (g' s) ^ 2) (Icc a (a + δ)) :=
    (hg'.pow 2).integrableOn_compact isCompact_Icc
  have hint_abs : IntegrableOn (fun s => |g' s|) (Icc a (a + δ)) :=
    hg'.abs.integrableOn_compact isCompact_Icc
  set J : ℝ := ∫ s in Icc a (a + δ), (g' s) ^ 2
  have hJ_nn : 0 ≤ J := setIntegral_nonneg measurableSet_Icc fun s _ => sq_nonneg _
  have hpt : ∀ x ∈ Icc a (a + δ), ∀ z ∈ Icc a (a + δ), (g x - g z) ^ 2 ≤ δ * J := by
    intro x hx z hz
    have hftc : ∀ u ∈ Icc a (a + δ), ∀ v ∈ Icc a (a + δ), u ≤ v →
        |g v - g u| ≤ ∫ s in Icc a (a + δ), |g' s| := by
      intro u hu v hv huv
      have hsub : uIcc u v ⊆ Icc a (a + δ) := by
        rw [uIcc_of_le huv]
        exact fun s hs => ⟨hu.1.trans hs.1, hs.2.trans hv.2⟩
      have hd : ∀ s ∈ uIcc u v, HasDerivWithinAt g (g' s) (uIcc u v) s := fun s hs =>
        (hderiv s (hsub hs)).mono hsub
      have hi : IntervalIntegrable g' volume u v :=
        (hg'.mono hsub).intervalIntegrable
      have hsub' : Icc u v ⊆ Icc a (a + δ) := fun s hs => ⟨hu.1.trans hs.1, hs.2.trans hv.2⟩
      rw [← intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le huv (hg.mono hsub')
        (fun s hs => ((hderiv s (hsub' ⟨hs.1.le, hs.2.le⟩)).mono
          (fun w (hw : w ∈ Icc s v) => hsub' ⟨hs.1.le.trans hw.1, hw.2⟩)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGT hs.2)) hi,
        intervalIntegral.integral_of_le huv]
      calc
        |∫ s in Ioc u v, g' s| ≤ ∫ s in Ioc u v, |g' s| := abs_integral_le_integral_abs
        _ ≤ ∫ s in Icc a (a + δ), |g' s| :=
          setIntegral_mono_set hint_abs (ae_of_all _ fun s => abs_nonneg _)
            (Ioc_subset_Icc_self.trans (by rwa [← uIcc_of_le huv])).eventuallyLE
    have habs : |g x - g z| ≤ ∫ s in Icc a (a + δ), |g' s| := by
      rcases le_total z x with hzx | hxz
      · exact hftc z hz x hx hzx
      · rw [abs_sub_comm]
        exact hftc x hx z hz hxz
    have hcs : (∫ s in Icc a (a + δ), |g' s|) ^ 2 ≤ δ * J := by
      by_cases hJ0 : J = 0
      · have hae0 : ∀ᵐ s ∂(volume.restrict (Icc a (a + δ))), (g' s) ^ 2 = 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun s => sq_nonneg _) hint_sq).mp hJ0
        have hae_abs : ∀ᵐ s ∂(volume.restrict (Icc a (a + δ))), |g' s| = 0 := by
          filter_upwards [hae0] with s hs
          exact abs_eq_zero.mpr (sq_eq_zero_iff.mp hs)
        rw [integral_congr_ae hae_abs, integral_zero, hJ0]
        norm_num
      · set A : ℝ := ∫ s in Icc a (a + δ), |g' s|
        have hvol : volume.real (Icc a (a + δ)) = δ := by
          rw [Real.volume_real_Icc_of_le (by linarith)]
          ring
        let lam : ℝ := A / δ
        have hnn : 0 ≤ ∫ s in Icc a (a + δ), (|g' s| - lam) ^ 2 :=
          setIntegral_nonneg measurableSet_Icc fun s _ => sq_nonneg _
        have hexp : ∫ s in Icc a (a + δ), (|g' s| - lam) ^ 2 = J - 2 * lam * A + lam ^ 2 * δ := by
          have heq : (fun s => (|g' s| - lam) ^ 2) =
              fun s => (g' s) ^ 2 + ((-2 * lam) * |g' s| + lam ^ 2) := by
            ext s
            rw [sub_sq, sq_abs]
            ring
          have hfin : volume (Icc a (a + δ)) ≠ ⊤ := by
            rw [Real.volume_Icc]
            exact ENNReal.ofReal_ne_top
          have h1 := integral_add hint_sq ((hint_abs.const_mul (-2 *
            lam)).add (integrableOn_const (hs := hfin) (C := lam ^ 2)))
          have h2 := integral_add (hint_abs.const_mul (-2 * lam)) (integrableOn_const (hs :=
            hfin) (C := lam ^ 2))
          dsimp only [Pi.add_apply] at h1 h2
          rw [heq, h1, h2,
            integral_const_mul, setIntegral_const, hvol]
          dsimp only [J, A, smul_eq_mul]
          ring
        rw [hexp] at hnn
        have hmul : 0 ≤ (J - 2 * lam * A + lam ^ 2 * δ) * δ := mul_nonneg hnn hδ.le
        have hsimp : (J - 2 * lam * A + lam ^ 2 * δ) * δ = δ * J - A ^ 2 := by
          dsimp [lam]
          field_simp [hδ.ne']
          ring
        linarith
    have h1 : (g x - g z) ^ 2 ≤ (∫ s in Icc a (a + δ), |g' s|) ^ 2 := by
      rw [← sq_abs (g x - g z)]
      nlinarith [abs_nonneg (g x - g z)]
    exact h1.trans hcs
  have hfin : volume (Icc a (a + δ)) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hvol : volume.real (Icc a (a + δ)) = δ := by
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hinner : ∀ x ∈ Icc a (a + δ), ∫ z in Icc a (a + δ), (g x - g z) ^ 2 ≤ δ ^ 2 * J := by
    intro x hx
    have hint_z : IntegrableOn (fun z => (g x - g z) ^ 2) (Icc a (a + δ)) :=
      ((continuousOn_const.sub hg).pow 2).integrableOn_compact isCompact_Icc
    calc
      ∫ z in Icc a (a + δ), (g x - g z) ^ 2 ≤ ∫ _z in Icc a (a + δ), δ * J :=
        setIntegral_mono_on hint_z (integrableOn_const (hs := hfin)) measurableSet_Icc (hpt x hx)
      _ = δ ^ 2 * J := by rw [setIntegral_const, hvol, smul_eq_mul]; ring
  have hint_x : IntegrableOn (fun x => ∫ z in Icc a (a + δ), (g x - g z) ^ 2) (Icc a (a + δ)) := by
    have hprod_c : ContinuousOn (fun p : ℝ × ℝ => (g p.1 - g p.2) ^ 2)
        (Icc a (a + δ) ×ˢ Icc a (a + δ)) :=
      ((hg.comp continuous_fst.continuousOn fun p hp => hp.1).sub
        (hg.comp continuous_snd.continuousOn fun p hp => hp.2)).pow 2
    have hpi : Integrable (fun p : ℝ × ℝ => (g p.1 - g p.2) ^ 2)
        ((volume.restrict (Icc a (a + δ))).prod (volume.restrict (Icc a (a + δ)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hprod_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact hpi.integral_prod_left
  calc
    ∫ x in Icc a (a + δ), ∫ z in Icc a (a + δ), (g x - g z) ^ 2
        ≤ ∫ _x in Icc a (a + δ), δ ^ 2 * J :=
      setIntegral_mono_on hint_x (integrableOn_const (hs := hfin)) measurableSet_Icc hinner
    _ = δ ^ 3 * J := by rw [setIntegral_const, hvol, smul_eq_mul]; ring

/-- Sharp `m`-dimensional double-integral Poincaré inequality on `∏_i [a_i, a_i + δ]`. -/
lemma poincare_double_piCube :
    ∀ (m : ℕ) (a : Fin m → ℝ) (δ : ℝ), 0 < δ →
      ∀ (h : (Fin m → ℝ) → ℝ) (dh : Fin m → (Fin m → ℝ) → ℝ),
        ContinuousOn h (piCube a δ) →
        (∀ i : Fin m, ContinuousOn (dh i) (piCube a δ)) →
        (∀ i : Fin m, ∀ w ∈ piCube a δ,
          HasDerivWithinAt (fun s : ℝ => h (Function.update w i s))
            (dh i w) (Icc (a i) (a i + δ)) (w i)) →
        ∫ x in piCube a δ, ∫ z in piCube a δ, (h x - h z) ^ 2 ≤
          (m : ℝ) * δ ^ (m + 2) *
            ∫ w in piCube a δ, ∑ i : Fin m, (dh i w) ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro a δ _ h _ _ _ _
    have hsub : ∀ x z : Fin 0 → ℝ, x = z := fun x z => Subsingleton.elim x z
    have hz : ∀ x z : Fin 0 → ℝ, (h x - h z) ^ 2 = 0 := fun x z => by rw [hsub x z]; ring
    simp [hz]
  | succ m ih =>
    intro a δ hδ h dh hh hdh hderiv
    let I₀ : Set ℝ := Icc (a 0) (a 0 + δ)
    let a' : Fin m → ℝ := Fin.tail a
    let Q' : Set (Fin m → ℝ) := piCube a' δ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmp_s : MeasurePreserving e.symm volume volume := hmp.symm e
    have he_cube : e.symm ⁻¹' piCube a δ = I₀ ×ˢ Q' := by
      ext p
      simp only [Set.mem_preimage, Set.mem_prod, piCube, Set.mem_pi, Set.mem_univ, forall_true_left,
        Fin.forall_fin_succ, e, MeasurableEquiv.piFinSuccAbove_symm_apply, I₀, Q', a']
      change ((@Fin.insertNth m (fun _ => ℝ) 0 p.1 p.2) 0 ∈ Icc (a 0) (a 0 + δ) ∧
        ∀ i : Fin m, (@Fin.insertNth m (fun _ => ℝ) 0 p.1 p.2) i.succ ∈
          Icc (a i.succ) (a i.succ + δ)) ↔ _
      have h0 : (@Fin.insertNth m (fun _ => ℝ) 0 p.1 p.2) 0 = p.1 :=
        @Fin.insertNth_apply_same m (fun _ => ℝ) 0 p.1 p.2
      have hs : ∀ i : Fin m, (@Fin.insertNth m (fun _ => ℝ) 0 p.1 p.2) i.succ = p.2 i := fun i => by
        rw [← Fin.succAbove_zero]
        exact @Fin.insertNth_apply_succAbove m (fun _ => ℝ) 0 p.1 p.2 i
      rw [h0]; simp only [hs]; rfl
    have hint_fub : ∀ F : (Fin (m + 1) → ℝ) → ℝ,
        ContinuousOn F (piCube a δ) →
        ∫ w in piCube a δ, F w = ∫ t in I₀, ∫ u in Q', F (Fin.cons t u) := by
      intro F hFc
      have h1 := (hmp_s.setIntegral_preimage_emb e.symm.measurableEmbedding F (piCube a δ)).symm
      rw [he_cube] at h1
      have hFc' : ContinuousOn (fun p : ℝ × (Fin m → ℝ) => F (e.symm p)) (I₀ ×ˢ Q') :=
        hFc.comp (continuous_pi fun i => Fin.cases continuous_fst (fun j =>
          (continuous_apply j).comp continuous_snd) i).continuousOn (by
          rw [← he_cube]
          exact Set.mapsTo_preimage _ _)
      have hpi : Integrable (fun p : ℝ × (Fin m → ℝ) => F (e.symm p))
          ((volume.restrict I₀).prod (volume.restrict Q')) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hFc'.integrableOn_compact ((isCompact_Icc : IsCompact I₀).prod
          (isCompact_piCube a' δ))
      rw [h1, show volume.restrict (I₀ ×ˢ Q') = (volume.restrict I₀).prod (volume.restrict Q') by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod], integral_prod _ hpi]
      have he_eq : ∀ (x : ℝ) (y : Fin m → ℝ), e.symm (x, y) = Fin.cons x y := fun x y => by
        ext i
        refine Fin.cases (@Fin.insertNth_apply_same m (fun _ => ℝ) 0 x y) (fun j => ?_) i
        change (@Fin.insertNth m (fun _ => ℝ) 0 x y) j.succ = y j
        rw [← Fin.succAbove_zero]
        exact @Fin.insertNth_apply_succAbove m (fun _ => ℝ) 0 x y j
      simp_rw [he_eq]
    have hvol_I₀ : volume.real I₀ = δ := by
      dsimp [I₀]
      rw [Real.volume_real_Icc_of_le (by linarith)]
      ring
    have hvol_Q' : volume.real Q' = δ ^ m := volume_real_piCube a' hδ.le
    have hmem_cons : ∀ {t : ℝ} {u : Fin m → ℝ}, t ∈ I₀ → u ∈ Q' → Fin.cons t u ∈ piCube a δ := by
      intro t u ht hu i _
      refine Fin.cases (by exact ht) (fun j => by exact hu j trivial) i
    have hslice_c : ContinuousOn (fun x => ∫ z in piCube a δ, (h x - h z) ^ 2) (piCube a δ) := by
      have hprod_c : ContinuousOn (fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
          (h p.1 - h p.2) ^ 2) (piCube a δ ×ˢ piCube a δ) :=
        ((hh.comp continuous_fst.continuousOn fun p hp => hp.1).sub
          (hh.comp continuous_snd.continuousOn fun p hp => hp.2)).pow 2
      intro x hx
      refine continuousWithinAt_iff.mpr fun ε hε => ?_
      have huc := ((isCompact_piCube a δ).prod
        (isCompact_piCube a δ)).uniformContinuousOn_of_continuous hprod_c
      rw [Metric.uniformContinuousOn_iff] at huc
      let η : ℝ := ε / (δ ^ (m + 1) + 1)
      obtain ⟨r, hr, hdist⟩ := huc η (by positivity)
      refine ⟨r, hr, fun x' hx' hxx' => ?_⟩
      rw [Real.dist_eq]
      have hi1 : IntegrableOn (fun z => (h x' - h z) ^ 2) (piCube a δ) :=
        ((continuousOn_const.sub hh).pow 2).integrableOn_compact (isCompact_piCube a δ)
      have hi2 : IntegrableOn (fun z => (h x - h z) ^ 2) (piCube a δ) :=
        ((continuousOn_const.sub hh).pow 2).integrableOn_compact (isCompact_piCube a δ)
      rw [← integral_sub hi1 hi2]
      have hfin : volume (piCube a δ) ≠ ⊤ := (isCompact_piCube a δ).measure_lt_top.ne
      calc
        |∫ z in piCube a δ, ((h x' - h z) ^ 2 - (h x - h z) ^ 2)|
            ≤ ∫ z in piCube a δ, |(h x' - h z) ^ 2 - (h x - h z) ^ 2| :=
          abs_integral_le_integral_abs
        _ ≤ ∫ _z in piCube a δ, η :=
          setIntegral_mono_on ((hi1.sub hi2).norm.congr (ae_of_all _ fun z =>
            Real.norm_eq_abs _)) (integrableOn_const (hs := hfin) (C :=
            η)) (measurableSet_piCube _ _)
            fun z hz => (hdist (x', z) ⟨hx', hz⟩ (x, z) ⟨hx,
              hz⟩ (by simpa [Prod.dist_eq] using hxx')).le
        _ = δ ^ (m + 1) * η := by
          rw [setIntegral_const, volume_real_piCube a hδ.le, smul_eq_mul]
        _ < ε := by
          dsimp [η]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [pow_pos hδ (m + 1)]
    by_cases hm0 : m = 0
    · subst hm0
      have hu_eq : ∀ u v : Fin 0 → ℝ, u = v := fun u v => Subsingleton.elim u v
      have hQ'1 : volume.real Q' = 1 := by simpa using hvol_Q'
      let g : ℝ → ℝ := fun t => h (Fin.cons t Fin.elim0)
      let g' : ℝ → ℝ := fun t => dh 0 (Fin.cons t Fin.elim0)
      have hcons_c : Continuous (fun t : ℝ => (Fin.cons t Fin.elim0 : Fin 1 → ℝ)) :=
        continuous_pi fun i => Fin.cases continuous_id (fun j => j.elim0) i
      have hg_c : ContinuousOn g I₀ := hh.comp hcons_c.continuousOn fun t ht =>
        hmem_cons ht (by simp [Q', piCube])
      have hg'_c : ContinuousOn g' I₀ := (hdh 0).comp hcons_c.continuousOn fun t ht =>
        hmem_cons ht (by simp [Q', piCube])
      have hgd : ∀ t ∈ I₀, HasDerivWithinAt g (g' t) I₀ t := by
        intro t ht
        have hd := hderiv 0 (Fin.cons t Fin.elim0) (hmem_cons ht (by simp [Q', piCube]))
        have hupd : (fun s : ℝ => h (Function.update (Fin.cons t Fin.elim0) 0 s)) = g := by
          ext s
          congr 1
          ext i
          refine Fin.cases (by simp) (fun j => j.elim0) i
        simpa [hupd] using hd
      have h1d := poincare_double_1d (a 0) δ hδ hg_c hg'_c hgd
      have hlhs : ∫ x in piCube a δ, ∫ z in piCube a δ, (h x - h z) ^ 2 =
          ∫ t in I₀, ∫ s in I₀, (g t - g s) ^ 2 := by
        rw [hint_fub _ hslice_c]
        refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        have h1 : ∀ u : Fin 0 → ℝ, ∫ z in piCube a δ, (h (Fin.cons t u) - h z) ^ 2 =
            ∫ s in I₀, (g t - g s) ^ 2 := by
          intro u
          rw [hint_fub (fun z => (h (Fin.cons t u) - h z) ^ 2) ((continuousOn_const.sub hh).pow 2)]
          rw [hu_eq u Fin.elim0]
          refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
          have : (fun v : Fin 0 → ℝ => (h (Fin.cons t Fin.elim0) - h (Fin.cons s v)) ^ 2) =
              fun _ => (g t - g s) ^ 2 := by ext v; rw [hu_eq v Fin.elim0]
          rw [this, setIntegral_const, hQ'1, one_smul]
        simp_rw [h1, setIntegral_const, hQ'1, one_smul]
      have hrhs : ∫ w in piCube a δ, ∑ i : Fin 1, (dh i w) ^ 2 = ∫ s in I₀, (g' s) ^ 2 := by
        rw [hint_fub (fun w => ∑ i : Fin 1, (dh i w) ^ 2) (continuousOn_finsetSum _ fun i _ =>
          (hdh i).pow 2)]
        refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
        have : (fun u : Fin 0 → ℝ => ∑ i : Fin 1, (dh i (Fin.cons s u)) ^ 2) =
            fun _ => (g' s) ^ 2 := by
          ext u
          rw [hu_eq u Fin.elim0, Fin.sum_univ_one]
        rw [this, setIntegral_const, hQ'1, one_smul]
      rw [hlhs, hrhs]
      simpa using h1d
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hq_ineq : ∀ A B : ℝ,
          (A + B) ^ 2 ≤ ((m : ℝ) + 1) * A ^ 2 + (((m : ℝ) + 1) / (m : ℝ)) * B ^ 2 := by
        intro A B
        have hmul : 0 ≤ (m : ℝ) * (((m : ℝ) + 1) * A ^ 2 +
            (((m : ℝ) + 1) / (m : ℝ)) * B ^ 2 - (A + B) ^ 2) := by
          have heq : (m : ℝ) * (((m : ℝ) + 1) * A ^ 2 +
              (((m : ℝ) + 1) / (m : ℝ)) * B ^ 2 - (A + B) ^ 2) = ((m : ℝ) * A - B) ^ 2 := by
            field_simp [hm_pos.ne']
            ring
          rw [heq]
          exact sq_nonneg _
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul hm_pos)
      let cA : ℝ := (m : ℝ) + 1
      let cB : ℝ := ((m : ℝ) + 1) / (m : ℝ)
      let μ₀ := volume.restrict I₀
      let μ' := volume.restrict Q'
      have : IsFiniteMeasure μ₀ := ⟨by
        rw [Measure.restrict_apply_univ, Real.volume_Icc]
        exact ENNReal.ofReal_lt_top⟩
      have : IsFiniteMeasure μ' := ⟨by
        rw [Measure.restrict_apply_univ]
        exact (isCompact_piCube a' δ).measure_lt_top⟩
      have hcons_cont : Continuous (fun p : ℝ × (Fin m → ℝ) => (Fin.cons p.1 p.2 : Fin (m + 1) →
        ℝ)) :=
        continuous_pi fun i => Fin.cases continuous_fst
          (fun j => (continuous_apply j).comp continuous_snd) i
      have hterm1 :
          ∫ p : ℝ × (Fin m → ℝ), (∫ q : ℝ × (Fin m → ℝ),
              (h (Fin.cons p.1 p.2) - h (Fin.cons q.1 p.2)) ^ 2 ∂(μ₀.prod μ')) ∂(μ₀.prod μ') ≤
            δ ^ (m + 3) * ∫ w in piCube a δ, (dh 0 w) ^ 2 := by
        have hF3_c : ContinuousOn (fun r : (Fin m → ℝ) × (ℝ × ℝ) =>
            (h (Fin.cons r.2.1 r.1) - h (Fin.cons r.2.2 r.1)) ^ 2) (Q' ×ˢ (I₀ ×ˢ I₀)) :=
          ((hh.comp (hcons_cont.comp
            (continuous_fst.comp continuous_snd |>.prodMk continuous_fst)).continuousOn
              fun r hr => hmem_cons hr.2.1 hr.1).sub
            (hh.comp (hcons_cont.comp
              (continuous_snd.comp continuous_snd |>.prodMk continuous_fst)).continuousOn
              fun r hr => hmem_cons hr.2.2 hr.1)).pow 2
        have hF3_int : Integrable (fun r : (Fin m → ℝ) × (ℝ × ℝ) =>
            (h (Fin.cons r.2.1 r.1) - h (Fin.cons r.2.2 r.1)) ^ 2) (μ'.prod (μ₀.prod μ₀)) := by
          rw [show μ₀.prod μ₀ = volume.restrict (I₀ ×ˢ I₀) by
              dsimp only [μ₀]; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]]
          dsimp only [μ']; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact hF3_c.integrableOn_compact ((isCompact_piCube a' δ).prod
            ((isCompact_Icc : IsCompact I₀).prod (isCompact_Icc : IsCompact I₀)))
        have hF2_int : Integrable (fun p : ℝ × (Fin m → ℝ) =>
            ∫ s : ℝ, (h (Fin.cons p.1 p.2) - h (Fin.cons s p.2)) ^ 2 ∂μ₀) (μ₀.prod μ') := by
          have h3i : Integrable (fun r : (ℝ × (Fin m → ℝ)) × ℝ =>
              (h (Fin.cons r.1.1 r.1.2) - h (Fin.cons r.2 r.1.2)) ^ 2) ((μ₀.prod μ').prod μ₀) := by
            have hm3 : (μ₀.prod μ').prod μ₀ = volume.restrict ((I₀ ×ˢ Q') ×ˢ I₀) := by
              have hm2 : μ₀.prod μ' = volume.restrict (I₀ ×ˢ Q') := by
                dsimp only [μ₀, μ']; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
              rw [hm2]; dsimp only [μ₀]; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
            rw [hm3]
            refine ContinuousOn.integrableOn_compact (((isCompact_Icc : IsCompact I₀).prod
              (isCompact_piCube a' δ)).prod (isCompact_Icc : IsCompact I₀)) ?_
            exact ((hh.comp (hcons_cont.comp continuous_fst).continuousOn
                fun r hr => hmem_cons hr.1.1 hr.1.2).sub
              (hh.comp (hcons_cont.comp (continuous_snd.prodMk
                (continuous_snd.comp continuous_fst))).continuousOn
                fun r hr => hmem_cons hr.2 hr.1.2)).pow 2
          exact h3i.integral_prod_left
        have hinner_q : ∀ p : ℝ × (Fin m → ℝ), p ∈ I₀ ×ˢ Q' →
            ∫ q : ℝ × (Fin m → ℝ), (h (Fin.cons p.1 p.2) - h (Fin.cons q.1 p.2)) ^ 2 ∂(μ₀.prod μ') =
              δ ^ m * ∫ s : ℝ, (h (Fin.cons p.1 p.2) - h (Fin.cons s p.2)) ^ 2 ∂μ₀ := by
          intro p hp
          have hqi : Integrable (fun q : ℝ × (Fin m → ℝ) =>
              (h (Fin.cons p.1 p.2) - h (Fin.cons q.1 p.2)) ^ 2) (μ₀.prod μ') := by
            dsimp only [μ₀, μ']
            rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
            refine ContinuousOn.integrableOn_compact ((isCompact_Icc : IsCompact I₀).prod
              (isCompact_piCube a' δ)) ?_
            exact ((continuousOn_const.sub (hh.comp (hcons_cont.comp
              (continuous_fst.prodMk continuous_const)).continuousOn
              fun q hq => hmem_cons hq.1 hp.2)).pow 2)
          rw [integral_prod _ hqi]
          simp_rw [integral_const, show μ'.real Set.univ = δ ^ m by
            simp [μ', hvol_Q'], smul_eq_mul, integral_const_mul]
        have hae_p : ∀ᵐ p ∂(μ₀.prod μ'), p ∈ I₀ ×ˢ Q' := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact ae_restrict_mem (measurableSet_Icc.prod (measurableSet_piCube a' δ))
        rw [integral_congr_ae (hae_p.mono fun p hp => hinner_q p hp), integral_const_mul,
          integral_prod_symm _ hF2_int]
        have hd0_int : Integrable (fun p : ℝ × (Fin m → ℝ) => (dh 0 (Fin.cons p.1 p.2)) ^ 2)
            (μ₀.prod μ') := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact (((hdh 0).comp hcons_cont.continuousOn fun p hp =>
            hmem_cons hp.1 hp.2).pow 2).integrableOn_compact
            ((isCompact_Icc : IsCompact I₀).prod (isCompact_piCube a' δ))
        have hle_u : ∫ u : Fin m → ℝ, (∫ t : ℝ, ∫ s : ℝ,
            (h (Fin.cons t u) - h (Fin.cons s u)) ^ 2 ∂μ₀ ∂μ₀) ∂μ' ≤
          ∫ u : Fin m → ℝ, (δ ^ 3 * ∫ s : ℝ, (dh 0 (Fin.cons s u)) ^ 2 ∂μ₀) ∂μ' := by
          refine integral_mono_ae hF2_int.integral_prod_right
            (hd0_int.integral_prod_right.const_mul (δ ^ 3)) ?_
          refine (ae_restrict_mem (measurableSet_piCube a' δ)).mono fun u hu => ?_
          refine poincare_double_1d (a 0) δ hδ
            (hh.comp (hcons_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
              fun t ht => hmem_cons ht hu)
            ((hdh 0).comp (hcons_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
              fun t ht => hmem_cons ht hu)
            fun t ht => ?_
          have hd := hderiv 0 (Fin.cons t u) (hmem_cons ht hu)
          have hupd : (fun s : ℝ => h (Function.update (Fin.cons t u) 0 s)) =
              fun s => h (Fin.cons s u) := by
            ext s
            congr 1
            ext i
            refine Fin.cases (by simp) (fun j => by simp) i
          simpa [hupd] using hd
        have hrhs0 : ∫ w in piCube a δ, (dh 0 w) ^ 2 =
            ∫ u : Fin m → ℝ, ∫ s : ℝ, (dh 0 (Fin.cons s u)) ^ 2 ∂μ₀ ∂μ' := by
          rw [hint_fub (fun w => (dh 0 w) ^ 2) ((hdh 0).pow 2)]
          exact (integral_prod _ hd0_int).symm.trans (integral_prod_symm _ hd0_int)
        calc
          δ ^ m * ∫ u, (∫ t, ∫ s, (h (Fin.cons t u) - h (Fin.cons s u)) ^ 2 ∂μ₀ ∂μ₀) ∂μ'
              ≤ δ ^ m * ∫ u, (δ ^ 3 * ∫ s, (dh 0 (Fin.cons s u)) ^ 2 ∂μ₀) ∂μ' :=
            mul_le_mul_of_nonneg_left hle_u (pow_nonneg hδ.le m)
          _ = δ ^ (m + 3) * ∫ w in piCube a δ, (dh 0 w) ^ 2 := by
            rw [integral_const_mul, ← mul_assoc, ← pow_add, hrhs0]
      have hterm2 :
          ∫ p : ℝ × (Fin m → ℝ), (∫ q : ℝ × (Fin m → ℝ),
              (h (Fin.cons q.1 p.2) - h (Fin.cons q.1 q.2)) ^ 2 ∂(μ₀.prod μ')) ∂(μ₀.prod μ') ≤
            (m : ℝ) * δ ^ (m + 3) *
              ∫ w in piCube a δ, ∑ j : Fin m, (dh j.succ w) ^ 2 := by
        have h4_int : Integrable (fun r : (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ)) =>
            (h (Fin.cons r.2.1 r.1.2) - h (Fin.cons r.2.1 r.2.2)) ^ 2)
            ((μ₀.prod μ').prod (μ₀.prod μ')) := by
          have hm2 : μ₀.prod μ' = volume.restrict (I₀ ×ˢ Q') := by
            dsimp only [μ₀, μ']; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          rw [hm2, Measure.prod_restrict, ← Measure.volume_eq_prod]
          refine ContinuousOn.integrableOn_compact (((isCompact_Icc : IsCompact I₀).prod
            (isCompact_piCube a' δ)).prod
              ((isCompact_Icc : IsCompact I₀).prod (isCompact_piCube a' δ))) ?_
          exact ((hh.comp (hcons_cont.comp ((continuous_fst.comp continuous_snd).prodMk
              (continuous_snd.comp continuous_fst))).continuousOn
              fun r hr => hmem_cons hr.2.1 hr.1.2).sub
            (hh.comp (hcons_cont.comp continuous_snd).continuousOn
              fun r hr => hmem_cons hr.2.1 hr.2.2)).pow 2
        have h3_int : Integrable (fun r : (Fin m → ℝ) × (ℝ × (Fin m → ℝ)) =>
            (h (Fin.cons r.2.1 r.1) - h (Fin.cons r.2.1 r.2.2)) ^ 2)
            (μ'.prod (μ₀.prod μ')) := by
          rw [show μ₀.prod μ' = volume.restrict (I₀ ×ˢ Q') by
              dsimp only [μ₀, μ']; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]]
          dsimp only [μ']; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          refine ContinuousOn.integrableOn_compact ((isCompact_piCube a' δ).prod
            ((isCompact_Icc : IsCompact I₀).prod (isCompact_piCube a' δ))) ?_
          exact ((hh.comp (hcons_cont.comp ((continuous_fst.comp continuous_snd).prodMk
              continuous_fst)).continuousOn fun r hr => hmem_cons hr.2.1 hr.1).sub
            (hh.comp (hcons_cont.comp continuous_snd).continuousOn
              fun r hr => hmem_cons hr.2.1 hr.2.2)).pow 2
        have h3'_int : Integrable (fun r : ℝ × (Fin m → ℝ) =>
            ∫ v : Fin m → ℝ, (h (Fin.cons r.1 r.2) - h (Fin.cons r.1 v)) ^ 2 ∂μ')
            (μ₀.prod μ') := by
          have h3a : Integrable (fun r : (ℝ × (Fin m → ℝ)) × (Fin m → ℝ) =>
              (h (Fin.cons r.1.1 r.1.2) - h (Fin.cons r.1.1 r.2)) ^ 2) ((μ₀.prod μ').prod μ') := by
            have h2b : μ₀.prod μ' = volume.restrict (I₀ ×ˢ Q') := by
              dsimp only [μ₀, μ']; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
            rw [h2b]; dsimp only [μ']; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
            refine ContinuousOn.integrableOn_compact (((isCompact_Icc : IsCompact I₀).prod
              (isCompact_piCube a' δ)).prod (isCompact_piCube a' δ)) ?_
            exact ((hh.comp (hcons_cont.comp continuous_fst).continuousOn
                fun r hr => hmem_cons hr.1.1 hr.1.2).sub
              (hh.comp (hcons_cont.comp ((continuous_fst.comp continuous_fst).prodMk
                continuous_snd)).continuousOn fun r hr => hmem_cons hr.1.1 hr.2)).pow 2
          exact h3a.integral_prod_left
        rw [integral_prod _ h4_int.integral_prod_left]
        simp_rw [integral_const, show μ₀.real Set.univ = δ by
          simp [μ₀, hvol_I₀], smul_eq_mul]
        have hpull_u : ∫ u : Fin m → ℝ,
            (∫ q : ℝ × (Fin m → ℝ), (h (Fin.cons q.1 u) -
              h (Fin.cons q.1 q.2)) ^ 2 ∂(μ₀.prod μ')) ∂μ' =
          ∫ s : ℝ, (∫ u : Fin m → ℝ, ∫ v : Fin m → ℝ,
            (h (Fin.cons s u) - h (Fin.cons s v)) ^ 2 ∂μ' ∂μ') ∂μ₀ := by
          have hcongr : ∀ u ∈ Q',
              ∫ q : ℝ × (Fin m → ℝ), (h (Fin.cons q.1 u) - h (Fin.cons q.1 q.2)) ^ 2 ∂(μ₀.prod μ') =
                ∫ s : ℝ, (∫ v : Fin m → ℝ, (h (Fin.cons s u) - h (Fin.cons s v)) ^ 2 ∂μ') ∂μ₀ := by
            intro u hu
            have hqi : Integrable (fun q : ℝ × (Fin m → ℝ) =>
                (h (Fin.cons q.1 u) - h (Fin.cons q.1 q.2)) ^ 2) (μ₀.prod μ') := by
              dsimp only [μ₀, μ']
              rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
              refine ContinuousOn.integrableOn_compact ((isCompact_Icc : IsCompact I₀).prod
                (isCompact_piCube a' δ)) ?_
              exact ((hh.comp (hcons_cont.comp
                (continuous_fst.prodMk continuous_const)).continuousOn
                  fun q hq => hmem_cons hq.1 hu).sub
                (hh.comp hcons_cont.continuousOn fun q hq => hmem_cons hq.1 hq.2)).pow 2
            exact integral_prod _ hqi
          rw [integral_congr_ae ((ae_restrict_mem (measurableSet_piCube a' δ)).mono hcongr),
            ← integral_prod_symm _ h3'_int, integral_prod _ h3'_int]
        have htail_int : Integrable (fun p : ℝ × (Fin m → ℝ) =>
            ∑ j : Fin m, (dh j.succ (Fin.cons p.1 p.2)) ^ 2) (μ₀.prod μ') := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact (continuousOn_finsetSum _ fun j _ =>
            ((hdh j.succ).comp hcons_cont.continuousOn
              fun p hp => hmem_cons hp.1 hp.2).pow 2).integrableOn_compact
            ((isCompact_Icc : IsCompact I₀).prod (isCompact_piCube a' δ))
        have hle_s : ∫ s : ℝ, (∫ u : Fin m → ℝ, ∫ v : Fin m → ℝ,
            (h (Fin.cons s u) - h (Fin.cons s v)) ^ 2 ∂μ' ∂μ') ∂μ₀ ≤
          ∫ s : ℝ, ((m : ℝ) * δ ^ (m + 2) *
            ∫ u : Fin m → ℝ, ∑ j : Fin m, (dh j.succ (Fin.cons s u)) ^ 2 ∂μ') ∂μ₀ := by
          refine integral_mono_ae h3'_int.integral_prod_left
            (htail_int.integral_prod_left.const_mul _) ?_
          refine (ae_restrict_mem measurableSet_Icc).mono fun s hs => ?_
          refine ih a' δ hδ (fun u => h (Fin.cons s u))
            (fun j u => dh j.succ (Fin.cons s u))
            (hh.comp (hcons_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
              fun u hu => hmem_cons hs hu)
            (fun j => (hdh j.succ).comp
              (hcons_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
              fun u hu => hmem_cons hs hu)
            fun j u hu => ?_
          have hd := hderiv j.succ (Fin.cons s u) (hmem_cons hs hu)
          have hupd : (fun r : ℝ => h (Function.update (Fin.cons s u) j.succ r)) =
              fun r => h (Fin.cons s (Function.update u j r)) := by
            ext r
            congr 1
            ext i
            refine Fin.cases (by rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.cons_zero,
              Fin.cons_zero]) (fun k => ?_) i
            by_cases hkj : k = j
            · subst hkj; simp
            · have hne : k.succ ≠ j.succ := fun he => hkj (Fin.succ_inj.mp he)
              simp [hkj, hne]
          rw [← hupd]; exact hd
        rw [hpull_u]
        calc
          δ * ∫ s, (∫ u, ∫ v, (h (Fin.cons s u) - h (Fin.cons s v)) ^ 2 ∂μ' ∂μ') ∂μ₀
              ≤ δ * ∫ s, ((m : ℝ) * δ ^ (m + 2) *
                  ∫ u, ∑ j : Fin m, (dh j.succ (Fin.cons s u)) ^ 2 ∂μ') ∂μ₀ :=
            mul_le_mul_of_nonneg_left hle_s hδ.le
          _ = (m : ℝ) * δ ^ (m + 3) * ∫ w in piCube a δ, ∑ j : Fin m, (dh j.succ w) ^ 2 := by
            rw [integral_const_mul,
              hint_fub _ (continuousOn_finsetSum _ fun j _ => (hdh j.succ).pow 2)]
            have hpow : δ * ((m : ℝ) * δ ^ (m + 2)) = (m : ℝ) * δ ^ (m + 3) := by
              rw [pow_succ δ (m + 2)]
              ring
            rw [← mul_assoc, hpow]
      have hlhs_eq :
          ∫ x in piCube a δ, ∫ z in piCube a δ, (h x - h z) ^ 2 =
            ∫ p : ℝ × (Fin m → ℝ), (∫ q : ℝ × (Fin m → ℝ),
              (h (Fin.cons p.1 p.2) - h (Fin.cons q.1 q.2)) ^ 2 ∂(μ₀.prod μ')) ∂(μ₀.prod μ') := by
        rw [hint_fub _ hslice_c]
        have hfull : Integrable (fun r : (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ)) =>
            (h (Fin.cons r.1.1 r.1.2) - h (Fin.cons r.2.1 r.2.2)) ^ 2)
            ((μ₀.prod μ').prod (μ₀.prod μ')) := by
          have hm2 : μ₀.prod μ' = volume.restrict (I₀ ×ˢ Q') := by
            dsimp only [μ₀, μ']; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          rw [hm2, Measure.prod_restrict, ← Measure.volume_eq_prod]
          refine ContinuousOn.integrableOn_compact (((isCompact_Icc : IsCompact I₀).prod
            (isCompact_piCube a' δ)).prod
              ((isCompact_Icc : IsCompact I₀).prod (isCompact_piCube a' δ))) ?_
          exact ((hh.comp (hcons_cont.comp continuous_fst).continuousOn
              fun r hr => hmem_cons hr.1.1 hr.1.2).sub
            (hh.comp (hcons_cont.comp continuous_snd).continuousOn
              fun r hr => hmem_cons hr.2.1 hr.2.2)).pow 2
        rw [integral_prod _ hfull.integral_prod_left]
        refine setIntegral_congr_fun measurableSet_Icc fun t ht =>
          setIntegral_congr_fun (measurableSet_piCube a' δ) fun u hu => ?_
        rw [hint_fub (fun z => (h (Fin.cons t u) - h z) ^ 2) ((continuousOn_const.sub hh).pow 2)]
        have hqi : Integrable (fun q : ℝ × (Fin m → ℝ) =>
            (h (Fin.cons t u) - h (Fin.cons q.1 q.2)) ^ 2) (μ₀.prod μ') := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact ((continuousOn_const.sub (hh.comp hcons_cont.continuousOn
            fun q hq => hmem_cons hq.1 hq.2)).pow 2).integrableOn_compact
            ((isCompact_Icc : IsCompact I₀).prod (isCompact_piCube a' δ))
        exact (integral_prod _ hqi).symm
      have hiA : Integrable (fun r : (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ)) =>
          (h (Fin.cons r.1.1 r.1.2) - h (Fin.cons r.2.1 r.1.2)) ^ 2)
          ((μ₀.prod μ').prod (μ₀.prod μ')) := by
        have hm2 : μ₀.prod μ' = volume.restrict (I₀ ×ˢ Q') := by
          dsimp only [μ₀, μ']
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        rw [hm2, Measure.prod_restrict, ← Measure.volume_eq_prod]
        refine ContinuousOn.integrableOn_compact (((isCompact_Icc : IsCompact I₀).prod
          (isCompact_piCube a' δ)).prod
            ((isCompact_Icc : IsCompact I₀).prod (isCompact_piCube a' δ))) ?_
        exact ((hh.comp (hcons_cont.comp continuous_fst).continuousOn
            fun r hr => hmem_cons hr.1.1 hr.1.2).sub
          (hh.comp (hcons_cont.comp ((continuous_fst.comp continuous_snd).prodMk
            (continuous_snd.comp continuous_fst))).continuousOn
            fun r hr => hmem_cons hr.2.1 hr.1.2)).pow 2
      have hiB : Integrable (fun r : (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ)) =>
          (h (Fin.cons r.2.1 r.1.2) - h (Fin.cons r.2.1 r.2.2)) ^ 2)
          ((μ₀.prod μ').prod (μ₀.prod μ')) := by
        have hm2 : μ₀.prod μ' = volume.restrict (I₀ ×ˢ Q') := by
          dsimp only [μ₀, μ']
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        rw [hm2, Measure.prod_restrict, ← Measure.volume_eq_prod]
        refine ContinuousOn.integrableOn_compact (((isCompact_Icc : IsCompact I₀).prod
          (isCompact_piCube a' δ)).prod
            ((isCompact_Icc : IsCompact I₀).prod (isCompact_piCube a' δ))) ?_
        exact ((hh.comp (hcons_cont.comp ((continuous_fst.comp continuous_snd).prodMk
            (continuous_snd.comp continuous_fst))).continuousOn
            fun r hr => hmem_cons hr.2.1 hr.1.2).sub
          (hh.comp (hcons_cont.comp continuous_snd).continuousOn
            fun r hr => hmem_cons hr.2.1 hr.2.2)).pow 2
      have hiFull : Integrable (fun r : (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ)) =>
          (h (Fin.cons r.1.1 r.1.2) - h (Fin.cons r.2.1 r.2.2)) ^ 2)
          ((μ₀.prod μ').prod (μ₀.prod μ')) := by
        have hm2 : μ₀.prod μ' = volume.restrict (I₀ ×ˢ Q') := by
          dsimp only [μ₀, μ']
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        rw [hm2, Measure.prod_restrict, ← Measure.volume_eq_prod]
        refine ContinuousOn.integrableOn_compact (((isCompact_Icc : IsCompact I₀).prod
          (isCompact_piCube a' δ)).prod
            ((isCompact_Icc : IsCompact I₀).prod (isCompact_piCube a' δ))) ?_
        exact ((hh.comp (hcons_cont.comp continuous_fst).continuousOn
            fun r hr => hmem_cons hr.1.1 hr.1.2).sub
          (hh.comp (hcons_cont.comp continuous_snd).continuousOn
            fun r hr => hmem_cons hr.2.1 hr.2.2)).pow 2
      rw [hlhs_eq, ← integral_prod _ hiFull]
      calc
        ∫ r, (h (Fin.cons r.1.1 r.1.2) -
          h (Fin.cons r.2.1 r.2.2)) ^ 2 ∂((μ₀.prod μ').prod (μ₀.prod μ'))
            ≤ ∫ r, (cA * (h (Fin.cons r.1.1 r.1.2) - h (Fin.cons r.2.1 r.1.2)) ^ 2 +
                cB * (h (Fin.cons r.2.1 r.1.2) - h (Fin.cons r.2.1 r.2.2)) ^ 2)
                ∂((μ₀.prod μ').prod (μ₀.prod μ')) := by
          refine integral_mono hiFull ((hiA.const_mul cA).add (hiB.const_mul cB)) fun r => ?_
          have hsp : h (Fin.cons r.1.1 r.1.2) - h (Fin.cons r.2.1 r.2.2) =
              (h (Fin.cons r.1.1 r.1.2) - h (Fin.cons r.2.1 r.1.2)) +
                (h (Fin.cons r.2.1 r.1.2) - h (Fin.cons r.2.1 r.2.2)) := by ring
          rw [hsp]
          exact hq_ineq _ _
        _ = cA * (∫ p, (∫ q, (h (Fin.cons p.1 p.2) - h (Fin.cons q.1 p.2)) ^ 2
                ∂(μ₀.prod μ')) ∂(μ₀.prod μ')) +
              cB * (∫ p, (∫ q, (h (Fin.cons q.1 p.2) - h (Fin.cons q.1 q.2)) ^ 2
                ∂(μ₀.prod μ')) ∂(μ₀.prod μ')) := by
          rw [integral_add (hiA.const_mul cA) (hiB.const_mul cB), integral_const_mul,
            integral_const_mul, integral_prod _ hiA, integral_prod _ hiB]
        _ ≤ cA * (δ ^ (m + 3) * ∫ w in piCube a δ, (dh 0 w) ^ 2) +
              cB * ((m : ℝ) * δ ^ (m + 3) *
                ∫ w in piCube a δ, ∑ j : Fin m, (dh j.succ w) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hterm1 (by positivity))
            (mul_le_mul_of_nonneg_left hterm2 (by positivity))
        _ = ((m + 1 : ℕ) : ℝ) * δ ^ (m + 1 + 2) *
              ∫ w in piCube a δ, ∑ i : Fin (m + 1), (dh i w) ^ 2 := by
          have hcBm : cB * (m : ℝ) = cA := by dsimp [cB, cA]; field_simp [hm_pos.ne']
          have hi0 : IntegrableOn (fun w => (dh 0 w) ^ 2) (piCube a δ) :=
            ((hdh 0).pow 2).integrableOn_compact (isCompact_piCube a δ)
          have hit : IntegrableOn (fun w => ∑ j : Fin m, (dh j.succ w) ^ 2) (piCube a δ) :=
            (continuousOn_finsetSum _ fun j _ => (hdh j.succ).pow 2).integrableOn_compact
              (isCompact_piCube a δ)
          have hsum_eq : ∫ w in piCube a δ, ∑ i : Fin (m + 1), (dh i w) ^ 2 =
              (∫ w in piCube a δ, (dh 0 w) ^ 2) +
                ∫ w in piCube a δ, ∑ j : Fin m, (dh j.succ w) ^ 2 := by
            simp_rw [Fin.sum_univ_succ]
            exact integral_add hi0 hit
          rw [hsum_eq, Nat.cast_succ]
          have : cB * ((m : ℝ) * δ ^ (m + 3) * ∫ w in piCube a δ, ∑ j : Fin m, (dh j.succ w) ^ 2) =
              cA * (δ ^ (m + 3) * ∫ w in piCube a δ, ∑ j : Fin m, (dh j.succ w) ^ 2) := by
            rw [← mul_assoc, ← mul_assoc, hcBm, mul_assoc]
          rw [this]
          dsimp [cA]
          ring

/-- Subcube mean-variance Poincaré bound on `Q = piCube a δ`:
`∫_{Q} (h x - avg_Q h)^2 ≤ m δ^2 ∫_{Q} ∑_i (dh_i)^2`. -/
lemma poincare_avg_piCube {m : ℕ} (a : Fin m → ℝ) {δ : ℝ} (hδ : 0 < δ)
    {h : (Fin m → ℝ) → ℝ} {dh : Fin m → (Fin m → ℝ) → ℝ}
    (hh : ContinuousOn h (piCube a δ)) (hdh : ∀ i : Fin m, ContinuousOn (dh i) (piCube a δ))
    (hderiv : ∀ i : Fin m, ∀ w ∈ piCube a δ,
      HasDerivWithinAt (fun s : ℝ => h (Function.update w i s))
        (dh i w) (Icc (a i) (a i + δ)) (w i)) :
    let avg : ℝ := (δ ^ m)⁻¹ * ∫ z in piCube a δ, h z
    ∫ x in piCube a δ, (h x - avg) ^ 2 ≤
      (m : ℝ) * δ ^ 2 * ∫ w in piCube a δ, ∑ i : Fin m, (dh i w) ^ 2 := by
  intro avg
  have hvol : volume.real (piCube a δ) = δ ^ m := volume_real_piCube a hδ.le
  have hdm : 0 < δ ^ m := pow_pos hδ m
  have hfin : volume (piCube a δ) ≠ ⊤ := (isCompact_piCube a δ).measure_lt_top.ne
  have hh_int : IntegrableOn h (piCube a δ) := hh.integrableOn_compact (isCompact_piCube a δ)
  have hjensen : ∀ x ∈ piCube a δ,
      (h x - avg) ^ 2 ≤ (δ ^ m)⁻¹ * ∫ z in piCube a δ, (h x - h z) ^ 2 := by
    intro x _
    set D : ℝ := h x - avg
    have hint_diff : IntegrableOn (fun z => h x - h z) (piCube a δ) :=
      (integrableOn_const (hs := hfin)).sub hh_int
    have hint_sq : IntegrableOn (fun z => (h x - h z) ^ 2) (piCube a δ) :=
      ((continuousOn_const.sub hh).pow 2).integrableOn_compact (isCompact_piCube a δ)
    have hmean : ∫ z in piCube a δ, (h x - h z) = δ ^ m * D := by
      rw [integral_sub (integrableOn_const (hs := hfin) (C := h x)) hh_int, setIntegral_const, hvol,
        smul_eq_mul]
      dsimp [D, avg]
      field_simp [hdm.ne']
    have hnn : 0 ≤ ∫ z in piCube a δ, ((h x - h z) - D) ^ 2 :=
      setIntegral_nonneg (measurableSet_piCube a δ) fun _ _ => sq_nonneg _
    have hexp : ∫ z in piCube a δ, ((h x - h z) - D) ^ 2 =
        (∫ z in piCube a δ, (h x - h z) ^ 2) - δ ^ m * D ^ 2 := by
      have heq : (fun z => ((h x - h z) - D) ^ 2) =
          fun z => (h x - h z) ^ 2 + ((-2 * D) * (h x - h z) + D ^ 2) := by
        ext z
        ring
      have hia1 := integral_add hint_sq ((hint_diff.const_mul (-2 *
        D)).add (integrableOn_const (hs := hfin) (C := D ^ 2)))
      have hia2 := integral_add (hint_diff.const_mul (-2 * D)) (integrableOn_const (hs :=
        hfin) (C := D ^ 2))
      dsimp only [Pi.add_apply] at hia1 hia2
      rw [heq, hia1, hia2,
        integral_const_mul, hmean, setIntegral_const, hvol, smul_eq_mul]
      ring
    rw [hexp] at hnn
    rw [le_inv_mul_iff₀ hdm]
    linarith
  have hprod_int : Integrable (fun p : (Fin m → ℝ) × (Fin m → ℝ) => (h p.1 - h p.2) ^ 2)
      ((volume.restrict (piCube a δ)).prod (volume.restrict (piCube a δ))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (((hh.comp continuous_fst.continuousOn fun p hp => hp.1).sub
      (hh.comp continuous_snd.continuousOn fun p hp => hp.2)).pow 2).integrableOn_compact
      ((isCompact_piCube a δ).prod (isCompact_piCube a δ))
  calc
    ∫ x in piCube a δ, (h x - avg) ^ 2
        ≤ ∫ x in piCube a δ, (δ ^ m)⁻¹ * ∫ z in piCube a δ, (h x - h z) ^ 2 :=
      setIntegral_mono_on
        (((hh.sub continuousOn_const).pow 2).integrableOn_compact (isCompact_piCube a δ))
        (hprod_int.integral_prod_left.const_mul _) (measurableSet_piCube a δ) hjensen
    _ = (δ ^ m)⁻¹ * ∫ x in piCube a δ, ∫ z in piCube a δ, (h x - h z) ^ 2 :=
      integral_const_mul _ _
    _ ≤ (δ ^ m)⁻¹ * ((m : ℝ) * δ ^ (m + 2) * ∫ w in piCube a δ, ∑ i : Fin m, (dh i w) ^ 2) :=
      mul_le_mul_of_nonneg_left (poincare_double_piCube m a δ hδ h dh hh hdh hderiv)
        (inv_nonneg.mpr hdm.le)
    _ = (m : ℝ) * δ ^ 2 * ∫ w in piCube a δ, ∑ i : Fin m, (dh i w) ^ 2 := by
      rw [pow_add δ m 2]
      field_simp [hdm.ne']

/-- Rellich compactness on an arbitrary closed cube `eucBox a L ⊆ Euc n`: any sequence of `C¹`
functions with uniformly bounded `L² + ∇L²` energy admits an `L²`-Cauchy subsequence. -/
lemma rellich_eucBox {n : ℕ} (a : Fin n → ℝ) {L : ℝ} (hL : 0 < L)
    (h : ℕ → Euc n → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hcd : ∀ k : ℕ, ContDiffOn ℝ 1 (h k) (eucBox a L))
    (hen : ∀ k : ℕ,
      (∫ y in eucBox a L, (h k y) ^ 2) +
        (∫ y in eucBox a L, ∑ i : Fin n,
          (fderivWithin ℝ (h k) (eucBox a L) y (EuclideanSpace.single i 1)) ^ 2) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ i ≥ K, ∀ j ≥ K,
        ∫ y in eucBox a L, (h (φ i) y - h (φ j) y) ^ 2 < ε := by
  let g : ℕ → (Fin n → ℝ) → ℝ := fun k u => h k (WithLp.toLp 2 u)
  let dg : ℕ → Fin n → (Fin n → ℝ) → ℝ := fun k i u =>
    fderivWithin ℝ (h k) (eucBox a L) (WithLp.toLp 2 u) (EuclideanSpace.single i 1)
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → Euc n) volume volume :=
    PiLp.volume_preserving_toLp (Fin n)
  have hpre : (WithLp.toLp 2 : (Fin n → ℝ) → Euc n) ⁻¹' eucBox a L = piCube a L := by
    ext u
    simp only [eucBox, piCube, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    rfl
  have hbox_ud : UniqueDiffOn ℝ (eucBox a L) := by
    have hconv : Convex ℝ (eucBox a L) := by
      intro x hx y hy s t hs ht hst i
      have hx1 : a i ≤ x i := (hx i).1
      have hx2 : x i ≤ a i + L := (hx i).2
      have hy1 : a i ≤ y i := (hy i).1
      have hy2 : y i ≤ a i + L := (hy i).2
      have hlo : a i = s * a i + t * a i := by rw [← add_mul, hst, one_mul]
      have hhi : a i + L = s * (a i + L) + t * (a i + L) := by rw [← add_mul, hst, one_mul]
      exact ⟨by
        change a i ≤ s * x i + t * y i
        linarith [mul_le_mul_of_nonneg_left hx1 hs, mul_le_mul_of_nonneg_left hy1 ht],
        by change s * x i + t * y i ≤ a i + L; linarith [mul_le_mul_of_nonneg_left hx2 hs,
          mul_le_mul_of_nonneg_left hy2 ht]⟩
    have hint_ne : (interior (eucBox a L)).Nonempty := by
      let c : Euc n := WithLp.toLp 2 (fun i => a i + L / 2)
      have hopen : IsOpen {y : Euc n | ∀ i : Fin n, y i ∈ Ioo (a i) (a i + L)} := by
        have : {y : Euc n | ∀ i : Fin n, y i ∈ Ioo (a i) (a i + L)} =
            ⋂ i : Fin n, (fun y : Euc n => y i) ⁻¹' Ioo (a i) (a i + L) := by ext y; simp
        rw [this]
        exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
      exact ⟨c, mem_interior.mpr ⟨{y : Euc n | ∀ i : Fin n, y i ∈ Ioo (a i) (a i + L)},
        fun y hy i => Ioo_subset_Icc_self (hy i), hopen,
        fun i => ⟨by change a i < a i + L / 2; linarith,
          by change a i + L / 2 < a i + L; linarith⟩⟩⟩
    exact uniqueDiffOn_convex hconv hint_ne
  have hg_c : ∀ k : ℕ, ContinuousOn (g k) (piCube a L) := fun k =>
    (hcd k).continuousOn.comp (PiLp.continuous_toLp 2 _).continuousOn fun u hu =>
      by rwa [← hpre] at hu
  have hdg_c : ∀ k i, ContinuousOn (dg k i) (piCube a L) := fun k i =>
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp_continuousOn
      ((hcd k).continuousOn_fderivWithin hbox_ud le_rfl)).comp
      (PiLp.continuous_toLp 2 _).continuousOn fun u hu => by rwa [← hpre] at hu
  have hg_deriv : ∀ k i, ∀ w ∈ piCube a L,
      HasDerivWithinAt (fun s : ℝ => g k (Function.update w i s)) (dg k i w)
        (Icc (a i) (a i + L)) (w i) := by
    intro k i w hw
    have hfd : HasFDerivWithinAt (h k) (fderivWithin ℝ (h k) (eucBox a L) (WithLp.toLp 2 w))
        (eucBox a L) (WithLp.toLp 2 w) :=
      ((hcd k).differentiableOn (by simp) (WithLp.toLp 2 w) (by rwa
        [← hpre] at hw)).hasFDerivWithinAt
    let γ : ℝ → Euc n := fun s => WithLp.toLp 2 (Function.update w i s)
    have hγ : HasDerivAt γ (EuclideanSpace.single i 1) (w i) := by
      have hlin : γ = fun s =>
          WithLp.toLp 2 w + (s - w i) • EuclideanSpace.single i 1 := by
        ext s j
        by_cases hji : j = i
        · subst hji; simp [γ]
        · simp [γ, hji]
      rw [hlin]
      simpa using (((hasDerivAt_id (w i)).sub_const (w i)).smul_const
        (EuclideanSpace.single i (1 : ℝ))).const_add (WithLp.toLp 2 w)
    have hγw : γ (w i) = WithLp.toLp 2 w := by ext j; simp [γ]
    have hmaps : Set.MapsTo γ (Icc (a i) (a i + L)) (eucBox a L) := by
      intro s hs j
      by_cases hji : j = i
      · subst hji; simpa [γ] using hs
      · simpa [γ, hji] using hw j trivial
    rw [← hγw] at hfd
    have hc := hfd.comp_hasDerivWithinAt (w i) hγ.hasDerivWithinAt hmaps
    have hfn : (h k ∘ γ) = fun s : ℝ => g k (Function.update w i s) := rfl
    rw [hfn] at hc
    simpa [dg, hγw] using hc
  have hchg_int : ∀ F : Euc n → ℝ,
      ∫ y in eucBox a L, F y = ∫ u in piCube a L, F (WithLp.toLp 2 u) := fun F => by
    have h1 := (hmp.setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding F (eucBox a L)).symm
    rwa [hpre] at h1
  let subA (D : ℕ) (α : Fin n → Fin (D + 1)) (i : Fin n) : ℝ :=
    a i + (α i : ℝ) * (L / ((D + 1 : ℕ) : ℝ))
  let subQ (D : ℕ) (α : Fin n → Fin (D + 1)) : Set (Fin n → ℝ) :=
    piCube (subA D α) (L / ((D + 1 : ℕ) : ℝ))
  let subOpen (D : ℕ) (α : Fin n → Fin (D + 1)) : Set (Fin n → ℝ) :=
    Set.pi Set.univ fun i : Fin n =>
      Ioo (subA D α i) (subA D α i + L / ((D + 1 : ℕ) : ℝ))
  let avg (D : ℕ) (k : ℕ) (α : Fin n → Fin (D + 1)) : ℝ :=
    ((L / ((D + 1 : ℕ) : ℝ)) ^ n)⁻¹ * ∫ z in subQ D α, g k z
  have hsub_in : ∀ D α, subQ D α ⊆ piCube a L := by
    intro D α u hu i _
    have hi := hu i trivial
    have hδ : 0 < L / ((D + 1 : ℕ) : ℝ) := by positivity
    have hα1 : ((α i : ℕ) : ℝ) + 1 ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast (α i).2
    have hub : subA D α i + L / ((D + 1 : ℕ) : ℝ) ≤ a i + L := by
      dsimp [subA]
      have : (((α i : ℕ) : ℝ) + 1) * (L / ((D + 1 : ℕ) : ℝ)) ≤
          ((D + 1 : ℕ) : ℝ) * (L / ((D + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hα1 hδ.le
      have hcan : ((D + 1 : ℕ) : ℝ) * (L / ((D + 1 : ℕ) : ℝ)) = L :=
        mul_div_cancel₀ L (by positivity)
      linarith
    exact ⟨le_trans (by dsimp [subA]; linarith [mul_nonneg (Nat.cast_nonneg (α i).1) hδ.le]) hi.1,
      hi.2.trans hub⟩
  have hopen_disj : ∀ D, Pairwise (fun α₁ α₂ : Fin n → Fin (D + 1) =>
      Disjoint (subOpen D α₁) (subOpen D α₂)) := by
    intro D α₁ α₂ hne
    obtain ⟨i, hi⟩ : ∃ i, α₁ i ≠ α₂ i := Function.ne_iff.mp hne
    refine Set.disjoint_left.mpr fun u h1 h2 => ?_
    have hδ : 0 < L / ((D + 1 : ℕ) : ℝ) := by positivity
    rcases lt_or_gt_of_ne hi with hlt | hlt
    · have hle : ((α₁ i : ℕ) : ℝ) + 1 ≤ ((α₂ i : ℕ) : ℝ) := by exact_mod_cast hlt
      have : subA D α₁ i + L / ((D + 1 : ℕ) : ℝ) ≤ subA D α₂ i := by
        dsimp [subA]
        nlinarith
      linarith [(h1 i trivial).2, (h2 i trivial).1]
    · have hle : ((α₂ i : ℕ) : ℝ) + 1 ≤ ((α₁ i : ℕ) : ℝ) := by exact_mod_cast hlt
      have : subA D α₂ i + L / ((D + 1 : ℕ) : ℝ) ≤ subA D α₁ i := by
        dsimp [subA]
        nlinarith
      linarith [(h2 i trivial).2, (h1 i trivial).1]
  have hgrid_null : ∀ (i : Fin n) (c : ℝ), volume {u : Fin n → ℝ | u i = c} = 0 := by
    intro i c
    cases n with
    | zero => exact Fin.elim0 i
    | succ n' =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) => ℝ) i
    have hmp_e : MeasurePreserving e.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n' + 1) => ℝ) i).symm e
    rw [← hmp_e.measure_preimage (isClosed_eq
      (continuous_apply i) continuous_const).measurableSet.nullMeasurableSet]
    have hpre_c : e.symm ⁻¹' {u : Fin (n' + 1) → ℝ | u i = c} = ({c} : Set ℝ) ×ˢ Set.univ := by
      ext p
      simp [e]
    rw [hpre_c, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hcover_eq : ∀ D (F : (Fin n → ℝ) → ℝ),
      IntegrableOn F (piCube a L) →
      ∫ u in piCube a L, F u = ∑ α : Fin n → Fin (D + 1), ∫ u in subQ D α, F u := by
    intro D F hFi
    set δ : ℝ := L / ((D + 1 : ℕ) : ℝ)
    have hδ : 0 < δ := by positivity
    have hcell_eq : ∀ α, ∫ u in subQ D α, F u = ∫ u in subOpen D α, F u := by
      intro α
      have hnull : volume (subQ D α \ subOpen D α) = 0 := by
        have hsub : subQ D α \ subOpen D α ⊆
            ⋃ i : Fin n, ({u : Fin n → ℝ | u i = subA D α i} ∪
              {u : Fin n → ℝ | u i = subA D α i + δ}) := by
          intro u ⟨hu1, hu2⟩
          simp only [subOpen, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hu2
          rcases hu2 with ⟨i, hni⟩
          have hcc := hu1 i trivial
          refine Set.mem_iUnion.mpr ⟨i, ?_⟩
          by_cases h1 : u i = subA D α i
          · exact Or.inl h1
          · by_cases h2 : u i = subA D α i + δ
            · exact Or.inr h2
            · exact False.elim (hni ⟨lt_of_le_of_ne hcc.1 (Ne.symm h1),
                lt_of_le_of_ne hcc.2 h2⟩)
        exact measure_mono_null hsub (measure_iUnion_null fun i =>
          measure_union_null (hgrid_null i _) (hgrid_null i _))
      have hso : subOpen D α ⊆ subQ D α := fun u hu i _ => Ioo_subset_Icc_self (hu i trivial)
      have hae : Measure.restrict volume (subQ D α) = Measure.restrict volume (subOpen D α) :=
        Measure.restrict_congr_set (by
          refine measure_mono_null (fun u hu => ?_) hnull
          change ¬ (u ∈ subQ D α) = (u ∈ subOpen D α) at hu
          simp only [eq_iff_iff] at hu
          exact ⟨by tauto, by tauto⟩)
      rw [hae]
    simp_rw [hcell_eq]
    have hopen_meas : ∀ α, MeasurableSet (subOpen D α) := fun _ =>
      MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    have hunion_sub : (⋃ α : Fin n → Fin (D + 1), subOpen D α) ⊆ piCube a L :=
      Set.iUnion_subset fun α u hu => hsub_in D α (fun i _ => Ioo_subset_Icc_self (hu i trivial))
    have hdiff_null : volume (piCube a L \ ⋃ α : Fin n → Fin (D + 1), subOpen D α) = 0 := by
      have hsub : piCube a L \ (⋃ α : Fin n → Fin (D + 1), subOpen D α) ⊆
          ⋃ i : Fin n, ⋃ r ∈ Finset.range (D + 2),
            {u : Fin n → ℝ | u i = a i + (r : ℝ) * δ} := by
        intro u ⟨hu, hnot⟩
        by_contra hng
        have hfind : ∀ i : Fin n, ∃ r : Fin (D + 1),
            u i ∈ Ioo (a i + (r : ℝ) * δ) (a i + ((r : ℝ) + 1) * δ) := by
          intro i
          have hcc := hu i trivial
          have hne_grid : ∀ r < D + 2, u i ≠ a i + (r : ℝ) * δ := fun r hr heq =>
            hng (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr hr, heq⟩⟩)
          let t : ℝ := (u i - a i) / δ
          have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hcc.1) hδ.le
          have htD : t < ((D + 1 : ℕ) : ℝ) := by
            have hle : t ≤ ((D + 1 : ℕ) : ℝ) := by
              dsimp [t, δ]
              rw [div_le_iff₀ hδ]
              have : ((D + 1 : ℕ) : ℝ) * (L / ((D + 1 : ℕ) : ℝ)) = L :=
                mul_div_cancel₀ L (by positivity)
              linarith [hcc.2]
            refine lt_of_le_of_ne hle fun heq => hne_grid (D + 1) (by omega) ?_
            have : u i - a i = ((D + 1 : ℕ) : ℝ) * δ := (div_eq_iff hδ.ne').mp heq
            linarith
          let k : ℕ := Nat.floor t
          have hk_lt : k < D + 1 := (Nat.floor_lt ht0).mpr htD
          refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
          · have hkle : (k : ℝ) ≤ t := Nat.floor_le ht0
            have hkne : (k : ℝ) ≠ t := fun heq => hne_grid k (by omega) (by
              have : u i - a i = (k : ℝ) * δ := (div_eq_iff hδ.ne').mp heq.symm
              linarith)
            have : (k : ℝ) * δ < u i - a i := (lt_div_iff₀ hδ).mp (lt_of_le_of_ne hkle hkne)
            linarith
          · have : u i - a i < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one t)
            linarith
        choose α hα using hfind
        exact hnot (Set.mem_iUnion.mpr ⟨α, fun i _ => by
          have := hα i
          exact ⟨this.1, by dsimp [subA]; linarith [this.2]⟩⟩)
      exact measure_mono_null hsub (measure_iUnion_null fun i =>
        measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun r _ => hgrid_null i _)
    rw [← integral_biUnion_finset Finset.univ (fun α _ => hopen_meas α)
      (fun α₁ _ α₂ _ hne => hopen_disj D hne)
      (fun α _ => hFi.mono_set (fun u hu => hsub_in D α
        (fun i _ => Ioo_subset_Icc_self (hu i trivial))))]
    have hunion_eq : (⋃ α ∈ (Finset.univ : Finset (Fin n → Fin (D + 1))), subOpen D α) =
        ⋃ α, subOpen D α := by simp
    rw [hunion_eq]
    have hae : Measure.restrict volume (piCube a L) =
        Measure.restrict volume (⋃ α, subOpen D α) :=
      Measure.restrict_congr_set (by
        refine measure_mono_null (fun u hu => ?_) hdiff_null
        change ¬ (u ∈ piCube a L) = (u ∈ ⋃ α, subOpen D α) at hu
        simp only [eq_iff_iff] at hu
        exact ⟨by tauto, by tauto⟩)
    rw [hae]
  have havg_bound : ∀ D k α, |avg D k α| ≤ ((L / ((D + 1 : ℕ) : ℝ)) ^ n)⁻¹ *
      (1 + B + L ^ n) := by
    intro D k α
    set δ : ℝ := L / ((D + 1 : ℕ) : ℝ)
    have hδn : 0 < δ ^ n := pow_pos (by positivity) n
    dsimp [avg]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hδn)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδn.le)
    have h1 : |∫ z in subQ D α, g k z| ≤ ∫ z in piCube a L, |g k z| :=
      (abs_integral_le_integral_abs).trans
        (setIntegral_mono_set ((hg_c k).abs.integrableOn_compact (isCompact_piCube a L))
          (ae_of_all _ fun _ => abs_nonneg _) (hsub_in D α).eventuallyLE)
    have h2 : ∫ z in piCube a L, |g k z| ≤ ∫ z in piCube a L, ((g k z) ^ 2 + 1) :=
      setIntegral_mono_on ((hg_c k).abs.integrableOn_compact (isCompact_piCube a L))
        ((((hg_c k).pow 2).add continuousOn_const).integrableOn_compact (isCompact_piCube a L))
        (measurableSet_piCube a L) fun z _ => by nlinarith [sq_abs (g k z), abs_nonneg (g k z)]
    have h3 : ∫ z in piCube a L, ((g k z) ^ 2 + 1) = (∫ z in piCube a L, (g k z) ^ 2) + L ^ n := by
      have hia := integral_add (f := fun z => (g k z) ^ 2) (g := fun _ =>
        (1 : ℝ)) (((hg_c k).pow 2).integrableOn_compact (isCompact_piCube a L)) (integrableOn_const
        (hs := by
        rw [piCube, volume_pi_pi]
        exact ENNReal.prod_ne_top fun _ _ => by
          rw [Real.volume_Icc]
          exact ENNReal.ofReal_ne_top) (C := (1 : ℝ)))
      rw [hia, setIntegral_const, volume_real_piCube a hL.le, smul_eq_mul, mul_one]
    have h4 : ∫ z in piCube a L, (g k z) ^ 2 ≤ B := by
      rw [← hchg_int (fun y => (h k y) ^ 2)]
      have hgrad_nn : 0 ≤ ∫ y in eucBox a L, ∑ i : Fin n,
          (fderivWithin ℝ (h k) (eucBox a L) y (EuclideanSpace.single i 1)) ^ 2 :=
        setIntegral_nonneg ((show MeasurableSet (eucBox a L) from by
          have heq : eucBox a L = ⋂ i : Fin n, (fun y : Euc n => y i) ⁻¹' Icc (a i) (a i + L) := by
            ext y
            simp [eucBox]
          rw [heq]
          exact (isClosed_iInter fun i =>
            isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)).measurableSet)) fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith [hen k]
    linarith
  have hstep_sub : ∀ (D : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ χ : ℕ → ℕ, StrictMono χ ∧
        ∃ lim : (Fin n → Fin (D + 1)) → ℝ,
          Tendsto (fun k => avg D (ψ (χ k))) atTop (𝓝 lim) := by
    intro D ψ _
    let R : ℝ := ((L / ((D + 1 : ℕ) : ℝ)) ^ n)⁻¹ * (1 + B + L ^ n)
    let K : Set ((Fin n → Fin (D + 1)) → ℝ) := Set.pi Set.univ fun _ => Icc (-R) R
    have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    have hmem : ∀ k : ℕ, avg D (ψ k) ∈ K := fun k α _ => abs_le.mp (havg_bound D (ψ k) α)
    obtain ⟨lim, _, χ, hχ, htend⟩ := hKc.tendsto_subseq hmem
    exact ⟨χ, hχ, lim, htend⟩
  have hchain : ∃ seq : ℕ → ℕ → ℕ,
      (∀ D, StrictMono (seq D)) ∧
      (∀ D, ∃ χ : ℕ → ℕ, StrictMono χ ∧ seq (D + 1) = seq D ∘ χ) ∧
      ∀ D, ∃ lim : (Fin n → Fin (D + 1)) → ℝ,
        Tendsto (fun k => avg D (seq (D + 1) k)) atTop (𝓝 lim) := by
    have hnext_ex : ∀ (D : ℕ) (ψ : {f : ℕ → ℕ // StrictMono f}),
        ∃ χ : {f : ℕ → ℕ // StrictMono f}, ∃ lim : (Fin n → Fin (D + 1)) → ℝ,
          Tendsto (fun k => avg D (ψ.1 (χ.1 k))) atTop (𝓝 lim) := fun D ψ => by
      obtain ⟨χ, hχ, lim, hlim⟩ := hstep_sub D ψ.1 ψ.2
      exact ⟨⟨χ, hχ⟩, lim, hlim⟩
    choose next limFn hnext using hnext_ex
    let build : ℕ → {f : ℕ → ℕ // StrictMono f} :=
      Nat.rec ⟨id, strictMono_id⟩ fun D prev => ⟨prev.1 ∘ (next D prev).1,
        prev.2.comp (next D prev).2⟩
    exact ⟨fun D => (build D).1, fun D => (build D).2,
      fun D => ⟨(next D (build D)).1, (next D (build D)).2, rfl⟩,
      fun D => ⟨limFn D (build D), hnext D (build D)⟩⟩
  obtain ⟨seq, hsm, hsub_seq, hconv⟩ := hchain
  let φ : ℕ → ℕ := fun k => seq k k
  have hsub_ge : ∀ D₁ D₂, D₁ ≤ D₂ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ seq D₂ = seq D₁ ∘ τ := by
    intro D₁ D₂ hle
    induction hle with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨τ₁, hτ₁, heq₁⟩ := ih
      obtain ⟨χ, hχ, heq₂⟩ := hsub_seq m
      exact ⟨τ₁ ∘ χ, hτ₁.comp hχ, by rw [heq₂, heq₁]; rfl⟩
  have hφ_mono : StrictMono φ := by
    intro i j hij
    obtain ⟨τ, hτ, heq⟩ := hsub_ge i j hij.le
    change seq i i < seq j j
    rw [heq, Function.comp_apply]
    exact hsm i (lt_of_lt_of_le hij (hτ.id_le j))
  have hφ_conv : ∀ D, ∃ lim : (Fin n → Fin (D + 1)) → ℝ,
      Tendsto (fun k => avg D (φ k)) atTop (𝓝 lim) := by
    intro D
    obtain ⟨lim, hlim⟩ := hconv D
    refine ⟨lim, Metric.tendsto_atTop.mpr fun η hη => ?_⟩
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim η hη
    refine ⟨max (D + 1) N₀, fun k hk => ?_⟩
    obtain ⟨τ, hτ, heq⟩ := hsub_ge (D + 1) k (le_max_left _ _ |>.trans hk)
    have htk : N₀ ≤ τ k := (le_max_right _ _ |>.trans hk).trans (hτ.id_le k)
    have hfk : φ k = seq (D + 1) (τ k) := congr_fun heq k
    rw [hfk]
    exact hN₀ (τ k) htk
  refine ⟨φ, hφ_mono, fun ε hε => ?_⟩
  obtain ⟨D', hD'⟩ := exists_nat_gt (Real.sqrt (12 * ((n : ℝ) + 1) * L ^ 2 * (B + 1) / ε))
  set δ' : ℝ := L / ((D' + 1 : ℕ) : ℝ)
  have hδ' : 0 < δ' := by positivity
  have htail' : 6 * (n : ℝ) * δ' ^ 2 * B < ε / 2 := by
    have hDp : Real.sqrt (12 * ((n : ℝ) + 1) * L ^ 2 * (B + 1) / ε) < ((D' + 1 : ℕ) : ℝ) :=
      hD'.trans (by push_cast; linarith)
    have hsq : 12 * ((n : ℝ) + 1) * L ^ 2 * (B + 1) / ε < ((D' + 1 : ℕ) : ℝ) ^ 2 := by
      have h0 := Real.sqrt_nonneg (12 * ((n : ℝ) + 1) * L ^ 2 * (B + 1) / ε)
      have := mul_lt_mul'' hDp hDp h0 h0
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at this
    have h1 : 12 * ((n : ℝ) + 1) * L ^ 2 * (B + 1) < ε * ((D' + 1 : ℕ) : ℝ) ^ 2 := by
      linarith [(div_lt_iff₀ hε).mp hsq]
    have h2 : 12 * (n : ℝ) * L ^ 2 * B ≤ 12 * ((n : ℝ) + 1) * L ^ 2 * (B + 1) := by
      have hn : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hB1 : B ≤ B + 1 := by linarith
      have hnb : (n : ℝ) * B ≤ ((n : ℝ) + 1) * (B + 1) :=
        mul_le_mul hn hB1 hB (by positivity)
      nlinarith [sq_nonneg L]
    have hposD : (0 : ℝ) < ((D' + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have h3 : 6 * (n : ℝ) * δ' ^ 2 * B * ((D' + 1 : ℕ) : ℝ) ^ 2 = 6 * (n : ℝ) * L ^ 2 * B := by
      dsimp [δ']
      field_simp [hposD.ne']
    nlinarith
  obtain ⟨lim, hlim⟩ := hφ_conv D'
  let cardD : ℝ := (Fintype.card (Fin n → Fin (D' + 1)) : ℝ)
  have hcard_pos : 0 < cardD := Nat.cast_pos.mpr Fintype.card_pos
  let η : ℝ := Real.sqrt (ε / (24 * cardD * δ' ^ n))
  have hη : 0 < η := by positivity
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim η hη
  refine ⟨K, fun i hi j hj => ?_⟩
  rw [hchg_int]
  have hdiff_i : IntegrableOn (fun u => (g (φ i) u - g (φ j) u) ^ 2) (piCube a L) :=
    (((hg_c (φ i)).sub (hg_c (φ j))).pow 2).integrableOn_compact (isCompact_piCube a L)
  rw [hcover_eq D' _ hdiff_i]
  have hpoinc_sum : ∀ k : ℕ,
      ∑ α : Fin n → Fin (D' + 1), ∫ u in subQ D' α, (g k u - avg D' k α) ^ 2 ≤
        (n : ℝ) * δ' ^ 2 * B := by
    intro k
    have hgrad_i : IntegrableOn (fun w => ∑ r : Fin n, (dg k r w) ^ 2) (piCube a L) :=
      (continuousOn_finsetSum _ fun r _ => (hdg_c k r).pow 2).integrableOn_compact
        (isCompact_piCube a L)
    calc
      ∑ α, ∫ u in subQ D' α, (g k u - avg D' k α) ^ 2
          ≤ ∑ α, (n : ℝ) * δ' ^ 2 * ∫ w in subQ D' α, ∑ r : Fin n, (dg k r w) ^ 2 := by
        refine Finset.sum_le_sum fun α _ =>
          poincare_avg_piCube (subA D' α) hδ'
            ((hg_c k).mono (hsub_in D' α))
            (fun r => (hdg_c k r).mono (hsub_in D' α))
            fun r w hw => (hg_deriv k r w (hsub_in D' α hw)).mono fun s hs => by
              have hsw : Function.update w r s ∈ subQ D' α := by
                intro l _
                by_cases hlr : l = r
                · subst hlr; rw [Function.update_self]; exact hs
                · rw [Function.update_of_ne hlr]; exact hw l trivial
              exact by simpa [Function.update_self] using hsub_in D' α hsw r trivial
      _ = (n : ℝ) * δ' ^ 2 * ∫ w in piCube a L, ∑ r : Fin n, (dg k r w) ^ 2 := by
        rw [← Finset.mul_sum, ← hcover_eq D' _ hgrad_i]
      _ ≤ (n : ℝ) * δ' ^ 2 * B := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hchg_int (fun y => ∑ r : Fin n,
          (fderivWithin ℝ (h k) (eucBox a L) y (EuclideanSpace.single r 1)) ^ 2)]
        have hl2_nn : 0 ≤ ∫ y in eucBox a L, (h k y) ^ 2 :=
          setIntegral_nonneg ((show MeasurableSet (eucBox a L) from by
          have heq : eucBox a L = ⋂ i : Fin n, (fun y : Euc n => y i) ⁻¹' Icc (a i) (a i + L) := by
            ext y
            simp [eucBox]
          rw [heq]
          exact (isClosed_iInter fun i =>
            isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)).measurableSet)) fun _ _ =>
            sq_nonneg _
        linarith [hen k]
  have hmid_sum :
      ∑ α : Fin n → Fin (D' + 1), ∫ _u in subQ D' α, (avg D' (φ i) α - avg D' (φ j) α) ^ 2 ≤
        ε / 6 := by
    have hpt : ∀ α, (avg D' (φ i) α - avg D' (φ j) α) ^ 2 ≤ (2 * η) ^ 2 := by
      intro α
      have h1 : |avg D' (φ i) α - lim α| < η :=
        (dist_le_pi_dist (avg D' (φ i)) lim α).trans_lt (hK i hi)
      have h2 : |avg D' (φ j) α - lim α| < η :=
        (dist_le_pi_dist (avg D' (φ j)) lim α).trans_lt (hK j hj)
      have h3 : |avg D' (φ i) α - avg D' (φ j) α| ≤ 2 * η := by
        have := abs_add_le (avg D' (φ i) α - lim α) (lim α - avg D' (φ j) α)
        rw [sub_add_sub_cancel, abs_sub_comm (lim α)] at this
        linarith
      rw [← sq_abs (avg D' (φ i) α - avg D' (φ j) α)]
      nlinarith [abs_nonneg (avg D' (φ i) α - avg D' (φ j) α)]
    calc
      ∑ α, ∫ _u in subQ D' α, (avg D' (φ i) α - avg D' (φ j) α) ^ 2
          = ∑ α, δ' ^ n * (avg D' (φ i) α - avg D' (φ j) α) ^ 2 := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [setIntegral_const, volume_real_piCube (subA D' α) hδ'.le, smul_eq_mul]
      _ ≤ ∑ _α : Fin n → Fin (D' + 1), δ' ^ n * (2 * η) ^ 2 :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (hpt α) (pow_nonneg hδ'.le n)
      _ = ε / 6 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change cardD * (δ' ^ n * (2 * η) ^ 2) = ε / 6
        have hη2 : η ^ 2 = ε / (24 * cardD * δ' ^ n) := Real.sq_sqrt (by positivity)
        rw [mul_pow, hη2]
        have hdne : (δ' ^ n) ≠ 0 := (pow_pos hδ' n).ne'
        field_simp [hcard_pos.ne', hdne]
        ring
  have hcell_3 :
      ∑ α, ∫ u in subQ D' α, (g (φ i) u - g (φ j) u) ^ 2 ≤
        3 * (∑ α, ∫ u in subQ D' α, (g (φ i) u - avg D' (φ i) α) ^ 2) +
          3 * (∑ α, ∫ _u in subQ D' α, (avg D' (φ i) α - avg D' (φ j) α) ^ 2) +
          3 * (∑ α, ∫ u in subQ D' α, (g (φ j) u - avg D' (φ j) α) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    have hi1 : IntegrableOn (fun u => (g (φ i) u - avg D' (φ i) α) ^ 2) (subQ D' α) :=
      ((((hg_c (φ i)).mono (hsub_in D' α)).sub continuousOn_const).pow 2).integrableOn_compact
        (isCompact_piCube _ _)
    have hi2 : IntegrableOn (fun _u => (avg D' (φ i) α - avg D' (φ j) α) ^ 2) (subQ D' α) :=
      integrableOn_const (isCompact_piCube _ _).measure_lt_top.ne
    have hi3 : IntegrableOn (fun u => (g (φ j) u - avg D' (φ j) α) ^ 2) (subQ D' α) :=
      ((((hg_c (φ j)).mono (hsub_in D' α)).sub continuousOn_const).pow 2).integrableOn_compact
        (isCompact_piCube _ _)
    have hia2 := (integral_add (hi1.const_mul 3) (hi2.const_mul 3)).symm
    have hia1 := (integral_add ((hi1.const_mul 3).add (hi2.const_mul 3)) (hi3.const_mul 3)).symm
    dsimp only [Pi.add_apply] at hia1 hia2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, hia2, hia1]
    refine setIntegral_mono_on (hdiff_i.mono_set (hsub_in D' α))
      (((hi1.const_mul 3).add (hi2.const_mul 3)).add (hi3.const_mul 3))
      (measurableSet_piCube _ _) fun u _ => ?_
    nlinarith [sq_nonneg ((g (φ i) u - avg D' (φ i) α) - (avg D' (φ i) α - avg D' (φ j) α)),
      sq_nonneg ((g (φ i) u - avg D' (φ i) α) - (avg D' (φ j) α - g (φ j) u)),
      sq_nonneg ((avg D' (φ i) α - avg D' (φ j) α) - (avg D' (φ j) α - g (φ j) u))]
  have hpi := hpoinc_sum (φ i)
  have hpj := hpoinc_sum (φ j)
  linarith

/-- Global Rellich compactness for smooth functions on a compact smooth manifold with boundary
`(M, q)`: every sequence `f_k ∈ C^∞(M)` with `sobolevH1Inner n q f_k f_k ≤ B` has an
`L²(riemannianVolume n q)`-Cauchy subsequence. -/
lemma rellich_manifold_smooth {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    {q : TangentBilin n M} (hq : IsRiemannianMetric n q)
    (f : ℕ → smoothScalarSubmodule n M) {B : ℝ} (hB : 0 ≤ B)
    (hen : ∀ k : ℕ, sobolevH1Inner n q (f k).1 (f k).1 ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ i ≥ K, ∀ j ≥ K,
        ∫ x : M, ((f (φ i)).1 x - (f (φ j)).1 x) ^ 2 ∂(riemannianVolume n q) < ε := by
  have : IsFiniteMeasure (riemannianVolume n q) := isFiniteMeasure_riemannianVolume hq
  obtain ⟨N, ch, U, a, L, hch, hU, hunion, hL, hUbox, hboxT⟩ :=
    exists_chart_box_cover (n := n) (M := M)
  have hbox_ctrl : ∀ m : Fin N, ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (∀ g : smoothScalarSubmodule n M,
        ∫ x in U m, (g.1 x) ^ 2 ∂(riemannianVolume n q) ≤
          C₁ * ∫ y in eucBox (a m) (L m), (g.1 (((ch m).extend (𝓡∂ n)).symm y)) ^ 2) ∧
      (∀ g : smoothScalarSubmodule n M,
        (∫ y in eucBox (a m) (L m), (g.1 (((ch m).extend (𝓡∂ n)).symm y)) ^ 2) +
          (∫ y in eucBox (a m) (L m), ∑ i : Fin n,
            (fderivWithin ℝ (g.1 ∘ ((ch m).extend (𝓡∂ n)).symm) (eucBox (a m) (L m)) y
              (EuclideanSpace.single i 1)) ^ 2) ≤
          C₂ * sobolevH1Inner n q g.1 g.1) := by
    intro m
    let e := ch m
    have he : e ∈ atlas (EuclideanHalfSpace n) M := hch m
    let e' := e.extend (𝓡∂ n)
    let K := eucBox (a m) (L m)
    have hKc : IsCompact K := isCompact_eucBox (a m) (L m)
    have hKm : MeasurableSet K := measurableSet_eucBox (a m) (L m)
    have hpos_mat : ∀ y ∈ K, ∀ u : Fin n → ℝ, u ≠ 0 →
        0 < ∑ i, ∑ j, chartMetricMatrix n q e ((𝓡∂ n).symm y) i j * u i * u j := by
      intro y hy u hu
      have hz : (𝓡∂ n).symm y ∈ e.target := (hboxT m hy).2
      let v := ∑ i : Fin n, u i • chartTangentVec n e ((𝓡∂ n).symm y) i
      have hv_ne : v ≠ 0 := by
        intro h0
        obtain ⟨hdual, _⟩ := chartTangentVec_dual_and_span he hz
        refine hu (funext fun r => ?_)
        have := congr_arg (fun w => WithLp.ofLp (mfderiv (𝓡∂ n) (𝓡∂ n) e _ w) r) h0
        have hsum_r : WithLp.ofLp (∑ x : Fin n,
          u x • (EuclideanSpace.single x (1 : ℝ) : Euc n)) r = u r := by
          simp [EuclideanSpace.single, Pi.single_apply]
        let Le : TangentSpace (𝓡∂ n) (e.symm ((𝓡∂ n).symm y)) →L[ℝ] Euc n :=
          mfderiv (𝓡∂ n) (𝓡∂ n) e _
        have hv_eq : Le v = ∑ x : Fin n, u x • EuclideanSpace.single x 1 := by
          dsimp only [v]
          rw [map_sum Le]
          exact Finset.sum_congr rfl fun x _ =>
            (map_smul Le _ _).trans (congr_arg (u x • ·) (hdual x))
        have h0' : WithLp.ofLp (Le v) r = 0 := by rw [h0, map_zero]; rfl
        rwa [hv_eq, hsum_r] at h0'
      have heq : q _ v v =
          ∑ i, ∑ j, chartMetricMatrix n q e ((𝓡∂ n).symm y) i j * u i * u j := by
        simp only [v, map_sum, map_smul, sum_apply,
          smul_apply, smul_eq_mul, chartMetricMatrix]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      exact heq ▸ (hq.1 _).2 v hv_ne
    obtain ⟨c₁, c₂, hc₁, hc₁₂, hdet_bd, hcom_bd⟩ := compact_cometric_bounds hKc
      ((continuousOn_chartMetricMatrix hq he).mono (hboxT m))
      (fun y _ => Matrix.ext fun i j => (hq.1 _).1 _ _) hpos_mat
    have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
    have hchart_int : ∀ (F : M → ℝ) (s : Set M),
        Continuous F → (∀ x, 0 ≤ F x) → MeasurableSet s → s ⊆ e.source →
        ∫ x in s, F x ∂(riemannianVolume n q) =
          ∫ y in e' '' s, F (e'.symm y) *
            Real.sqrt (chartMetricMatrix n q e ((𝓡∂ n).symm y)).det := by
      intro F s hFc hFnn hs hse
      have hrestr : (riemannianVolume n q).restrict s = (chartVolume n q e).restrict s :=
        Measure.ext fun u hu => by
          rw [Measure.restrict_apply hu, Measure.restrict_apply hu]
          exact riemannianVolume_eq_chart hq he (hu.inter hs) (Set.inter_subset_right.trans hse)
      rw [hrestr, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hFnn)
        hFc.aestronglyMeasurable]
      let T : Set (Euc n) := e'.target
      have hT : MeasurableSet T := measurableSet_extend_target e
      let ρ : Euc n → ℝ≥0∞ := fun y =>
        ENNReal.ofReal (Real.sqrt (chartMetricMatrix n q e ((𝓡∂ n).symm y)).det)
      let ν : Measure (Euc n) := (volume.restrict T).withDensity ρ
      have haem : AEMeasurable e'.symm ν :=
        aemeasurable_extend_symm ν (by rw [withDensity_apply _ hT.compl,
          Measure.restrict_restrict hT.compl, Set.compl_inter_self, Measure.restrict_empty,
          lintegral_zero_measure])
      have hFn_m : Measurable (fun x => ENNReal.ofReal (F x)) := hFc.measurable.ennreal_ofReal
      rw [← lintegral_indicator hs]
      change (∫⁻ x, s.indicator (fun u => ENNReal.ofReal (F u)) x ∂(ν.map e'.symm)).toReal = _
      rw [lintegral_map' (hFn_m.indicator hs).aemeasurable haem]
      have hwd := lintegral_withDensity_eq_lintegral_mul₀ (μ := volume.restrict T)
        (((continuousOn_chartDensity hq he).aemeasurable hT).ennreal_ofReal)
        (g := fun y => s.indicator (fun x => ENNReal.ofReal (F x)) (e'.symm y))
        ((hFn_m.indicator hs).comp_aemeasurable
          (aemeasurable_extend_symm (volume.restrict T)
            (by rw [Measure.restrict_apply hT.compl, Set.compl_inter_self, measure_empty])))
      rw [hwd]
      have hpre : e'.symm ⁻¹' s ∩ T = e' '' s := by
        ext y
        constructor
        · rintro ⟨hys, hyT⟩
          exact ⟨e'.symm y, hys, e'.right_inv hyT⟩
        · rintro ⟨x, hxs, rfl⟩
          have hx' : x ∈ e'.source := by
            simpa [e'] using hse hxs
          exact ⟨by simpa [e'.left_inv hx'] using hxs, e'.map_source hx'⟩
      have himg_m : MeasurableSet (e' '' s) := by
        rw [← hpre]
        have hcs : ContinuousOn e'.symm T :=
          e.continuousOn_symm.comp (𝓡∂ n).continuous_symm.continuousOn fun y hy => hy.2
        have hm := (continuousOn_iff_continuous_domRestrict.mp hcs).measurable hs
        convert (MeasurableEmbedding.subtype_coe hT).measurableSet_image.mpr hm using 1
        ext y
        simp [and_comm]
      have hind : ∀ y ∈ T,
          ρ y * s.indicator (fun u => ENNReal.ofReal (F u)) (e'.symm y) =
            (e' '' s).indicator (fun w => ENNReal.ofReal
              (F (e'.symm w) *
                Real.sqrt (chartMetricMatrix n q e ((𝓡∂ n).symm w)).det)) y := by
        intro y hyT
        by_cases hys : e'.symm y ∈ s
        · have hm : y ∈ e' '' s := hpre ▸ ⟨hys, hyT⟩
          simp only [ρ, Set.indicator_of_mem hys, Set.indicator_of_mem hm]
          rw [mul_comm, ENNReal.ofReal_mul (hFnn _)]
        · have hnm : y ∉ e' '' s := fun hm => hys (hpre.symm ▸ hm).1
          simp [Set.indicator_of_notMem hys, Set.indicator_of_notMem hnm]
      have hsc : ∫⁻ a in T, (ρ * fun y => s.indicator (fun x =>
        ENNReal.ofReal (F x)) (e'.symm y)) a =
          ∫⁻ a in T, (e' '' s).indicator (fun w =>
            ENNReal.ofReal (F (e'.symm w) *
              Real.sqrt (chartMetricMatrix n q e ((𝓡∂ n).symm w)).det)) a :=
        setLIntegral_congr_fun hT fun y hy => by
          change ρ y * s.indicator (fun x => ENNReal.ofReal (F x)) (e'.symm y) = _
          exact (hind y hy).trans (by
            by_cases hys : y ∈ e' '' s
            · simp only [Set.indicator_of_mem hys, ENNReal.ofReal_mul (hFnn _)]
            · simp only [Set.indicator_of_notMem hys])
      rw [hsc, lintegral_indicator himg_m,
        Measure.restrict_restrict himg_m,
        Set.inter_eq_left.mpr (by rw [← hpre]; exact Set.inter_subset_right)]
      have hprod_c : ContinuousOn (fun w => F (e'.symm w) *
          Real.sqrt (chartMetricMatrix n q e ((𝓡∂ n).symm w)).det) T :=
        (hFc.comp_continuousOn (e.continuousOn_symm.comp (𝓡∂ n).continuous_symm.continuousOn
          fun y hy => hy.2)).mul (continuousOn_chartDensity hq he)
      rw [← integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun w => mul_nonneg (hFnn _) (Real.sqrt_nonneg _))
        ((hprod_c.mono (by rw [← hpre]; exact Set.inter_subset_right)).aestronglyMeasurable himg_m)]
    let C₂ : ℝ := max (c₁⁻¹) ((c₁ * c₁)⁻¹)
    refine ⟨c₂, C₂, hc₂, lt_of_lt_of_le (inv_pos.mpr hc₁) (le_max_left _ _),
      fun g => ?_, fun g => ?_⟩
    · have hgc : Continuous (fun x => (g.1 x) ^ 2) := g.2.continuous.pow 2
      rw [hchart_int _ (U m) hgc (fun _ => sq_nonneg _) (hU m).1.measurableSet (hU m).2]
      have hgs_c : ContinuousOn (fun y => (g.1 (e'.symm y)) ^ 2) K :=
        ((contDiffOn_comp_extend_symm he g).continuousOn.mono (hboxT m)).pow 2
      have hgd_c : ContinuousOn (fun y => (g.1 (e'.symm y)) ^ 2 *
          Real.sqrt (chartMetricMatrix n q e ((𝓡∂ n).symm y)).det) K :=
        hgs_c.mul ((continuousOn_chartDensity hq he).mono (hboxT m))
      calc
        ∫ y in e' '' U m, (g.1 (e'.symm y)) ^ 2 *
            Real.sqrt (chartMetricMatrix n q e ((𝓡∂ n).symm y)).det
            ≤ ∫ y in K, (g.1 (e'.symm y)) ^ 2 *
                Real.sqrt (chartMetricMatrix n q e ((𝓡∂ n).symm y)).det :=
          setIntegral_mono_set (hgd_c.integrableOn_compact hKc)
            (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
            (hUbox m).eventuallyLE
        _ ≤ ∫ y in K, c₂ * (g.1 (e'.symm y)) ^ 2 :=
          setIntegral_mono_on (hgd_c.integrableOn_compact hKc)
            ((hgs_c.integrableOn_compact hKc).const_mul c₂) hKm fun y hy => by
              rw [mul_comm c₂]
              exact mul_le_mul_of_nonneg_left (hdet_bd y hy).2 (sq_nonneg _)
        _ = c₂ * ∫ y in K, (g.1 (e'.symm y)) ^ 2 := integral_const_mul _ _
    · let sK : Set M := e'.symm '' K
      have hsK_cpt : IsCompact sK :=
        hKc.image_of_continuousOn ((e.continuousOn_symm.comp (𝓡∂ n).continuous_symm.continuousOn
          fun y hy => hy.2).mono (hboxT m))
      have hsK_m : MeasurableSet sK := hsK_cpt.isClosed.measurableSet
      have hsK_sub : sK ⊆ e.source := by
        rintro _ ⟨y, hy, rfl⟩
        have hsrc : e'.source = e.source := by simp [e']
        exact hsrc ▸ e'.map_target (hboxT m hy)
      have hsK_img : e' '' sK = K := by
        ext y
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          rwa [e'.right_inv (hboxT m hw)]
        · intro hy
          exact ⟨e'.symm y, ⟨y, hy, rfl⟩, e'.right_inv (hboxT m hy)⟩
      have hl2_part : ∫ y in K, (g.1 (e'.symm y)) ^ 2 ≤
          C₂ * ∫ x : M, (g.1 x) ^ 2 ∂(riemannianVolume n q) := by
        have hgc : Continuous (fun x => (g.1 x) ^ 2) := g.2.continuous.pow 2
        have h1 : ∫ x in sK, (g.1 x) ^ 2 ∂(riemannianVolume n q) ≤
            ∫ x : M, (g.1 x) ^ 2 ∂(riemannianVolume n q) :=
          setIntegral_le_integral
            (hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (ae_of_all _ fun _ => sq_nonneg _)
        rw [hchart_int _ sK hgc (fun _ => sq_nonneg _) hsK_m hsK_sub, hsK_img] at h1
        have hgs_c : ContinuousOn (fun y => (g.1 (e'.symm y)) ^ 2) K :=
          ((contDiffOn_comp_extend_symm he g).continuousOn.mono (hboxT m)).pow 2
        have hgd_c : ContinuousOn (fun y => (g.1 (e'.symm y)) ^ 2 *
            Real.sqrt (chartMetricMatrix n q e ((𝓡∂ n).symm y)).det) K :=
          hgs_c.mul ((continuousOn_chartDensity hq he).mono (hboxT m))
        have h2 : c₁ * ∫ y in K, (g.1 (e'.symm y)) ^ 2 ≤
            ∫ y in K, (g.1 (e'.symm y)) ^ 2 *
              Real.sqrt (chartMetricMatrix n q e ((𝓡∂ n).symm y)).det := by
          rw [← integral_const_mul]
          exact setIntegral_mono_on ((hgs_c.integrableOn_compact hKc).const_mul c₁)
            (hgd_c.integrableOn_compact hKc) hKm fun y hy => by
              rw [mul_comm c₁]
              exact mul_le_mul_of_nonneg_left (hdet_bd y hy).1 (sq_nonneg _)
        have h3 : ∫ y in K, (g.1 (e'.symm y)) ^ 2 ≤
            c₁⁻¹ * ∫ x : M, (g.1 x) ^ 2 ∂(riemannianVolume n q) := by
          rw [← inv_mul_le_iff₀ (inv_pos.mpr hc₁), inv_inv]
          exact h2.trans h1
        exact h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (integral_nonneg fun _ => sq_nonneg _))
      have hgrad_part : ∫ y in K, ∑ i : Fin n,
          (fderivWithin ℝ (g.1 ∘ e'.symm) K y (EuclideanSpace.single i 1)) ^ 2 ≤
          C₂ * dirichletEnergy n q g.1 g.1 := by
        let Efun : M → ℝ := fun x =>
          cometric (q x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) g.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) g.1 x)
        have hEc : Continuous Efun := continuous_cometric_smooth hq g g
        have hEnn : ∀ x, 0 ≤ Efun x := fun x => cometric_nonneg_of_euc (hq.1 x) _
        have h1 : ∫ x in sK, Efun x ∂(riemannianVolume n q) ≤ dirichletEnergy n q g.1 g.1 :=
          setIntegral_le_integral
            (hEc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (ae_of_all _ hEnn)
        rw [hchart_int Efun sK hEc hEnn hsK_m hsK_sub, hsK_img] at h1
        have hK_ud : UniqueDiffOn ℝ K := by
          have hconv : Convex ℝ K := fun x hx y hy s t hs ht hst i => by
            have hx1 : a m i ≤ x i := (hx i).1
            have hx2 : x i ≤ a m i + L m := (hx i).2
            have hy1 : a m i ≤ y i := (hy i).1
            have hy2 : y i ≤ a m i + L m := (hy i).2
            have hlo : a m i = s * a m i + t * a m i := by rw [← add_mul, hst, one_mul]
            have hhi : a m i + L m = s * (a m i + L m) + t * (a m i + L m) := by rw [← add_mul, hst,
              one_mul]
            exact ⟨by
              change a m i ≤ s * x i + t * y i
              linarith [mul_le_mul_of_nonneg_left hx1 hs, mul_le_mul_of_nonneg_left hy1 ht],
              by change s * x i + t * y i ≤ a m i + L m; linarith [mul_le_mul_of_nonneg_left hx2 hs,
                mul_le_mul_of_nonneg_left hy2 ht]⟩
          have hne : (interior K).Nonempty := by
            have ho : IsOpen {y : Euc n | ∀ i : Fin n, y i ∈ Ioo (a m i) (a m i + L m)} := by
              have : {y : Euc n | ∀ i : Fin n, y i ∈ Ioo (a m i) (a m i + L m)} =
                  ⋂ i : Fin n, (fun y : Euc n => y i) ⁻¹' Ioo (a m i) (a m i + L m) := by
                ext y; simp
              rw [this]
              exact isOpen_iInter_of_finite fun i =>
                isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
            exact ⟨WithLp.toLp 2 (fun i => a m i + L m / 2),
              mem_interior.mpr ⟨{y : Euc n | ∀ i : Fin n, y i ∈ Ioo (a m i) (a m i + L m)},
                fun y hy i => Ioo_subset_Icc_self (hy i), ho,
                fun i => ⟨by change a m i < a m i + L m / 2; linarith [hL m],
                  by change a m i + L m / 2 < a m i + L m; linarith [hL m]⟩⟩⟩
          exact uniqueDiffOn_convex hconv hne
        have hcd_T : ContDiffOn ℝ 1 (g.1 ∘ e'.symm) e'.target :=
          (contDiffOn_comp_extend_symm he g).of_le (by simp)
        have hfd_eq : ∀ y ∈ K, fderivWithin ℝ (g.1 ∘ e'.symm) K y =
            fderivWithin ℝ (g.1 ∘ e'.symm) (Set.range (𝓡∂ n)) y := by
          intro y hy
          have hyT : y ∈ e'.target := hboxT m hy
          have hT_nhds : e'.target ∈ 𝓝[Set.range (𝓡∂ n)] y :=
            mem_nhdsWithin.mpr ⟨(𝓡∂ n).symm ⁻¹' e.target,
              e.open_target.preimage (𝓡∂ n).continuous_symm, hyT.2,
              fun w ⟨hw1, hw2⟩ => ⟨by rwa [halfSpace_range] at hw2, hw1⟩⟩
          have hfd_r : HasFDerivWithinAt (g.1 ∘ e'.symm)
              (fderivWithin ℝ (g.1 ∘ e'.symm) e'.target y) (Set.range (𝓡∂ n)) y :=
            (hcd_T.differentiableOn
              (by simp) y hyT).hasFDerivWithinAt.mono_of_mem_nhdsWithin hT_nhds
          have h1' := (hfd_r.mono fun w hw => by
            rw [halfSpace_range]; exact (hboxT m hw).1).fderivWithin (hK_ud y hy)
          have h2' := hfd_r.fderivWithin
            (halfSpace_uniqueDiffOn y (by rw [halfSpace_range]; exact hyT.1))
          exact h1'.trans h2'.symm
        have hgs_i : IntegrableOn (fun y => ∑ i : Fin n,
            (fderivWithin ℝ (g.1 ∘ e'.symm) K y (EuclideanSpace.single i 1)) ^ 2) K :=
          (continuousOn_finsetSum _ fun i _ =>
            (((ContinuousLinearMap.apply ℝ ℝ
              (EuclideanSpace.single i 1)).continuous.comp_continuousOn
              ((hcd_T.mono (hboxT m)).continuousOn_fderivWithin hK_ud le_rfl)).pow
                2)).integrableOn_compact hKc
        have hEd_i : IntegrableOn (fun y => Efun (e'.symm y) *
            Real.sqrt (chartMetricMatrix n q e ((𝓡∂ n).symm y)).det) K :=
          ((hEc.comp_continuousOn ((e.continuousOn_symm.comp (𝓡∂ n).continuous_symm.continuousOn
            fun y hy => hy.2).mono (hboxT m))).mul
            ((continuousOn_chartDensity hq he).mono (hboxT m))).integrableOn_compact hKc
        have h2 : (c₁ * c₁) * ∫ y in K, ∑ i : Fin n,
            (fderivWithin ℝ (g.1 ∘ e'.symm) K y (EuclideanSpace.single i 1)) ^ 2 ≤
            ∫ y in K, Efun (e'.symm y) *
              Real.sqrt (chartMetricMatrix n q e ((𝓡∂ n).symm y)).det := by
          rw [← integral_const_mul]
          refine setIntegral_mono_on (hgs_i.const_mul _) hEd_i hKm fun y hy => ?_
          dsimp only [Efun]
          rw [chart_cometric_formula hq he g g (hboxT m hy)]
          have hcb := (hcom_bd y hy (fun i =>
            fderivWithin ℝ (g.1 ∘ e'.symm) (Set.range (𝓡∂ n)) y (EuclideanSpace.single i 1))).1
          have hdb := (hdet_bd y hy).1
          have hsum_eq : ∑ i : Fin n,
              (fderivWithin ℝ (g.1 ∘ e'.symm) K y (EuclideanSpace.single i 1)) ^ 2 =
            ∑ i : Fin n,
              (fderivWithin ℝ (g.1 ∘ e'.symm) (Set.range (𝓡∂ n)) y
                (EuclideanSpace.single i 1)) ^ 2 :=
            Finset.sum_congr rfl fun i _ => by rw [hfd_eq y hy]
          rw [hsum_eq, mul_assoc, mul_comm c₁]
          exact mul_le_mul hcb hdb hc₁.le
            ((mul_nonneg hc₁.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hcb)
        have hc11 : 0 < c₁ * c₁ := mul_pos hc₁ hc₁
        have h3 : ∫ y in K, ∑ i : Fin n,
            (fderivWithin ℝ (g.1 ∘ e'.symm) K y (EuclideanSpace.single i 1)) ^ 2 ≤
            (c₁ * c₁)⁻¹ * dirichletEnergy n q g.1 g.1 := by
          rw [← inv_mul_le_iff₀ (inv_pos.mpr hc11), inv_inv]
          exact h2.trans h1
        exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (integral_nonneg hEnn))
      have hsq_eq : (∫ x : M, (g.1 x) ^ 2 ∂(riemannianVolume n q)) =
          ∫ x : M, g.1 x * g.1 x ∂(riemannianVolume n q) := by simp_rw [sq]
      have hse : sobolevH1Inner n q g.1 g.1 = (∫ x : M, (g.1 x) ^ 2 ∂(riemannianVolume n q)) +
          dirichletEnergy n q g.1 g.1 := by unfold sobolevH1Inner; rw [hsq_eq]
      rw [hse, mul_add]
      exact add_le_add hl2_part hgrad_part
  choose C₁ C₂ hC₁ hC₂ hl2_le hh1_le using hbox_ctrl
  have hiter : ∀ r : ℕ, r ≤ N →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : Fin N, m.1 < r →
        ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ i ≥ K, ∀ j ≥ K,
          ∫ y in eucBox (a m) (L m),
            ((f (φ i)).1 (((ch m).extend (𝓡∂ n)).symm y) -
              (f (φ j)).1 (((ch m).extend (𝓡∂ n)).symm y)) ^ 2 < ε := by
    intro r
    induction r with
    | zero => exact fun _ => ⟨id, strictMono_id, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
    | succ r ih =>
      intro hr
      obtain ⟨φ, hφ, hprev⟩ := ih (Nat.le_of_succ_le hr)
      let m₀ : Fin N := ⟨r, hr⟩
      have hrel := rellich_eucBox (a m₀) (hL m₀)
        (fun k => (f (φ k)).1 ∘ ((ch m₀).extend (𝓡∂ n)).symm)
        (C₂ m₀ * B) (mul_nonneg (hC₂ m₀).le hB)
        (fun k => ((contDiffOn_comp_extend_symm (hch m₀) (f (φ k))).of_le (by simp)).mono
          (hboxT m₀))
        (fun k => (hh1_le m₀ (f (φ k))).trans
          (mul_le_mul_of_nonneg_left (hen (φ k)) (hC₂ m₀).le))
      obtain ⟨χ, hχ, hnew⟩ := hrel
      refine ⟨φ ∘ χ, hφ.comp hχ, fun m hm ε hε => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · obtain ⟨K, hK⟩ := hprev m hlt ε hε
        exact ⟨K, fun i hi j hj => hK (χ i) (hi.trans (hχ.id_le i)) (χ j) (hj.trans (hχ.id_le j))⟩
      · have hm_eq : m = m₀ := Fin.ext heq
        subst hm_eq
        exact hnew ε hε
  obtain ⟨φ, hφ, hall⟩ := hiter N le_rfl
  refine ⟨φ, hφ, fun ε hε => ?_⟩
  let S_C : ℝ := (∑ m : Fin N, C₁ m) + 1
  have hSC_pos : 0 < S_C := by
    have : 0 ≤ ∑ m : Fin N, C₁ m := Finset.sum_nonneg fun m _ => (hC₁ m).le
    dsimp [S_C]; linarith
  have hKm : ∀ m : Fin N, ∃ K : ℕ, ∀ i ≥ K, ∀ j ≥ K,
      ∫ y in eucBox (a m) (L m),
        ((f (φ i)).1 (((ch m).extend (𝓡∂ n)).symm y) -
          (f (φ j)).1 (((ch m).extend (𝓡∂ n)).symm y)) ^ 2 < ε / S_C :=
    fun m => hall m m.2 (ε / S_C) (div_pos hε hSC_pos)
  choose Km hKm_spec using hKm
  let K : ℕ := Finset.univ.sup Km
  refine ⟨K, fun i hi j hj => ?_⟩
  let gij : smoothScalarSubmodule n M := f (φ i) - f (φ j)
  have hpart : ∫ x : M, (gij.1 x) ^ 2 ∂(riemannianVolume n q) ≤
      ∑ m : Fin N, ∫ x in U m, (gij.1 x) ^ 2 ∂(riemannianVolume n q) := by
    let V : Fin N → Set M := fun m =>
      U m \ ⋃ l ∈ Finset.univ.filter (fun l : Fin N => l < m), U l
    have hVm : ∀ m : Fin N, MeasurableSet (V m) := fun m =>
      (hU m).1.measurableSet.diff
        (Finset.measurableSet_biUnion _ fun l _ => (hU l).1.measurableSet)
    have hVd : Pairwise (fun m₁ m₂ : Fin N => Disjoint (V m₁) (V m₂)) := fun m₁ m₂ hne =>
      Set.disjoint_left.mpr fun x h1 h2 => by
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact h2.2 (Set.mem_iUnion₂.mpr ⟨m₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
            h1.1⟩)
        · exact h1.2 (Set.mem_iUnion₂.mpr ⟨m₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
            h2.1⟩)
    have hVu : (⋃ m ∈ (Finset.univ : Finset (Fin N)), V m) = Set.univ := by
      ext x
      simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_univ, iff_true, Set.mem_iUnion]
      obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp (hunion ▸ Set.mem_univ x)
      classical
      let S : Finset (Fin N) := Finset.univ.filter (fun m => x ∈ U m)
      have hSne : S.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₀⟩⟩
      refine ⟨S.min' hSne, (Finset.mem_filter.mp (S.min'_mem hSne)).2, fun hm => ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rcases hm with ⟨l, hlt, hlx⟩
      exact not_lt_of_ge (S.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlx⟩)) hlt
    have hgi : Integrable (fun x : M => (gij.1 x) ^ 2) (riemannianVolume n q) :=
      (gij.2.continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← setIntegral_univ, ← hVu, integral_biUnion_finset Finset.univ (fun m _ => hVm m)
      (fun m₁ _ m₂ _ hne => hVd hne) (fun m _ => hgi.integrableOn)]
    exact Finset.sum_le_sum fun m _ =>
      setIntegral_mono_set hgi.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
        (Set.sdiff_subset (s := U m)).eventuallyLE
  calc
    ∫ x : M, ((f (φ i)).1 x - (f (φ j)).1 x) ^ 2 ∂(riemannianVolume n q)
        ≤ ∑ m : Fin N, ∫ x in U m, (gij.1 x) ^ 2 ∂(riemannianVolume n q) := hpart
    _ ≤ ∑ m : Fin N, C₁ m * (ε / S_C) := by
      refine Finset.sum_le_sum fun m _ => (hl2_le m gij).trans
        (mul_le_mul_of_nonneg_left
          (hKm_spec m i ((Finset.le_sup (Finset.mem_univ m)).trans hi)
            j ((Finset.le_sup (Finset.mem_univ m)).trans hj)).le (hC₁ m).le)
    _ = (∑ m : Fin N, C₁ m) * (ε / S_C) := (Finset.sum_mul _ _ _).symm
    _ < S_C * (ε / S_C) := mul_lt_mul_of_pos_right (by dsimp [S_C]; linarith) (div_pos hε hSC_pos)
    _ = ε := mul_div_cancel₀ ε hSC_pos.ne'

/-! ### Continuous bilinear extension and Poincaré–Rellich coercivity on `W = Zᗮ` -/

/-- Unique continuous bilinear extension from a dense linear image `ι : S →ₗ[ℝ] H1`. -/
lemma extend_bilin_of_dense {S H1 : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup H1] [NormedSpace ℝ H1] [CompleteSpace H1]
    {ι : S →ₗ[ℝ] H1} (hdense : DenseRange ι)
    (b : S →ₗ[ℝ] S →ₗ[ℝ] ℝ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hbd : ∀ f₁ f₂ : S, |b f₁ f₂| ≤ M₀ * ‖ι f₁‖ * ‖ι f₂‖) :
    ∃ E : H1 →L[ℝ] H1 →L[ℝ] ℝ,
      ‖E‖ ≤ M₀ ∧ ∀ f₁ f₂ : S, E (ι f₁) (ι f₂) = b f₁ f₂ := by
  let R : Submodule ℝ H1 := LinearMap.range ι
  have hR_dense : Dense (R : Set H1) := hdense
  have hiso : IsUniformInducing (R.subtypeL : R → H1) := isometry_subtype_coe.isUniformInducing
  have hd_sub : DenseRange (R.subtypeL : R → H1) := by simpa using hR_dense
  have hrow : ∀ f₁ : S, ∃ ℓ : H1 →L[ℝ] ℝ,
      ‖ℓ‖ ≤ M₀ * ‖ι f₁‖ ∧ ∀ f₂ : S, ℓ (ι f₂) = b f₁ f₂ := by
    intro f₁
    have hker : ∀ f₂ f₂' : S, ι f₂ = ι f₂' → b f₁ f₂ = b f₁ f₂' := by
      intro f₂ f₂' heq
      have h0 : |b f₁ (f₂ - f₂')| ≤ 0 := by
        have := hbd f₁ (f₂ - f₂')
        simpa [map_sub, heq] using this
      have habs : b f₁ (f₂ - f₂') = 0 := abs_nonpos_iff.mp h0
      rw [map_sub] at habs
      exact sub_eq_zero.mp habs
    let ℓ₀_lin : R →ₗ[ℝ] ℝ :=
      { toFun := fun y => b f₁ (Classical.choose y.2)
        map_add' := fun y₁ y₂ => by
          have h1 := Classical.choose_spec y₁.2
          have h2 := Classical.choose_spec y₂.2
          have h12 := Classical.choose_spec (y₁ + y₂).2
          rw [hker _ (Classical.choose y₁.2 + Classical.choose y₂.2)
            (by rw [map_add, h1, h2]; exact h12), map_add]
        map_smul' := fun c y => by
          have hy := Classical.choose_spec y.2
          have hcy := Classical.choose_spec (c • y).2
          rw [RingHom.id_apply, smul_eq_mul,
            hker _ (c • Classical.choose y.2) (by rw [map_smul, hy]; exact hcy),
            map_smul, smul_eq_mul] }
    let ℓ₀ : R →L[ℝ] ℝ := ℓ₀_lin.mkContinuous (M₀ * ‖ι f₁‖) fun y => by
      have hy := Classical.choose_spec y.2
      have hb := hbd f₁ (Classical.choose y.2)
      rw [hy] at hb
      simpa [ℓ₀_lin, Real.norm_eq_abs] using hb
    have hℓ₀_norm : ‖ℓ₀‖ ≤ M₀ * ‖ι f₁‖ :=
      LinearMap.mkContinuous_norm_le ℓ₀_lin (mul_nonneg hM₀ (norm_nonneg _)) _
    let ℓ : H1 →L[ℝ] ℝ := ℓ₀.extend (R.subtypeL : R →L[ℝ] H1)
    have hℓ_eq : ∀ f₂ : S, ℓ (ι f₂) = b f₁ f₂ := fun f₂ => by
      let y : R := ⟨ι f₂, f₂, rfl⟩
      have h1 : ℓ (R.subtypeL y) = ℓ₀ y := ℓ₀.extend_eq hd_sub hiso y
      exact h1.trans (hker _ f₂ (Classical.choose_spec y.2))
    have hℓ_norm : ‖ℓ‖ ≤ M₀ * ‖ι f₁‖ := by
      refine ContinuousLinearMap.opNorm_le_bound ℓ (mul_nonneg hM₀ (norm_nonneg _)) fun x => ?_
      have hcl : ∀ y : R, ‖ℓ (R.subtypeL y)‖ ≤ (M₀ * ‖ι f₁‖) * ‖(y : H1)‖ := fun y => by
        rw [ℓ₀.extend_eq hd_sub hiso y]
        exact (ℓ₀.le_opNorm y).trans (mul_le_mul_of_nonneg_right hℓ₀_norm (norm_nonneg _))
      exact (isClosed_le (continuous_norm.comp ℓ.continuous)
        (continuous_const.mul continuous_norm)).closure_subset_iff.mpr
        (by rintro _ ⟨f₂, rfl⟩; exact hcl ⟨ι f₂, f₂, rfl⟩) (hdense x)
    exact ⟨ℓ, hℓ_norm, hℓ_eq⟩
  choose row hrow_norm hrow_eq using hrow
  have hrow_ext : ∀ {ℓ₁ ℓ₂ : H1 →L[ℝ] ℝ}, (∀ f₂ : S, ℓ₁ (ι f₂) = ℓ₂ (ι f₂)) → ℓ₁ = ℓ₂ := by
    intro ℓ₁ ℓ₂ heq
    ext x
    exact isClosed_eq ℓ₁.continuous ℓ₂.continuous |>.closure_subset_iff.mpr
      (by rintro _ ⟨f₂, rfl⟩; exact heq f₂) (hdense x)
  have hrow_add : ∀ f₁ g₁ : S, row (f₁ + g₁) = row f₁ + row g₁ := fun f₁ g₁ =>
    hrow_ext fun f₂ => by simp [hrow_eq]
  have hrow_smul : ∀ (c : ℝ) (f₁ : S), row (c • f₁) = c • row f₁ := fun c f₁ =>
    hrow_ext fun f₂ => by simp [hrow_eq]
  have hrow_ker : ∀ f₁ g₁ : S, ι f₁ = ι g₁ → row f₁ = row g₁ := fun f₁ g₁ heq => by
    have hsub : row (f₁ - g₁) = row f₁ - row g₁ := by
      rw [sub_eq_add_neg, hrow_add, show (-g₁ : S) = (-1 : ℝ) • g₁ by simp,
        hrow_smul, show (-1 : ℝ) • row g₁ = -row g₁ from neg_one_smul ℝ (row g₁), ← sub_eq_add_neg]
    have h0 : ‖row (f₁ - g₁)‖ ≤ 0 := by
      have := hrow_norm (f₁ - g₁)
      simpa [map_sub, heq] using this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (hsub ▸ h0))
  let E₀_lin : R →ₗ[ℝ] H1 →L[ℝ] ℝ :=
    { toFun := fun y => row (Classical.choose y.2)
      map_add' := fun y₁ y₂ => by
        rw [hrow_ker _ (Classical.choose y₁.2 + Classical.choose y₂.2)
          (by rw [map_add, Classical.choose_spec y₁.2, Classical.choose_spec y₂.2]
              exact Classical.choose_spec (y₁ + y₂).2), hrow_add]
      map_smul' := fun c y => by
        rw [RingHom.id_apply, hrow_ker _ (c • Classical.choose y.2)
          (by rw [map_smul, Classical.choose_spec y.2]; exact Classical.choose_spec (c • y).2),
          hrow_smul] }
  let E₀ : R →L[ℝ] H1 →L[ℝ] ℝ := E₀_lin.mkContinuous M₀ fun y => by
    have hy := Classical.choose_spec y.2
    have hb := hrow_norm (Classical.choose y.2)
    rwa [hy] at hb
  have hE₀_norm : ‖E₀‖ ≤ M₀ := LinearMap.mkContinuous_norm_le E₀_lin hM₀ _
  let E : H1 →L[ℝ] H1 →L[ℝ] ℝ := E₀.extend (R.subtypeL : R →L[ℝ] H1)
  have hE_apply : ∀ f₁ : S, E (ι f₁) = row f₁ := fun f₁ => by
    let y : R := ⟨ι f₁, f₁, rfl⟩
    exact (E₀.extend_eq hd_sub hiso y).trans (hrow_ker _ f₁ (Classical.choose_spec y.2))
  refine ⟨E, ?_, fun f₁ f₂ => by rw [hE_apply f₁, hrow_eq]⟩
  refine ContinuousLinearMap.opNorm_le_bound E hM₀ fun x => ?_
  exact (isClosed_le (continuous_norm.comp E.continuous)
    (continuous_const.mul continuous_norm)).closure_subset_iff.mpr
    (by rintro _ ⟨f₁, rfl⟩; simpa [hE_apply f₁] using hrow_norm f₁) (hdense x)

lemma eq_bilin_of_dense {S H1 : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup H1] [NormedSpace ℝ H1]
    {ι : S →ₗ[ℝ] H1} (hdense : DenseRange ι) {E₁ E₂ : H1 →L[ℝ] H1 →L[ℝ] ℝ}
    (heq : ∀ f₁ f₂ : S, E₁ (ι f₁) (ι f₂) = E₂ (ι f₁) (ι f₂)) : E₁ = E₂ := by
  ext x₁ x₂
  have h1 : ∀ f₁ : S, E₁ (ι f₁) x₂ = E₂ (ι f₁) x₂ := fun f₁ =>
    isClosed_eq (E₁ (ι f₁)).continuous (E₂ (ι f₁)).continuous |>.closure_subset_iff.mpr
      (by rintro _ ⟨f₂, rfl⟩; exact heq f₁ f₂) (hdense x₂)
  exact (isClosed_eq ((ContinuousLinearMap.apply ℝ ℝ x₂).continuous.comp E₁.continuous)
    ((ContinuousLinearMap.apply ℝ ℝ x₂).continuous.comp E₂.continuous)).closure_subset_iff.mpr
    (by rintro _ ⟨f₁, rfl⟩; exact h1 f₁) (hdense x₁)

lemma dirichletEnergy_bilin {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    {q : TangentBilin n M} (hq : IsRiemannianMetric n q) :
    ∃ b : smoothScalarSubmodule n M →ₗ[ℝ] smoothScalarSubmodule n M →ₗ[ℝ] ℝ,
      (∀ f₁ f₂, b f₁ f₂ = dirichletEnergy n q f₁.1 f₂.1) ∧
      (∀ f₁ f₂, b f₁ f₂ = b f₂ f₁) ∧
      (∀ f, 0 ≤ b f f) ∧
      (∀ f₁ f₂, |b f₁ f₂| ≤ Real.sqrt (b f₁ f₁) * Real.sqrt (b f₂ f₂)) := by
  have : IsFiniteMeasure (riemannianVolume n q) := isFiniteMeasure_riemannianVolume hq
  let df (f : smoothScalarSubmodule n M) (x : M) : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ :=
    mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x
  have hmd_add : ∀ (f g : smoothScalarSubmodule n M) (x : M),
      df (f + g) x = df f x + df g x := fun f g x =>
    mfderiv_add_scalar (f.2.mdifferentiable (by simp) x) (g.2.mdifferentiable (by simp) x)
  have hmd_smul : ∀ (c : ℝ) (f : smoothScalarSubmodule n M) (x : M),
      df (c • f) x = c • df f x := fun c f x =>
    mfderiv_smul_scalar c (f.2.mdifferentiable (by simp) x)
  have hcom_lin_r : ∀ (x : M) (α β₁ β₂ : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ) (c : ℝ),
      cometric (q x) α (β₁ + β₂) = cometric (q x) α β₁ + cometric (q x) α β₂ ∧
        cometric (q x) α (c • β₁) = c * cometric (q x) α β₁ := by
    intro x α β₁ β₂ c
    obtain ⟨b, ho, hs⟩ := exists_q_onb n (hq.1 x)
    refine ⟨?_, ?_⟩
    · exact (cometric_eq_sum_onb (hq.1 x) ho hs α (β₁ + β₂)).trans
        ((Finset.sum_congr rfl fun i _ => by
          change α (b i) * (β₁ (b i) + β₂ (b i)) = α (b i) * β₁ (b i) + α (b i) * β₂ (b i)
          ring).trans
          ((Finset.sum_add_distrib).trans (congr_arg₂ (· + ·)
            (cometric_eq_sum_onb (hq.1 x) ho hs α β₁).symm
            (cometric_eq_sum_onb (hq.1 x) ho hs α β₂).symm)))
    · exact (cometric_eq_sum_onb (hq.1 x) ho hs α (c • β₁)).trans
        ((Finset.sum_congr rfl fun i _ => by
          change α (b i) * (c * β₁ (b i)) = c * (α (b i) * β₁ (b i))
          ring).trans
          ((Finset.mul_sum _ _ _).symm.trans (congr_arg (c * ·)
            (cometric_eq_sum_onb (hq.1 x) ho hs α β₁).symm)))
  have hint : ∀ f₁ f₂ : smoothScalarSubmodule n M,
      Integrable (fun x : M => cometric (q x)
        (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₁.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₂.1 x))
        (riemannianVolume n q) := fun f₁ f₂ =>
    (continuous_cometric_smooth hq f₁ f₂).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let b : smoothScalarSubmodule n M →ₗ[ℝ] smoothScalarSubmodule n M →ₗ[ℝ] ℝ :=
    { toFun := fun f₁ =>
        { toFun := fun f₂ => dirichletEnergy n q f₁.1 f₂.1
          map_add' := fun f₂ g₂ => by
            unfold dirichletEnergy
            rw [← integral_add (hint f₁ f₂) (hint f₁ g₂)]
            exact integral_congr_ae (ae_of_all _ fun x => by
              change cometric (q x) (df f₁ x) (df (f₂ + g₂) x) = _
              rw [hmd_add f₂ g₂ x, (hcom_lin_r x _ _ _ 0).1])
          map_smul' := fun c f₂ => by
            unfold dirichletEnergy
            rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun x => by
              change cometric (q x) (df f₁ x) (df (c • f₂) x) = _
              rw [hmd_smul c f₂ x, (hcom_lin_r x _ _ 0 c).2]) }
      map_add' := fun f₁ g₁ => by
        ext f₂
        change dirichletEnergy n q (f₁ + g₁).1 f₂.1 =
          dirichletEnergy n q f₁.1 f₂.1 + dirichletEnergy n q g₁.1 f₂.1
        unfold dirichletEnergy
        rw [← integral_add (hint f₁ f₂) (hint g₁ f₂)]
        exact integral_congr_ae (ae_of_all _ fun x => by
          change cometric (q x) (df (f₁ + g₁) x) (df f₂ x) =
            cometric (q x) (df f₁ x) (df f₂ x) + cometric (q x) (df g₁ x) (df f₂ x)
          have hs1 : cometric (q x) (df (f₁ + g₁) x) (df f₂ x) = cometric (q x) (df f₂ x) (df (f₁ +
            g₁) x) :=
            cometric_symm_of_euc (hq.1 x) _ _
          have hs2 : cometric (q x) (df f₂ x) (df f₁ x) = cometric (q x) (df f₁ x) (df f₂ x) :=
            cometric_symm_of_euc (hq.1 x) _ _
          have hs3 : cometric (q x) (df f₂ x) (df g₁ x) = cometric (q x) (df g₁ x) (df f₂ x) :=
            cometric_symm_of_euc (hq.1 x) _ _
          rw [hs1, hmd_add f₁ g₁ x, (hcom_lin_r x _ _ _ 0).1, hs2, hs3])
      map_smul' := fun c f₁ => by
        ext f₂
        change dirichletEnergy n q (c • f₁).1 f₂.1 = c * dirichletEnergy n q f₁.1 f₂.1
        unfold dirichletEnergy
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x => by
          change cometric (q x) (df (c • f₁) x) (df f₂ x) = c * cometric (q x) (df f₁ x) (df f₂ x)
          have hs1 : cometric (q x) (df (c • f₁) x) (df f₂ x) = cometric (q x) (df f₂ x) (df
            (c • f₁) x) :=
            cometric_symm_of_euc (hq.1 x) _ _
          have hs2 : cometric (q x) (df f₂ x) (df f₁ x) = cometric (q x) (df f₁ x) (df f₂ x) :=
            cometric_symm_of_euc (hq.1 x) _ _
          rw [hs1, hmd_smul c f₁ x, (hcom_lin_r x _ _ 0 c).2, hs2]) }
  refine ⟨b, fun _ _ => rfl, fun f₁ f₂ => ?_, fun f => ?_, fun f₁ f₂ => ?_⟩
  · exact integral_congr_ae (ae_of_all _ fun x => cometric_symm_of_euc (hq.1 x) _ _)
  · exact integral_nonneg fun x => cometric_nonneg_of_euc (hq.1 x) _
  · have hsym : ∀ u v, b u v = b v u := fun u v =>
      integral_congr_ae (ae_of_all _ fun x => cometric_symm_of_euc (hq.1 x) _ _)
    have hnn : ∀ u, 0 ≤ b u u := fun u =>
      integral_nonneg fun x => cometric_nonneg_of_euc (hq.1 x) _
    have hsq : (b f₁ f₂) ^ 2 ≤ b f₁ f₁ * b f₂ f₂ := by
      by_cases h2 : b f₂ f₂ = 0
      · by_cases h12 : b f₁ f₂ = 0
        · simp [h12, h2]
        · let s : ℝ := -((b f₁ f₁ + 1) / (2 * b f₁ f₂))
          have h0 : 0 ≤ b (f₁ + s • f₂) (f₁ + s • f₂) := hnn _
          have hexp : b (f₁ + s • f₂) (f₁ + s • f₂) =
              b f₁ f₁ + 2 * s * b f₁ f₂ + s ^ 2 * b f₂ f₂ := by
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul, hsym f₂ f₁]
            ring
          rw [hexp, h2, mul_zero, add_zero] at h0
          have : 2 * s * b f₁ f₂ = -(b f₁ f₁ + 1) := by dsimp [s]; field_simp [h12]
          linarith
      · have h2p : 0 < b f₂ f₂ := lt_of_le_of_ne (hnn f₂) (Ne.symm h2)
        let s : ℝ := -(b f₁ f₂ / b f₂ f₂)
        have h0 := mul_nonneg (hnn (f₁ + s • f₂)) h2p.le
        have hexp : b (f₁ + s • f₂) (f₁ + s • f₂) * b f₂ f₂ =
            b f₁ f₁ * b f₂ f₂ - (b f₁ f₂) ^ 2 := by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            smul_eq_mul, hsym f₂ f₁, s]
          field_simp [h2p.ne']
          ring
        linarith
    rw [← Real.sqrt_mul (hnn f₁), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq

lemma psd_bilin_cs {H1 : Type*} [NormedAddCommGroup H1] [NormedSpace ℝ H1]
    (E : H1 →L[ℝ] H1 →L[ℝ] ℝ) (hsym : ∀ u v, E u v = E v u) (hnn : ∀ u, 0 ≤ E u u)
    (u v : H1) : (E u v) ^ 2 ≤ E u u * E v v := by
  by_cases h2 : E v v = 0
  · by_cases h12 : E u v = 0
    · simp [h12, h2]
    · let s : ℝ := -((E u u + 1) / (2 * E u v))
      have h0 : 0 ≤ E (u + s • v) (u + s • v) := hnn _
      have hexp : E (u + s • v) (u + s • v) = E u u + 2 * s * E u v + s ^ 2 * E v v := by
        simp only [map_add, map_smul, add_apply,
          smul_apply, smul_eq_mul, hsym v u]
        ring
      rw [hexp, h2, mul_zero, add_zero] at h0
      have : 2 * s * E u v = -(E u u + 1) := by dsimp [s]; field_simp [h12]
      linarith
  · have h2p : 0 < E v v := lt_of_le_of_ne (hnn v) (Ne.symm h2)
    let s : ℝ := -(E u v / E v v)
    have h0 := mul_nonneg (hnn (u + s • v)) h2p.le
    have hexp : E (u + s • v) (u + s • v) * E v v = E u u * E v v - (E u v) ^ 2 := by
      simp only [map_add, map_smul, add_apply,
        smul_apply, smul_eq_mul, hsym v u, s]
      field_simp [h2p.ne']
      ring
    linarith

/-- Canonical extended Dirichlet form `E_q : H1 →L[ℝ] H1 →L[ℝ] ℝ` and its coercivity on `W = Zᗮ`. -/
lemma exists_unique_dirichletForm {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    {q₀ q : TangentBilin n M} (hq₀ : IsRiemannianMetric n q₀) (hq : IsRiemannianMetric n q)
    {H1 : Type*} [NormedAddCommGroup H1] [InnerProductSpace ℝ H1] [CompleteSpace H1]
    {ι : smoothScalarSubmodule n M →ₗ[ℝ] H1} (hH1 : IsSobolevH1 n q₀ ι) :
    ∃ E : H1 →L[ℝ] H1 →L[ℝ] ℝ,
      IsDirichletForm n q ι E ∧
      (∀ E', IsDirichletForm n q ι E' → E' = E) ∧
      (∀ u v : H1, E u v = E v u) ∧
      (∀ u : H1, 0 ≤ E u u) ∧
      ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧
        ∀ E₀ : H1 →L[ℝ] H1 →L[ℝ] ℝ, IsDirichletForm n q₀ ι E₀ →
          ∀ u : H1, α * E₀ u u ≤ E u u ∧ E u u ≤ β * E₀ u u := by
  have hnorm_sq : ∀ f : smoothScalarSubmodule n M,
      dirichletEnergy n q₀ f.1 f.1 ≤ ‖ι f‖ ^ 2 := by
    intro f
    have h1 := hH1.2 f f
    rw [real_inner_self_eq_norm_sq] at h1
    unfold sobolevH1Inner at h1
    have hl2 : 0 ≤ ∫ x : M, f.1 x * f.1 x ∂(riemannianVolume n q₀) :=
      integral_nonneg fun x => mul_self_nonneg _
    linarith
  obtain ⟨α, β, hα, hαβ, hcmp⟩ := dirichletEnergy_comparable hq₀ hq
  obtain ⟨b, hb_eq, hb_sym, hb_nn, hb_cs⟩ := dirichletEnergy_bilin hq
  have hβ0 : 0 ≤ β := (lt_of_lt_of_le hα hαβ).le
  have hbd : ∀ f₁ f₂, |b f₁ f₂| ≤ β * ‖ι f₁‖ * ‖ι f₂‖ := by
    intro f₁ f₂
    have hsb : ∀ f, Real.sqrt (b f f) ≤ Real.sqrt β * ‖ι f‖ := fun f => by
      have hbf : b f f ≤ β * ‖ι f‖ ^ 2 := by
        rw [hb_eq f f]
        exact (hcmp f).2.trans (mul_le_mul_of_nonneg_left (hnorm_sq f) hβ0)
      rw [← Real.sqrt_sq (norm_nonneg (ι f)), ← Real.sqrt_mul hβ0]
      exact Real.sqrt_le_sqrt hbf
    have h1 := hsb f₁
    have h2 := hsb f₂
    calc
      |b f₁ f₂| ≤ Real.sqrt (b f₁ f₁) * Real.sqrt (b f₂ f₂) := hb_cs f₁ f₂
      _ ≤ (Real.sqrt β * ‖ι f₁‖) * (Real.sqrt β * ‖ι f₂‖) :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      _ = β * ‖ι f₁‖ * ‖ι f₂‖ := by
        have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ0
        linear_combination (‖ι f₁‖ * ‖ι f₂‖) * hsq
  obtain ⟨E, _, hE⟩ := extend_bilin_of_dense hH1.1 b hβ0 hbd
  have hsym : ∀ u v, E u v = E v u := by
    have hEq : E = E.flip := eq_bilin_of_dense hH1.1 fun f₁ f₂ => by
      change E (ι f₁) (ι f₂) = E (ι f₂) (ι f₁)
      rw [hE, hE, hb_sym]
    intro u v
    exact congr_arg (fun T : H1 →L[ℝ] H1 →L[ℝ] ℝ => T u v) hEq
  have hnn : ∀ u, 0 ≤ E u u := fun u =>
    (isClosed_le continuous_const (quad_continuous E)).closure_subset_iff.mpr
      (by rintro _ ⟨f, rfl⟩; change 0 ≤ E (ι f) (ι f); rw [hE]; exact hb_nn f) (hH1.1 u)
  have hE_form : IsDirichletForm n q ι E := fun f₁ f₂ => (hE f₁ f₂).trans (hb_eq f₁ f₂)
  refine ⟨E, hE_form, fun E' hE' => eq_bilin_of_dense hH1.1 fun f₁ f₂ =>
    (hE' f₁ f₂).trans (hE_form f₁ f₂).symm,
    hsym, hnn, α, β, hα, hαβ, fun E₀ hE₀ u => ⟨?_, ?_⟩⟩
  · exact (isClosed_le (continuous_const.mul (quad_continuous E₀))
      (quad_continuous E)).closure_subset_iff.mpr
      (by
        rintro _ ⟨f, rfl⟩
        change α * E₀ (ι f) (ι f) ≤ E (ι f) (ι f)
        rw [hE₀, hE_form]
        exact (hcmp f).1) (hH1.1 u)
  · exact (isClosed_le (quad_continuous E) (continuous_const.mul
      (quad_continuous E₀))).closure_subset_iff.mpr
      (by
        rintro _ ⟨f, rfl⟩
        change E (ι f) (ι f) ≤ β * E₀ (ι f) (ι f)
        rw [hE₀, hE_form]
        exact (hcmp f).2) (hH1.1 u)

/-- Energy-null subspace `Z = {φ ∈ H¹₀(M) : E₀ φ φ = 0}` and coercivity of `E₀` on `W = Zᗮ`. -/
def energyNullSubmodule {H1 : Type*} [NormedAddCommGroup H1] [InnerProductSpace ℝ H1]
    (H10 : Submodule ℝ H1) (E₀ : H1 →L[ℝ] H1 →L[ℝ] ℝ)
    (hsym : ∀ u v, E₀ u v = E₀ v u) (hnn : ∀ u, 0 ≤ E₀ u u) : Submodule ℝ H10 where
  carrier := {φ : H10 | E₀ φ.1 φ.1 = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    have hxy : E₀ x.1 y.1 = 0 := by
      have hcs := psd_bilin_cs E₀ hsym hnn x.1 y.1
      rw [hx, hy, zero_mul] at hcs
      exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
    have hx' : E₀ x.1 x.1 = 0 := hx
    have hy' : E₀ y.1 y.1 = 0 := hy
    change E₀ (x.1 + y.1) (x.1 + y.1) = 0
    simp [hsym y.1 x.1, hx', hy', hxy]
  smul_mem' c {x} hx := by
    have hx' : E₀ x.1 x.1 = 0 := hx
    change E₀ (c • x.1) (c • x.1) = 0
    simp [hx']

lemma isClosed_energyNullSubmodule {H1 : Type*} [NormedAddCommGroup H1] [InnerProductSpace ℝ H1]
    (H10 : Submodule ℝ H1) (E₀ : H1 →L[ℝ] H1 →L[ℝ] ℝ)
    (hsym : ∀ u v, E₀ u v = E₀ v u) (hnn : ∀ u, 0 ≤ E₀ u u) :
    IsClosed (energyNullSubmodule H10 E₀ hsym hnn : Set H10) :=
  isClosed_eq (by fun_prop : Continuous fun φ : H10 => E₀ φ.1 φ.1) continuous_const

lemma poincare_coercive_on_orth {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    {q₀ : TangentBilin n M} (hq₀ : IsRiemannianMetric n q₀)
    {H1 : Type*} [NormedAddCommGroup H1] [InnerProductSpace ℝ H1] [CompleteSpace H1]
    {ι : smoothScalarSubmodule n M →ₗ[ℝ] H1} (hH1 : IsSobolevH1 n q₀ ι)
    (E₀ : H1 →L[ℝ] H1 →L[ℝ] ℝ) (hE₀ : IsDirichletForm n q₀ ι E₀)
    (hsym : ∀ u v, E₀ u v = E₀ v u) (hnn : ∀ u, 0 ≤ E₀ u u) :
    let H10 : Submodule ℝ H1 := sobolevH1Zero n ι
    let Z : Submodule ℝ H10 := energyNullSubmodule H10 E₀ hsym hnn
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ w : (Zᗮ : Submodule ℝ H10), γ₀ * ‖w‖ ^ 2 ≤ E₀ w.1.1 w.1.1 := by
  intro H10 Z
  have : CompleteSpace H10 := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : IsFiniteMeasure (riemannianVolume n q₀) := isFiniteMeasure_riemannianVolume hq₀
  let l2b : smoothScalarSubmodule n M →ₗ[ℝ] smoothScalarSubmodule n M →ₗ[ℝ] ℝ :=
    { toFun := fun f₁ =>
        { toFun := fun f₂ => ∫ x : M, f₁.1 x * f₂.1 x ∂(riemannianVolume n q₀)
          map_add' := fun f₂ g₂ => by
            have hi1 : Integrable (fun x => f₁.1 x * f₂.1 x) (riemannianVolume n q₀) :=
              (f₁.2.continuous.mul f₂.2.continuous).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
            have hi2 : Integrable (fun x => f₁.1 x * g₂.1 x) (riemannianVolume n q₀) :=
              (f₁.2.continuous.mul g₂.2.continuous).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
            rw [← integral_add hi1 hi2]
            exact integral_congr_ae (ae_of_all _ fun x => mul_add (f₁.1 x) (f₂.1 x) (g₂.1 x))
          map_smul' := fun c f₂ => by
            rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun x => by
              change f₁.1 x * (c * f₂.1 x) = _
              ring) }
      map_add' := fun f₁ g₁ => by
        ext f₂
        have hi1 : Integrable (fun x => f₁.1 x * f₂.1 x) (riemannianVolume n q₀) :=
          (f₁.2.continuous.mul f₂.2.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi2 : Integrable (fun x => g₁.1 x * f₂.1 x) (riemannianVolume n q₀) :=
          (g₁.2.continuous.mul f₂.2.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        change ∫ x, (f₁.1 x + g₁.1 x) * f₂.1 x ∂_ = _
        simp_rw [add_mul]
        exact integral_add hi1 hi2
      map_smul' := fun c f₁ => by
        ext f₂
        change ∫ x, (c * f₁.1 x) * f₂.1 x ∂_ = c * ∫ x, f₁.1 x * f₂.1 x ∂_
        simp_rw [mul_assoc]
        exact integral_const_mul c _ }
  have hl2_le : ∀ f, l2b f f ≤ ‖ι f‖ ^ 2 := fun f => by
    have h1 := hH1.2 f f
    rw [real_inner_self_eq_norm_sq] at h1
    unfold sobolevH1Inner at h1
    have hEn : 0 ≤ dirichletEnergy n q₀ f.1 f.1 :=
      integral_nonneg fun x => cometric_nonneg_of_euc (hq₀.1 x) _
    change ∫ x, f.1 x * f.1 x ∂_ ≤ _
    linarith
  have hl2_bd : ∀ f₁ f₂, |l2b f₁ f₂| ≤ 1 * ‖ι f₁‖ * ‖ι f₂‖ := by
    intro f₁ f₂
    have hsq : (l2b f₁ f₂) ^ 2 ≤ l2b f₁ f₁ * l2b f₂ f₂ := by
      have hnn' : ∀ u, 0 ≤ l2b u u := fun u => integral_nonneg fun x => mul_self_nonneg _
      have hsym' : ∀ u v, l2b u v = l2b v u := fun u v =>
        integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
      by_cases h2 : l2b f₂ f₂ = 0
      · by_cases h12 : l2b f₁ f₂ = 0
        · simp [h12, h2]
        · let s : ℝ := -((l2b f₁ f₁ + 1) / (2 * l2b f₁ f₂))
          have h0 := hnn' (f₁ + s • f₂)
          have hexp : l2b (f₁ + s • f₂) (f₁ + s • f₂) =
              l2b f₁ f₁ + 2 * s * l2b f₁ f₂ + s ^ 2 * l2b f₂ f₂ := by
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul, hsym' f₂ f₁]; ring
          rw [hexp, h2, mul_zero, add_zero] at h0
          have : 2 * s * l2b f₁ f₂ = -(l2b f₁ f₁ + 1) := by dsimp [s]; field_simp [h12]
          linarith
      · have h2p : 0 < l2b f₂ f₂ := lt_of_le_of_ne (hnn' f₂) (Ne.symm h2)
        let s : ℝ := -(l2b f₁ f₂ / l2b f₂ f₂)
        have h0 := mul_nonneg (hnn' (f₁ + s • f₂)) h2p.le
        have hexp : l2b (f₁ + s • f₂) (f₁ + s • f₂) * l2b f₂ f₂ =
            l2b f₁ f₁ * l2b f₂ f₂ - (l2b f₁ f₂) ^ 2 := by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            smul_eq_mul, hsym' f₂ f₁, s]; field_simp [h2p.ne']; ring
        linarith
    have hprod : (l2b f₁ f₂) ^ 2 ≤ (‖ι f₁‖ * ‖ι f₂‖) ^ 2 :=
      hsq.trans (by
        rw [mul_pow]
        exact mul_le_mul (hl2_le f₁) (hl2_le f₂)
          (integral_nonneg fun x => mul_self_nonneg (f₂.1 x)) (sq_nonneg ‖ι f₁‖))
    rw [one_mul, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact Real.sqrt_le_sqrt hprod
  obtain ⟨L2F, hL2F_norm, hL2F⟩ := extend_bilin_of_dense hH1.1 l2b zero_le_one hl2_bd
  have hpyth : ∀ u : H1, ‖u‖ ^ 2 = L2F u u + E₀ u u := fun u =>
    (isClosed_eq (continuous_norm.pow 2) ((quad_continuous L2F).add
      (quad_continuous E₀))).closure_subset_iff.mpr
      (by rintro _ ⟨f, rfl⟩
          change ‖ι f‖ ^ 2 = L2F (ι f) (ι f) + E₀ (ι f) (ι f)
          rw [hL2F, hE₀, ← real_inner_self_eq_norm_sq, hH1.2 f f]; rfl) (hH1.1 u)
  have hL2_nn : ∀ u : H1, 0 ≤ L2F u u := fun u =>
    (isClosed_le continuous_const (quad_continuous L2F)).closure_subset_iff.mpr
      (by rintro _ ⟨f, rfl⟩; change 0 ≤ L2F (ι f) (ι f); rw [hL2F]
          exact integral_nonneg fun x => mul_self_nonneg (f.1 x)) (hH1.1 u)
  have hL2_sym : ∀ u v : H1, L2F u v = L2F v u := by
    have hEq : L2F = L2F.flip := eq_bilin_of_dense hH1.1 fun f₁ f₂ => by
      change L2F (ι f₁) (ι f₂) = L2F (ι f₂) (ι f₁)
      rw [hL2F, hL2F]
      exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    exact fun u v => congr_arg (fun T : H1 →L[ℝ] H1 →L[ℝ] ℝ => T u v) hEq
  have hL2_tri : ∀ a b : H1, L2F (a + b) (a + b) ≤ 2 * L2F a a + 2 * L2F b b := by
    intro a b
    have := hL2_nn (a - b)
    have h1 : L2F (a + b) (a + b) + L2F (a - b) (a - b) = 2 * L2F a a + 2 * L2F b b := by
      simp only [map_add, map_sub, add_apply, sub_apply,
        hL2_sym b a]
      ring
    linarith
  by_contra hnot
  have hseq : ∀ k : ℕ, ∃ w : (Zᗮ : Submodule ℝ H10),
      ‖w‖ = 1 ∧ E₀ w.1.1 w.1.1 < (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    intro k
    have hk_pos : (0 : ℝ) < (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
    have hfail : ¬ ∀ w : (Zᗮ : Submodule ℝ H10),
        ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) * ‖w‖ ^ 2 ≤ E₀ w.1.1 w.1.1 :=
      fun hall => hnot ⟨_, hk_pos, hall⟩
    push Not at hfail
    rcases hfail with ⟨w, hw⟩
    have hw_ne : w ≠ 0 := fun h0 => by simp [h0] at hw
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne'], ?_⟩
    change E₀ (‖w‖⁻¹ • w.1.1) (‖w‖⁻¹ • w.1.1) < _
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← sq, inv_pow, inv_mul_lt_iff₀ (sq_pos_of_pos hwn), mul_comm (‖w‖ ^ 2)]
    exact hw
  choose w hw_norm hw_E using hseq
  have happrox : ∀ k : ℕ, ∃ f : smoothScalarSubmodule n M,
      ‖w k - ι f‖ < (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := fun k => by
    obtain ⟨y, ⟨f, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (hH1.1 (w k).1.1)
      ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) (by positivity)
    exact ⟨f, by simpa [dist_eq_norm] using hy⟩
  choose f hf_dist using happrox
  have hf_bound : ∀ k : ℕ, sobolevH1Inner n q₀ (f k).1 (f k).1 ≤ 4 := by
    intro k
    rw [← hH1.2 (f k) (f k), real_inner_self_eq_norm_sq]
    have h1 : ‖ι (f k)‖ ≤ 2 := by
      have hd : ‖(w k : H1) - ι (f k)‖ < 1 :=
        (hf_dist k).trans_le (div_le_one_of_le₀ (by
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) k])
          (by positivity))
      have hn1 : ‖(w k).1.1‖ = 1 := hw_norm k
      have htri : ‖ι (f k)‖ ≤ ‖(w k).1.1‖ + ‖ι (f k) - (w k).1.1‖ :=
        norm_le_norm_add_norm_sub' (ι (f k)) (w k).1.1
      rw [norm_sub_rev] at htri
      linarith
    nlinarith [norm_nonneg (ι (f k))]
  obtain ⟨φ, hφ, hrel⟩ := rellich_manifold_smooth hq₀ f (by norm_num) hf_bound
  have hcauchy : CauchySeq (fun j : ℕ => w (φ j)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := ε ^ 2 / 32
    have hδ : 0 < δ := by positivity
    obtain ⟨K₁, hK₁⟩ := hrel δ hδ
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (Real.sqrt (1 / δ))
    obtain ⟨K₃, hK₃⟩ := exists_nat_gt (1 / δ)
    refine ⟨max K₁ (max K₂ K₃), fun i hi j hj => ?_⟩
    have hi1 : K₁ ≤ i := (le_max_left _ _).trans hi
    have hj1 : K₁ ≤ j := (le_max_left _ _).trans hj
    have hi2 : K₂ ≤ φ i :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans hi)).trans (hφ.id_le i)
    have hj2 : K₂ ≤ φ j :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans hj)).trans (hφ.id_le j)
    have hi3 : K₃ ≤ φ i :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans hi)).trans (hφ.id_le i)
    have hj3 : K₃ ≤ φ j :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans hj)).trans (hφ.id_le j)
    have hsmall_sq : ∀ r : ℕ, K₂ ≤ r → ((1 : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ 2 < δ := by
      intro r hr
      have h1 : Real.sqrt (1 / δ) < ((r + 1 : ℕ) : ℝ) :=
        hK₂.trans (by exact_mod_cast Nat.lt_succ_of_le hr)
      have h2 : 1 / δ < ((r + 1 : ℕ) : ℝ) ^ 2 := by
        have h0 := Real.sqrt_nonneg (1 / δ)
        have := mul_lt_mul'' h1 h1 h0 h0
        rwa [Real.mul_self_sqrt (by positivity), ← sq] at this
      rw [div_pow, one_pow, div_lt_iff₀ (by positivity)]
      exact (div_lt_iff₀ hδ).mp h2 |> fun h => by rwa [mul_comm] at h
    have hsmall_1 : ∀ r : ℕ, K₃ ≤ r → (1 : ℝ) / ((r + 1 : ℕ) : ℝ) < δ := by
      intro r hr
      have h1 : 1 / δ < ((r + 1 : ℕ) : ℝ) :=
        hK₃.trans (by exact_mod_cast Nat.lt_succ_of_le hr)
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hδ).mp h1
      linarith
    have hL2_ub : ∀ u : H1, L2F u u ≤ ‖u‖ ^ 2 := fun u => by
      have := hpyth u; have := hnn u; linarith
    let u_i : H1 := (w (φ i)).1.1
    let u_j : H1 := (w (φ j)).1.1
    have hL2_ij : L2F (u_i - u_j) (u_i - u_j) < 10 * δ := by
      have hsp : u_i - u_j = ((u_i - ι (f (φ i))) + (ι (f (φ i)) - ι (f (φ j)))) +
          (ι (f (φ j)) - u_j) := by abel
      have ht1 := hL2_tri ((u_i - ι (f (φ i))) + (ι (f (φ i)) - ι (f (φ j))))
        (ι (f (φ j)) - u_j)
      have ht2 := hL2_tri (u_i - ι (f (φ i))) (ι (f (φ i)) - ι (f (φ j)))
      have ha : L2F (u_i - ι (f (φ i))) (u_i - ι (f (φ i))) < δ :=
        (hL2_ub _).trans_lt ((pow_lt_pow_left₀ (hf_dist (φ i)) (norm_nonneg _)
          two_ne_zero).trans (hsmall_sq (φ i) hi2))
      have hc : L2F (ι (f (φ j)) - u_j) (ι (f (φ j)) - u_j) < δ := by
        refine (hL2_ub _).trans_lt ?_
        rw [norm_sub_rev]
        exact (pow_lt_pow_left₀ (hf_dist (φ j)) (norm_nonneg _)
          two_ne_zero).trans (hsmall_sq (φ j) hj2)
      have hb : L2F (ι (f (φ i)) - ι (f (φ j))) (ι (f (φ i)) - ι (f (φ j))) < δ := by
        rw [← map_sub, hL2F]
        have heq : l2b (f (φ i) - f (φ j)) (f (φ i) - f (φ j)) =
            ∫ x : M, ((f (φ i)).1 x - (f (φ j)).1 x) ^ 2 ∂(riemannianVolume n q₀) :=
          integral_congr_ae (ae_of_all _ fun x => (sq _).symm)
        rw [heq]
        exact hK₁ i hi1 j hj1
      have hbc : L2F (u_i - ι (f (φ j))) (u_i - ι (f (φ j))) < 4 * δ := by
        have hsum : u_i - ι (f (φ i)) + (ι (f (φ i)) - ι (f (φ j))) = u_i - ι (f (φ j)) := by abel
        rw [hsum] at ht2; linarith
      have htot : u_i - u_j = (u_i - ι (f (φ j))) + (ι (f (φ j)) - u_j) := by abel
      have ht1' : L2F (u_i - u_j) (u_i - u_j) ≤
          2 * L2F (u_i - ι (f (φ j))) (u_i - ι (f (φ j))) +
            2 * L2F (ι (f (φ j)) - u_j) (ι (f (φ j)) - u_j) := by
        rw [htot]; exact hL2_tri (u_i - ι (f (φ j))) (ι (f (φ j)) - u_j)
      linarith
    have hE_ij : E₀ (u_i - u_j) (u_i - u_j) < 4 * δ := by
      have htri : E₀ (u_i - u_j) (u_i - u_j) ≤ 2 * E₀ u_i u_i + 2 * E₀ u_j u_j := by
        have hnn_p := hnn (u_i + u_j)
        have hpar : E₀ (u_i - u_j) (u_i - u_j) + E₀ (u_i + u_j) (u_i + u_j) =
            2 * E₀ u_i u_i + 2 * E₀ u_j u_j := by
          simp only [map_add, map_sub, add_apply,
            sub_apply, hsym u_j u_i]; ring
        linarith
      have h1 : E₀ u_i u_i < δ := (hw_E (φ i)).trans (hsmall_1 (φ i) hi3)
      have h2 : E₀ u_j u_j < δ := (hw_E (φ j)).trans (hsmall_1 (φ j) hj3)
      linarith
    have hnsq : ‖w (φ i) - w (φ j)‖ ^ 2 < ε ^ 2 := by
      have h1 : ‖w (φ i) - w (φ j)‖ ^ 2 = L2F (u_i - u_j) (u_i - u_j) + E₀ (u_i - u_j) (u_i -
        u_j) :=
        hpyth (u_i - u_j)
      have hsum_lt : L2F (u_i - u_j) (u_i - u_j) + E₀ (u_i - u_j) (u_i - u_j) < 14 * δ := by
        linarith
      have h14 : 14 * δ < ε ^ 2 := by dsimp [δ]; nlinarith [sq_pos_of_pos hε]
      linarith
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (w (φ i) - w (φ j))]
  have : CompleteSpace (Zᗮ : Submodule ℝ H10) := Z.isClosed_orthogonal.completeSpace_coe
  obtain ⟨w_lim, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hnorm_lim : ‖w_lim‖ = 1 :=
    tendsto_nhds_unique (hlim.norm.congr fun j => hw_norm (φ j)) tendsto_const_nhds
  have hE_lim : E₀ w_lim.1.1 w_lim.1.1 = 0 := by
    have ht1 : Tendsto (fun j => E₀ (w (φ j)).1.1 (w (φ j)).1.1) atTop
        (𝓝 (E₀ w_lim.1.1 w_lim.1.1)) :=
      (((quad_continuous E₀).comp (H10.subtypeL.comp (Zᗮ).subtypeL).continuous).tendsto
        w_lim).comp hlim
    have ht0 : Tendsto (fun j : ℕ => (1 : ℝ) / ((φ j + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop).congr
        fun j => by simp
    have ht2 : Tendsto (fun j => E₀ (w (φ j)).1.1 (w (φ j)).1.1) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
        (fun j => hnn _) (fun j => (hw_E (φ j)).le)
    exact tendsto_nhds_unique ht1 ht2
  have hmemZ : w_lim.1 ∈ Z := hE_lim
  have hmemO : w_lim.1 ∈ Zᗮ := w_lim.2
  have hzero : w_lim.1 = 0 :=
    inner_self_eq_zero.mp ((Submodule.mem_orthogonal Z w_lim.1).mp hmemO w_lim.1 hmemZ)
  have : ‖w_lim‖ = 0 := by change ‖w_lim.1‖ = 0; rw [hzero, norm_zero]
  linarith

/-- Lax–Milgram / Riesz invertibility of any coercive continuous linear operator on a real Hilbert
space. -/
lemma isUnit_of_coercive_hilbert {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] (R : W →L[ℝ] W) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ w : W, c * ‖w‖ ^ 2 ≤ inner ℝ (R w) w) : IsUnit R := by
  have hlb : ∀ w : W, c * ‖w‖ ≤ ‖R w‖ := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have h1 : c * ‖w‖ ^ 2 ≤ ‖R w‖ * ‖w‖ :=
        (hcoer w).trans (real_inner_le_norm (R w) w)
      nlinarith
  have hinj : Function.Injective R := fun w₁ w₂ heq => by
    have h0 : c * ‖w₁ - w₂‖ ≤ 0 := by simpa [map_sub, heq] using hlb (w₁ - w₂)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (w₁ - w₂)]))
  let K : Submodule ℝ W := LinearMap.range R.toLinearMap
  have hK_closed : IsClosed (K : Set W) := by
    rw [← isSeqClosed_iff_isClosed]
    intro y z hy hlim
    have hpre : ∀ k, ∃ w : W, R w = y k := hy
    choose w hw using hpre
    have hwc : CauchySeq w := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (c * ε) (mul_pos hc hε)
      refine ⟨N, fun i hi j hj => ?_⟩
      have h1 : c * ‖w i - w j‖ ≤ ‖y i - y j‖ := by
        simpa [map_sub, hw] using hlb (w i - w j)
      have h2 : ‖y i - y j‖ < c * ε := by simpa [dist_eq_norm] using hN i hi j hj
      rw [dist_eq_norm]
      exact (mul_lt_mul_iff_right₀ hc).mp (lt_of_le_of_lt h1 h2)
    obtain ⟨w₀, hw₀⟩ := cauchySeq_tendsto_of_complete hwc
    refine ⟨w₀, tendsto_nhds_unique ?_ hlim⟩
    exact (R.continuous.tendsto w₀).comp hw₀ |>.congr fun k => hw k
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hK_orth : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have h0 : inner ℝ (R v) v = 0 := (Submodule.mem_orthogonal K v).mp hv (R v) ⟨v, rfl⟩
    have := hcoer v
    rw [h0] at this
    have hv2 : ‖v‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_le_zero_iff.mp (sq_eq_zero_iff.mp (le_antisymm hv2 (sq_nonneg ‖v‖))).le
  have hsurj : Function.Surjective R := by
    intro z
    have htop : K = ⊤ := by
      rw [← K.orthogonal_orthogonal, hK_orth, Submodule.bot_orthogonal_eq_top]
    have hz : z ∈ K := htop ▸ Submodule.mem_top
    exact hz
  let e : W ≃L[ℝ] W := ContinuousLinearEquiv.ofBijective R
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  exact ⟨⟨R, e.symm.toContinuousLinearMap,
    ContinuousLinearMap.ext fun x => e.apply_symm_apply x,
    ContinuousLinearMap.ext fun x => e.symm_apply_apply x⟩, rfl⟩

/-! ## Section 4: Uniform Banach-algebra power series and real-analyticity of `t ↦ E_t` -/

/-- General power-series constructor for `f : ℝ → F` from geometric coefficient bounds. -/
lemma analyticAt_of_powerSeries_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {t₁ r C B : ℝ} {c : ℕ → F}
    (hr : 0 < r) (hC : 0 ≤ C) (hB : 0 < B)
    (hbd : ∀ k : ℕ, ‖c k‖ ≤ C * B ^ k)
    (hsum : ∀ t : ℝ, |t - t₁| < r → HasSum (fun k : ℕ => (t - t₁) ^ k • c k) (f t)) :
    AnalyticAt ℝ f t₁ := by
  let p : FormalMultilinearSeries ℝ ℝ F :=
    fun k => ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (c k)
  let ρ : ℝ := min r (B⁻¹ / 2)
  have hρ : 0 < ρ := lt_min hr (by positivity)
  have hrad : ENNReal.ofReal ρ ≤ p.radius := by
    refine p.le_radius_of_bound C fun k => ?_
    have hpn : ‖p k‖ = ‖c k‖ := ContinuousMultilinearMap.norm_mkPiRing _
    rw [hpn]
    have hρB : ρ * B ≤ 1 := by
      have : ρ ≤ B⁻¹ / 2 := min_le_right _ _
      calc
        ρ * B ≤ (B⁻¹ / 2) * B := mul_le_mul_of_nonneg_right this hB.le
        _ = 1 / 2 := by field_simp [hB.ne']
        _ ≤ 1 := by norm_num
    rw [Real.coe_toNNReal ρ hρ.le]
    calc
      ‖c k‖ * ρ ^ k ≤ (C * B ^ k) * ρ ^ k :=
        mul_le_mul_of_nonneg_right (hbd k) (pow_nonneg hρ.le k)
      _ = C * (ρ * B) ^ k := by rw [mul_assoc, ← mul_pow, mul_comm B ρ]
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hρB) hC
      _ = C := mul_one C
  refine ⟨p, ⟨ENNReal.ofReal ρ, hrad, ENNReal.ofReal_pos.mpr hρ, fun {s} hs => ?_⟩⟩
  have hs_lt : |s| < r := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] at hs
    have h1 : ‖s‖ < ρ := (ENNReal.coe_lt_ofReal.mp hs)
    rw [← Real.norm_eq_abs]
    exact h1.trans_le (min_le_left _ _)
  have hterm : (fun k : ℕ => p k fun _ => s) = fun k : ℕ => ((t₁ + s) - t₁) ^ k • c k := by
    ext k
    simp [p, ContinuousMultilinearMap.mkPiRing_apply]
  rw [hterm]
  exact hsum (t₁ + s) (by simpa using hs_lt)

/-- Converse geometric coefficient extraction for any `AnalyticAt ℝ f t₁`. -/
lemma powerSeries_bound_of_analyticAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {t₁ : ℝ} (hf : AnalyticAt ℝ f t₁) :
    ∃ (r C B : ℝ) (c : ℕ → F),
      0 < r ∧ 0 ≤ C ∧ 0 < B ∧
      (∀ k : ℕ, ‖c k‖ ≤ C * B ^ k) ∧
      ∀ t : ℝ, |t - t₁| < r → HasSum (fun k : ℕ => (t - t₁) ^ k • c k) (f t) := by
  rcases hf with ⟨p, r₀, hball⟩
  obtain ⟨ρ, hρ0, hρ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hball.r_pos
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast ENNReal.coe_pos.mp hρ0
  have hρ_rad : (ρ : ℝ≥0∞) < p.radius := lt_of_lt_of_le hρ_lt hball.r_le
  obtain ⟨C, _, ha⟩ := p.norm_mul_pow_le_of_lt_radius hρ_rad
  let c : ℕ → F := fun k => p k (fun _ => 1)
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨(ρ : ℝ), max C 0, (ρ : ℝ)⁻¹, c, hρ_pos, hC0, inv_pos.mpr hρ_pos, fun k => ?_,
    fun t ht => ?_⟩
  · have hck : ‖c k‖ ≤ ‖p k‖ := by
      have := p k |>.le_opNorm (fun _ => (1 : ℝ))
      simp [c] at this ⊢
    have hpk : ‖p k‖ * (ρ : ℝ) ^ k ≤ max C 0 := (ha k).trans (le_max_left _ _)
    rw [inv_pow]
    exact (le_mul_inv_iff₀ (pow_pos hρ_pos k)).mpr (by
      exact (mul_le_mul_of_nonneg_right hck (pow_nonneg hρ_pos.le k)).trans hpk)
  · have hmem : t - t₁ ∈ Metric.eball (0 : ℝ) r₀ := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
      have hlt : (‖t - t₁‖₊ : ℝ≥0∞) < (ρ : ℝ≥0∞) := by
        exact_mod_cast (show ‖t - t₁‖ < (ρ : ℝ) by rwa [Real.norm_eq_abs])
      exact hlt.trans hρ_lt
    have hs := hball.hasSum hmem
    have hfun : (fun k : ℕ => p k fun _ => t - t₁) = fun k : ℕ => (t - t₁) ^ k • c k := by
      ext k
      have : (fun _ : Fin k => t - t₁) = fun _ : Fin k => (t - t₁) • (1 : ℝ) := by
        ext; simp
      rw [this, (p k).map_smul_univ]
      simp [c]
    rw [← hfun]
    simpa [add_sub_cancel] using hs

/-- Uniqueness of scalar power-series coefficients along any sequence `δ_m → 0`, `δ_m ≠ 0`, and
resulting recursive limit formula yielding automatic measurability of Taylor coefficients. -/
lemma powerSeries_coeff_zero {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (h0 : ∀ s : ℝ, |s| < r → HasSum (fun k : ℕ => s ^ k * c k) 0)
    (hbd : ∃ C B : ℝ, 0 ≤ C ∧ 0 < B ∧ ∀ k : ℕ, |c k| ≤ C * B ^ k) :
    ∀ k : ℕ, c k = 0 := by
  rcases hbd with ⟨C, B, hC, hB, hck⟩
  have hstep : ∀ m : ℕ, (∀ j < m, c j = 0) → c m = 0 := by
    intro m hprev
    let ρ : ℝ := min r (B⁻¹ / 2)
    have hρ : 0 < ρ := lt_min hr (by positivity)
    have hshift : ∀ s : ℝ, s ≠ 0 → |s| < ρ →
        |c m| ≤ |s| * (2 * C * B ^ (m + 1)) := by
      intro s hs0 hs
      have hfull := h0 s (hs.trans_le (min_le_left _ _))
      have htail : HasSum (fun k : ℕ => s ^ (k + m) * c (k + m)) 0 := by
        rw [← hasSum_nat_add_iff' m] at hfull
        have hinit : ∑ j ∈ Finset.range m, s ^ j * c j = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hprev j (Finset.mem_range.mp hj), mul_zero]
        simpa [hinit] using hfull
      have htail1 : HasSum (fun k : ℕ => s ^ (k + 1 + m) * c (k + 1 + m)) (-(s ^ m * c m)) := by
        rw [← hasSum_nat_add_iff' 1] at htail
        simpa [Finset.sum_range_one] using htail
      have hsm_ne : s ^ m ≠ 0 := pow_ne_zero m hs0
      have hdiv : HasSum (fun k : ℕ => s ^ (k + 1) * c (k + 1 + m)) (-c m) := by
        have := htail1.mul_left (s ^ m)⁻¹
        refine this.congr_fun (fun k => ?_) |> fun h => by
          simp [inv_mul_cancel_left₀ hsm_ne] at h; exact h
        rw [show k + 1 + m = m + (k + 1) by omega, pow_add s m (k + 1),
          mul_assoc (s ^ m), inv_mul_cancel_left₀ hsm_ne]
      have hsB : |s| * B ≤ 1 / 2 := by
        have : |s| ≤ B⁻¹ / 2 := hs.le.trans (min_le_right _ _)
        calc
          |s| * B ≤ (B⁻¹ / 2) * B := mul_le_mul_of_nonneg_right this hB.le
          _ = 1 / 2 := by field_simp [hB.ne']
      have hgeom : Summable (fun k : ℕ => (|s| * C * B ^ (m + 1)) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have htsum : ∑' k : ℕ, (|s| * C * B ^ (m + 1)) * (1 / 2 : ℝ) ^ k =
          |s| * (2 * C * B ^ (m + 1)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring
      have hle_term : ∀ k : ℕ,
          |s ^ (k + 1) * c (k + 1 + m)| ≤ (|s| * C * B ^ (m + 1)) * (1 / 2 : ℝ) ^ k := by
        intro k
        rw [abs_mul, abs_pow]
        calc
          |s| ^ (k + 1) * |c (k + 1 + m)|
              ≤ |s| ^ (k + 1) * (C * B ^ (k + 1 + m)) :=
            mul_le_mul_of_nonneg_left (hck _) (pow_nonneg (abs_nonneg s) _)
          _ = (|s| * C * B ^ (m + 1)) * (|s| * B) ^ k := by
            rw [show k + 1 + m = (m + 1) + k by omega, pow_succ', pow_add, mul_pow]
            ring
          _ ≤ (|s| * C * B ^ (m + 1)) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsB k) (by positivity)
      rw [← abs_neg (c m), ← hdiv.tsum_eq, ← htsum]
      have hsum_abs : Summable (fun k : ℕ => ‖s ^ (k + 1) * c (k + 1 + m)‖) :=
        hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k =>
          by simpa [Real.norm_eq_abs] using hle_term k)
      have h1 : |∑' k : ℕ, s ^ (k + 1) * c (k + 1 + m)| ≤ ∑' k : ℕ, ‖s ^ (k + 1) * c (k + 1 + m)‖ :=
        by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_abs
      exact h1.trans (hsum_abs.tsum_le_tsum (fun k =>
        by simpa [Real.norm_eq_abs] using hle_term k) hgeom)
    by_contra hne
    have hcm : 0 < |c m| := abs_pos.mpr hne
    let s : ℝ := min (ρ / 2) (|c m| / (2 * (2 * C * B ^ (m + 1) + 1)))
    have hs_pos : 0 < s := by positivity
    have hs_lt : |s| < ρ := by
      rw [abs_of_pos hs_pos]
      exact (min_le_left _ _).trans_lt (by linarith)
    have h1 := hshift s hs_pos.ne' hs_lt
    rw [abs_of_pos hs_pos] at h1
    have h2 : s ≤ |c m| / (2 * (2 * C * B ^ (m + 1) + 1)) := min_le_right _ _
    have h3 : s * (2 * C * B ^ (m + 1)) < |c m| := by
      have hd : 0 < 2 * C * B ^ (m + 1) + 1 := by positivity
      calc
        s * (2 * C * B ^ (m + 1)) ≤ s * (2 * C * B ^ (m + 1) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
        _ ≤ (|c m| / (2 * (2 * C * B ^ (m + 1) + 1))) * (2 * C * B ^ (m + 1) + 1) :=
          mul_le_mul_of_nonneg_right h2 hd.le
        _ = |c m| / 2 := by field_simp [hd.ne']
        _ < |c m| := by linarith
    linarith
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih => exact hstep k ih

lemma measurable_powerSeries_coeff {X : Type*} [MeasurableSpace X]
    {F : ℝ → X → ℝ} {c : ℕ → X → ℝ} {t₁ r C B : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (hB : 0 < B)
    (hF_meas : ∀ t : ℝ, |t - t₁| < r → Measurable (F t))
    (hbd : ∀ k x, |c k x| ≤ C * B ^ k)
    (hsum : ∀ t : ℝ, |t - t₁| < r → ∀ x : X, HasSum (fun k => (t - t₁) ^ k * c k x) (F t x)) :
    ∀ k : ℕ, Measurable (c k) := by
  let ρ : ℝ := min (r / 2) (B⁻¹ / 2)
  have hρ : 0 < ρ := lt_min (half_pos hr) (by positivity)
  let δ : ℕ → ℝ := fun l => ρ / ((l + 2 : ℕ) : ℝ)
  have hδ_pos : ∀ l, 0 < δ l := fun l => by dsimp [δ]; positivity
  have hδ_lt_ρ : ∀ l, δ l < ρ := fun l =>
    div_lt_self hρ (by exact_mod_cast (show 1 < l + 2 by omega))
  have hδ_lt_r : ∀ l, |(t₁ + δ l) - t₁| < r := fun l => by
    rw [add_sub_cancel_left, abs_of_pos (hδ_pos l)]
    exact (hδ_lt_ρ l).trans (min_le_left _ _ |>.trans_lt (by linarith))
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun l : ℕ => ((l + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)
      exact this.congr fun l => by dsimp [Function.comp]; push_cast; ring
    simpa [δ, div_eq_mul_inv] using h1.const_mul ρ
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let approx : ℕ → X → ℝ := fun l x =>
      (F (t₁ + δ l) x - ∑ j ∈ Finset.range k, (δ l) ^ j * c j x) / (δ l) ^ k
    have hap_meas : ∀ l, Measurable (approx l) := fun l =>
      ((hF_meas (t₁ + δ l) (hδ_lt_r l)).sub
        (Finset.measurable_sum (Finset.range k) fun j hj =>
          (ih j (Finset.mem_range.mp hj)).const_mul _)).div_const _
    refine measurable_of_tendsto_metrizable hap_meas (tendsto_pi_nhds.mpr fun x => ?_)
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    let K₀ : ℝ := 2 * C * B ^ (k + 1)
    obtain ⟨L₀, hL₀⟩ := Metric.tendsto_atTop.mp hδ_tend (ε / (K₀ + 1)) (by positivity)
    refine ⟨L₀, fun l hl => ?_⟩
    have hdl : δ l < ε / (K₀ + 1) := by
      simpa [Real.dist_eq, abs_of_pos (hδ_pos l)] using hL₀ l hl
    have hs := hsum (t₁ + δ l) (hδ_lt_r l) x
    simp only [add_sub_cancel_left] at hs
    rw [← hasSum_nat_add_iff' k] at hs
    rw [← hasSum_nat_add_iff' 1] at hs
    simp only [Finset.sum_range_one, zero_add] at hs
    have hdk_ne : (δ l) ^ k ≠ 0 := (pow_pos (hδ_pos l) k).ne'
    have hdiff : HasSum (fun m : ℕ => (δ l) ^ (m + 1) * c (m + 1 + k) x)
        (approx l x - c k x) := by
      have hmul := hs.mul_left ((δ l) ^ k)⁻¹
      have h1 : HasSum (fun m : ℕ => (δ l) ^ (m + 1) * c (m + 1 + k) x)
          (((δ l) ^ k)⁻¹ * (F (t₁ + δ l) x - ∑ i ∈ Finset.range k, (δ l) ^ i * c i x -
            (δ l) ^ k * c k x)) :=
        hmul.congr_fun fun m => by
          have hpe : (δ l) ^ (m + 1 + k) = (δ l) ^ k * (δ l) ^ (m + 1) := by
            rw [add_comm, pow_add]
          rw [hpe, mul_assoc ((δ l) ^ k), inv_mul_cancel_left₀ hdk_ne]
      have hrhs : ((δ l) ^ k)⁻¹ *
          (F (t₁ + δ l) x - ∑ i ∈ Finset.range k, (δ l) ^ i * c i x - (δ l) ^ k * c k x) =
          approx l x - c k x := by
        dsimp [approx]
        field_simp [hdk_ne]
      rwa [hrhs] at h1
    have hdB : δ l * B ≤ 1 / 2 := by
      have : δ l ≤ B⁻¹ / 2 := (hδ_lt_ρ l).le.trans (min_le_right _ _)
      calc
        δ l * B ≤ (B⁻¹ / 2) * B := mul_le_mul_of_nonneg_right this hB.le
        _ = 1 / 2 := by field_simp [hB.ne']
    have hgeom : Summable (fun m : ℕ => (δ l * C * B ^ (k + 1)) * (1 / 2 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_m : ∀ m : ℕ, |(δ l) ^ (m + 1) * c (m + 1 + k) x| ≤
        (δ l * C * B ^ (k + 1)) * (1 / 2 : ℝ) ^ m := fun m => by
      rw [abs_mul, abs_pow, abs_of_pos (hδ_pos l)]
      calc
        (δ l) ^ (m + 1) * |c (m + 1 + k) x|
            ≤ (δ l) ^ (m + 1) * (C * B ^ (m + 1 + k)) :=
          mul_le_mul_of_nonneg_left (hbd _ x) (pow_nonneg (hδ_pos l).le _)
        _ = (δ l * C * B ^ (k + 1)) * (δ l * B) ^ m := by
          rw [show m + 1 + k = (k + 1) + m by omega, pow_succ', pow_add, mul_pow]
          ring
        _ ≤ (δ l * C * B ^ (k + 1)) * (1 / 2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdB m) (by positivity)
    have habs : |approx l x - c k x| ≤ δ l * K₀ := by
      rw [← hdiff.tsum_eq]
      have hts : ∑' m : ℕ, (δ l * C * B ^ (k + 1)) * (1 / 2 : ℝ) ^ m = δ l * K₀ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        dsimp [K₀]
        ring
      rw [← hts]
      have hsum_abs : Summable (fun m : ℕ => ‖(δ l) ^ (m + 1) * c (m + 1 + k) x‖) :=
        hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m =>
          by simpa [Real.norm_eq_abs] using hle_m m)
      have hnt : |∑' m : ℕ, (δ l) ^ (m + 1) * c (m + 1 + k) x| ≤
          ∑' m : ℕ, ‖(δ l) ^ (m + 1) * c (m + 1 + k) x‖ := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_abs
      exact hnt.trans (hsum_abs.tsum_le_tsum (fun m =>
        by simpa [Real.norm_eq_abs] using hle_m m) hgeom)
    rw [Real.dist_eq]
    have hK0_pos : 0 < K₀ + 1 := by dsimp [K₀]; positivity
    calc
      |approx l x - c k x| ≤ δ l * K₀ := habs
      _ ≤ δ l * (K₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) (hδ_pos l).le
      _ < (ε / (K₀ + 1)) * (K₀ + 1) := mul_lt_mul_of_pos_right hdl hK0_pos
      _ = ε := div_mul_cancel₀ ε hK0_pos.ne'

/-- Discrete-topology copy of `X` so `Disc X →ᵇ A` is the unital Banach algebra `ℓ^∞(X; A)`. -/
structure Disc (X : Type*) where
  val : X

instance instTopDisc (X : Type*) : TopologicalSpace (Disc X) := ⊥

instance instDiscreteDisc (X : Type*) : DiscreteTopology (Disc X) := ⟨rfl⟩

/-- Analyticity of `s ↦ (x ↦ √(1 + s x))` near `0` in `ℓ^∞(X; ℝ)`. -/
lemma analyticAt_sqrtOneAdd_bounded (X : Type*) :
    ∃ F : (Disc X →ᵇ ℝ) → (Disc X →ᵇ ℝ),
      AnalyticAt ℝ F 0 ∧
      ∀ s : Disc X →ᵇ ℝ, ‖s‖ < 1 → ∀ x : Disc X, F s x = Real.sqrt (1 + s x) := by
  let A := Disc X →ᵇ ℝ
  let lc : ℕ → ℝ
    | 0 => 0
    | m + 1 => (-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)
  have hlc_le : ∀ k : ℕ, |lc k| ≤ 1 := by
    intro k
    cases k with
    | zero => simp [lc]
    | succ m =>
      simp only [lc, abs_div, abs_pow, abs_neg, abs_one, one_pow]
      refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast (show 1 ≤ m + 1 by omega)
  let pL : FormalMultilinearSeries ℝ A A := FormalMultilinearSeries.ofScalars A lc
  have hpL_rad : (1 : ℝ≥0∞) ≤ pL.radius := by
    have h1 : ENNReal.ofReal 1 ≤ pL.radius := by
      refine pL.le_radius_of_bound (max ‖(1 : A)‖ 1) fun k => ?_
      simp only [Real.toNNReal_one, NNReal.coe_one, one_pow, mul_one]
      have hle : ‖pL k‖ ≤ |lc k| * max ‖(1 : A)‖ 1 := by
        refine (pL k).opNorm_le_bound
          (M := |lc k| * max ‖(1 : A)‖ 1) (mul_nonneg (abs_nonneg _) (by positivity)) fun v => ?_
        have hpL_eq : pL k v = lc k • ∏ i : Fin k, v i := by
          change lc k • (List.ofFn v).prod = lc k • ∏ i : Fin k, v i
          rw [List.prod_ofFn]
        rw [hpL_eq, norm_smul, Real.norm_eq_abs, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (lc k))
        by_cases hk0 : k = 0
        · subst hk0
          simp
        · have : NeZero k := ⟨hk0⟩
          have hprod_s : ∀ t : Finset (Fin k), t.Nonempty →
              ‖∏ i ∈ t, v i‖ ≤ ∏ i ∈ t, ‖v i‖ := fun t ht => by
            induction ht using Finset.Nonempty.cons_induction with
            | singleton _ => simp
            | cons _ _ _ _ ih =>
              rw [Finset.prod_cons, Finset.prod_cons]
              exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
          have hprod : ‖∏ i : Fin k, v i‖ ≤ ∏ i : Fin k, ‖v i‖ :=
            hprod_s Finset.univ Finset.univ_nonempty
          calc
            ‖∏ i : Fin k, v i‖ ≤ 1 * ∏ i : Fin k, ‖v i‖ := by linarith
            _ ≤ max ‖(1 : A)‖ 1 * ∏ i : Fin k, ‖v i‖ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _)
                (Finset.prod_nonneg fun i _ => norm_nonneg _)
      calc
        ‖pL k‖ ≤ |lc k| * max ‖(1 : A)‖ 1 := hle
        _ ≤ 1 * max ‖(1 : A)‖ 1 := mul_le_mul_of_nonneg_right (hlc_le k) (by positivity)
        _ = max ‖(1 : A)‖ 1 := one_mul _
    simpa using h1
  let logF : A → A := fun s => ∑' k : ℕ, lc k • s ^ k
  have hlog_ana : AnalyticAt ℝ logF 0 := by
    refine ⟨pL, ⟨1, hpL_rad, zero_lt_one, fun {s} hs => ?_⟩⟩
    have hs1 : ‖s‖ < 1 := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] at hs
      exact_mod_cast hs
    have hsum : Summable (fun k : ℕ => lc k • s ^ k) := by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (norm_nonneg s) hs1).mul_left (max ‖(1 : A)‖ 1)) fun k => ?_
      rw [norm_smul, Real.norm_eq_abs]
      have hpw : ‖s ^ k‖ ≤ max ‖(1 : A)‖ 1 * ‖s‖ ^ k := by
        cases k with
        | zero => simp
        | succ m =>
          calc
            ‖s ^ (m + 1)‖ ≤ 1 * ‖s‖ ^ (m + 1) := by simpa using norm_pow_le' s (Nat.succ_pos m)
            _ ≤ max ‖(1 : A)‖ 1 * ‖s‖ ^ (m + 1) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg s) _)
      calc
        |lc k| * ‖s ^ k‖ ≤ 1 * (max ‖(1 : A)‖ 1 * ‖s‖ ^ k) :=
          mul_le_mul (hlc_le k) hpw (norm_nonneg _) zero_le_one
        _ = max ‖(1 : A)‖ 1 * ‖s‖ ^ k := one_mul _
    rw [zero_add]
    have hterm : (fun k : ℕ => pL k fun _ => s) = fun k : ℕ => lc k • s ^ k := by
      ext k
      simp [pL, FormalMultilinearSeries.ofScalars]
    rw [hterm]
    exact hsum.hasSum
  have hlog0 : logF 0 = 0 := by
    dsimp [logF]
    convert tsum_zero with k
    cases k <;> simp [lc]
  let F : A → A := fun s => NormedSpace.exp ((1 / 2 : ℝ) • logF s)
  have hexp_ana : AnalyticAt ℝ (NormedSpace.exp : A → A) 0 :=
    NormedSpace.exp_analytic (0 : A)
  have hhalf_ana : AnalyticAt ℝ (fun s : A => (1 / 2 : ℝ) • logF s) 0 :=
    (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ A).analyticAt (logF 0)).comp hlog_ana
  have hF_ana : AnalyticAt ℝ F 0 :=
    AnalyticAt.comp (NormedSpace.exp_analytic ((1 / 2 : ℝ) • logF 0)) hhalf_ana
  refine ⟨F, hF_ana, fun s hs x => ?_⟩
  let evAlg : A →ₐ[ℝ] ℝ :=
    { toFun := fun g => g x
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hev_cont : Continuous evAlg := (BoundedContinuousFunction.evalCLM ℝ x).continuous
  have hsx : |s x| < 1 := (BoundedContinuousFunction.norm_coe_le_norm s x).trans_lt hs
  have hsum_A : Summable (fun k : ℕ => lc k • s ^ k) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg s) hs).mul_left (max ‖(1 : A)‖ 1)) fun k => ?_
    rw [norm_smul, Real.norm_eq_abs]
    cases k with
    | zero => simp [lc]
    | succ m =>
      calc
        |lc (m + 1)| * ‖s ^ (m + 1)‖ ≤ 1 * ‖s‖ ^ (m + 1) :=
          mul_le_mul (hlc_le (m + 1)) (norm_pow_le' s (Nat.succ_pos m)) (norm_nonneg _) zero_le_one
        _ ≤ max ‖(1 : A)‖ 1 * ‖s‖ ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg s) _)
  have hlog_val : (logF s) x = Real.log (1 + s x) := by
    have h1 : HasSum (fun k : ℕ => lc k * (s x) ^ k) ((logF s) x) := by
      have := hsum_A.hasSum.map evAlg.toAddMonoidHom hev_cont
      refine this.congr_fun fun k => ?_
      change (lc k • s ^ k) x = lc k * (s x) ^ k
      have hpw : ∀ m : ℕ, (s ^ m) x = (s x) ^ m := fun m => map_pow evAlg s m
      simp [hpw]
    rw [← hasSum_nat_add_iff' 1] at h1
    simp only [Finset.sum_range_one, lc, zero_mul, sub_zero] at h1
    have h2 := Real.hasSum_pow_div_log_of_abs_lt_one (x := -(s x)) (by simpa using hsx)
    have h2' : HasSum (fun m : ℕ => lc (m + 1) * (s x) ^ (m + 1)) (Real.log (1 + s x)) := by
      have := h2.neg
      rw [neg_neg, sub_neg_eq_add] at this
      refine this.congr_fun fun m => ?_
      dsimp [lc]
      rw [neg_pow (s x) (m + 1), pow_succ (-1 : ℝ) m]
      push_cast
      ring
    exact h1.unique h2'
  have hexp_val : F s x = NormedSpace.exp (evAlg ((1 / 2 : ℝ) • logF s)) :=
    by
    exact NormedSpace.map_exp evAlg hev_cont ((1 / 2 : ℝ) • logF s)
  have hpos : 0 < 1 + s x := by linarith [(abs_lt.mp hsx).1]
  rw [hexp_val, ← Real.exp_eq_exp_ℝ]
  change Real.exp ((1 / 2 : ℝ) * (logF s) x) = Real.sqrt (1 + s x)
  rw [hlog_val, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, mul_comm]

/-- Uniform pointwise power-series expansion of `volRatio (g t₁ x) (g t x) * cometric (g t x) α β`
around any `t₁ ∈ I`. -/
noncomputable def scalarBMatCLM (n : ℕ) [NeZero n] (M : Type*) :
    let : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
    let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
    (Disc M →ᵇ ℝ) →L[ℝ] (Disc M →ᵇ Matrix (Fin n) (Fin n) ℝ) := by
  let : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
  have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_def]
    have hs : Finset.univ.sup (fun i : Fin n =>
        ∑ j : Fin n, ‖(1 : Matrix (Fin n) (Fin n) ℝ) i j‖₊) ≤ 1 :=
      Finset.sup_le fun i _ => by
        rw [Finset.sum_eq_single i (fun j _ hji => by simp [Matrix.one_apply_ne hji.symm])
          (fun hi => False.elim (hi (Finset.mem_univ i)))]
        simp
    exact_mod_cast hs
  exact LinearMap.mkContinuous
    { toFun := fun g => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x => g x • (1 : Matrix (Fin n) (Fin n) ℝ)) continuous_of_discreteTopology ‖g‖
        (fun x => by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans
            (BoundedContinuousFunction.norm_coe_le_norm g x))
      map_add' := fun f₁ f₂ => by
        ext x i j
        change (f₁ x + f₂ x) * (1 : Matrix (Fin n) (Fin n) ℝ) i j =
          f₁ x * (1 : Matrix (Fin n) (Fin n) ℝ) i j + f₂ x * (1 : Matrix (Fin n) (Fin n) ℝ) i j
        ring
      map_smul' := fun c f₁ => by
        ext x i j
        change (c * f₁ x) * (1 : Matrix (Fin n) (Fin n) ℝ) i j =
          c * (f₁ x * (1 : Matrix (Fin n) (Fin n) ℝ) i j)
        ring }
    1
    (fun g => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr fun x => by
        change ‖g x • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ ‖g‖
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans
          (BoundedContinuousFunction.norm_coe_le_norm g x))

lemma analyticAt_bmatDet (n : ℕ) [NeZero n] (M : Type*)
    (hentry : let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
      ∀ (P : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n), |P i j| ≤ ‖P‖)
    {Mser : let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
      ℝ → Disc M →ᵇ Matrix (Fin n) (Fin n) ℝ} {t₁ : ℝ}
    (hM_ana : let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
      let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
      AnalyticAt ℝ Mser t₁) :
    ∃ detSer : ℝ → Disc M →ᵇ ℝ,
      AnalyticAt ℝ detSer t₁ ∧ ∀ (t : ℝ) (x : Disc M), detSer t x = (Mser t x).det := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
  let BReal := Disc M →ᵇ ℝ
  let entry (i j : Fin n) : (Disc M →ᵇ Matrix (Fin n) (Fin n) ℝ) →L[ℝ] BReal :=
    LinearMap.mkContinuous
      { toFun := fun F => BoundedContinuousFunction.ofNormedAddCommGroup
          (fun x => F x i j) continuous_of_discreteTopology ‖F‖
          (fun x => by
            rw [Real.norm_eq_abs]
            exact (hentry (F x) i j).trans (BoundedContinuousFunction.norm_coe_le_norm F x))
        map_add' := fun _ _ => by ext x; rfl
        map_smul' := fun _ _ => by ext x; rfl } 1
      (fun F => by
        rw [one_mul]
        exact (BoundedContinuousFunction.norm_le (norm_nonneg F)).mpr fun x =>
          (hentry (F x) i j).trans (BoundedContinuousFunction.norm_coe_le_norm F x))
  let detSer : ℝ → BReal := fun t =>
    ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) •
      ∏ i : Fin n, entry (σ i) i (Mser t)
  have hprod : ∀ (S : Finset (Fin n)) (f : Fin n → ℝ → BReal),
      (∀ i ∈ S, AnalyticAt ℝ (f i) t₁) → AnalyticAt ℝ (fun t => ∏ i ∈ S, f i t) t₁ := by
    intro S f; classical
    induction S using Finset.induction_on with
    | empty => intro _; simpa using (analyticAt_const (v := (1 : BReal)))
    | @insert i S hi ih =>
      intro hf; simp_rw [Finset.prod_insert hi]
      exact (hf i (Finset.mem_insert_self i S)).mul
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
  have hsum : ∀ (S : Finset (Equiv.Perm (Fin n))) (f : Equiv.Perm (Fin n) → ℝ → BReal),
      (∀ i ∈ S, AnalyticAt ℝ (f i) t₁) → AnalyticAt ℝ (fun t => ∑ i ∈ S, f i t) t₁ := by
    intro S f; classical
    induction S using Finset.induction_on with
    | empty => intro _; simpa using (analyticAt_const (v := (0 : BReal)))
    | @insert i S hi ih =>
      intro hf; simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i S)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
  refine ⟨detSer, hsum Finset.univ _ fun σ _ =>
    ((((Equiv.Perm.sign σ : ℤ) : ℝ) • ContinuousLinearMap.id ℝ BReal).analyticAt _).comp
      (hprod Finset.univ (fun i t => entry (σ i) i (Mser t)) fun i _ =>
        ((entry (σ i) i).analyticAt (Mser t₁)).comp hM_ana), fun t x => ?_⟩
  let evAlg : BReal →ₐ[ℝ] ℝ :=
    { toFun := fun g => g x, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  change evAlg (detSer t) = (Mser t x).det
  simp only [detSer, map_sum, map_smul, map_prod, smul_eq_mul, Matrix.det_apply,
    Units.smul_def, zsmul_eq_mul]
  exact Finset.sum_congr rfl fun σ _ => by congr 1

lemma uniform_stress_powerSeries (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] {I : Set ℝ} (hI : IsOpen I)
    {g : ℝ → TangentBilin n M} (hg : IsAnalyticRiemannianFamily n I g)
    {t₁ : ℝ} (ht₁ : t₁ ∈ I) :
    ∃ (r₁ C₁ B₁ : ℝ)
      (ψ : ℕ → ∀ x : M,
        (TangentSpace (𝓡∂ n) x →L[ℝ] ℝ) → (TangentSpace (𝓡∂ n) x →L[ℝ] ℝ) → ℝ),
      0 < r₁ ∧ 0 ≤ C₁ ∧ 0 < B₁ ∧
      (∀ t : ℝ, |t - t₁| < r₁ → t ∈ I) ∧
      (∀ (k : ℕ) (x : M) (α β : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ),
        |ψ k x α β| ≤
          C₁ * B₁ ^ k *
            Real.sqrt (cometric (g t₁ x) α α) *
            Real.sqrt (cometric (g t₁ x) β β)) ∧
      ∀ t : ℝ, |t - t₁| < r₁ → ∀ (x : M) (α β : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ),
        HasSum (fun k : ℕ => (t - t₁) ^ k * ψ k x α β)
          (volRatio (g t₁ x) (g t x) * cometric (g t x) α β) := by
  let : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
  let Mat := Matrix (Fin n) (Fin n) ℝ
  let BMat := Disc M →ᵇ Mat
  let BReal := Disc M →ᵇ ℝ
  obtain ⟨rI, hrI, hballI⟩ := Metric.isOpen_iff.mp hI t₁ ht₁
  obtain ⟨r₀, C₀, B₀, a, hr₀, hC₀, hB₀, ha_bd, ha_sum⟩ := hg.2 t₁ ht₁
  let r_in : ℝ := min r₀ rI
  have hr_in : 0 < r_in := lt_min hr₀ hrI
  have hq₁ : ∀ x : M, IsInnerProductBilin (g t₁ x) := (hg.1 t₁ ht₁).1
  let b : ∀ x : M, Fin n → TangentSpace (𝓡∂ n) x :=
    fun x => Classical.choose (exists_q_onb n (hq₁ x))
  have hb_orth : ∀ x i j, g t₁ x (b x i) (b x j) = if i = j then 1 else 0 :=
    fun x => (Classical.choose_spec (exists_q_onb n (hq₁ x))).1
  have hb_span : ∀ x v, v = ∑ i : Fin n, g t₁ x v (b x i) • b x i :=
    fun x => (Classical.choose_spec (exists_q_onb n (hq₁ x))).2
  have hb_unit : ∀ x i, Real.sqrt (g t₁ x (b x i) (b x i)) = 1 := fun x i => by
    simp [hb_orth]
  have hmat_norm_le : ∀ (P : Mat) (L : ℝ), 0 ≤ L → (∀ i j, |P i j| ≤ L) → ‖P‖ ≤ (n : ℝ) * L := by
    intro P L hL hP
    rw [Matrix.linfty_opNorm_def]
    let Lnn : ℝ≥0 := ⟨L, hL⟩
    have hsup : Finset.univ.sup (fun i : Fin n => ∑ j : Fin n, ‖P i j‖₊) ≤ (n : ℝ≥0) * Lnn := by
      refine Finset.sup_le fun i _ => ?_
      calc
        ∑ j : Fin n, ‖P i j‖₊ ≤ ∑ _j : Fin n, Lnn :=
          Finset.sum_le_sum fun j _ => NNReal.coe_le_coe.mp (by
            have := hP i j
            rwa [← Real.norm_eq_abs] at this)
        _ = (n : ℝ≥0) * Lnn := by simp
    exact_mod_cast hsup
  have hentry_le : ∀ (P : Mat) (i j : Fin n), |P i j| ≤ ‖P‖ := by
    intro P i j
    rw [Matrix.linfty_opNorm_def]
    have h1 : ‖P i j‖₊ ≤ ∑ l : Fin n, ‖P i l‖₊ :=
      Finset.single_le_sum (f := fun l : Fin n => ‖P i l‖₊) (fun l _ => bot_le) (Finset.mem_univ j)
    have h2 : ∑ l : Fin n, ‖P i l‖₊ ≤ Finset.univ.sup (fun r => ∑ l : Fin n, ‖P r l‖₊) :=
      Finset.le_sup (f := fun r : Fin n => ∑ l : Fin n, ‖P r l‖₊) (Finset.mem_univ i)
    exact_mod_cast h1.trans h2
  let Ak : ℕ → BMat := fun k =>
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Disc M => fun i j : Fin n => a k x.val (b x.val i) (b x.val j))
      continuous_of_discreteTopology
      ((n : ℝ) * (C₀ * B₀ ^ k))
      (fun x => hmat_norm_le _ (C₀ * B₀ ^ k) (by positivity) fun i j => by
        have hbd := ha_bd k x.val (b x.val i) (b x.val j)
        have hbd' := hbd; simp only [hb_unit, mul_one] at hbd'; exact hbd')
  have hAk_norm : ∀ k : ℕ, ‖Ak k‖ ≤ ((n : ℝ) * C₀) * B₀ ^ k := fun k => by
    rw [mul_assoc]
    exact (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x =>
      hmat_norm_le _ (C₀ * B₀ ^ k) (by positivity) fun i j => by
        have hbd := ha_bd k x.val (b x.val i) (b x.val j)
        have hbd' := hbd; simp only [hb_unit, mul_one] at hbd'; exact hbd'
  let Mser : ℝ → BMat := fun t => ∑' k : ℕ, (t - t₁) ^ k • Ak k
  let r_m : ℝ := min r_in (B₀⁻¹ / 2)
  have hr_m : 0 < r_m := lt_min hr_in (by positivity)
  have hM_hasSum : ∀ t : ℝ, |t - t₁| < r_m → HasSum (fun k => (t - t₁) ^ k • Ak k) (Mser t) := by
    intro t ht
    have hsB : |t - t₁| * B₀ ≤ 1 / 2 := by
      calc
        |t - t₁| * B₀ ≤ (B₀⁻¹ / 2) * B₀ :=
          mul_le_mul_of_nonneg_right (ht.le.trans (min_le_right _ _)) hB₀.le
        _ = 1 / 2 := by field_simp [hB₀.ne']
    refine (Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (r := (1 /
        2 : ℝ)) (by norm_num) (by norm_num)).mul_left ((n : ℝ) * C₀))
      fun k => ?_).hasSum
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    calc
      |t - t₁| ^ k * ‖Ak k‖ ≤ |t - t₁| ^ k * (((n : ℝ) * C₀) * B₀ ^ k) :=
        mul_le_mul_of_nonneg_left (hAk_norm k) (pow_nonneg (abs_nonneg _) k)
      _ = ((n : ℝ) * C₀) * (|t - t₁| * B₀) ^ k := by rw [mul_pow]; ring
      _ ≤ ((n : ℝ) * C₀) * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsB k) (by positivity)
  have hM_ana : AnalyticAt ℝ Mser t₁ :=
    analyticAt_of_powerSeries_bound hr_m (by positivity) hB₀ hAk_norm hM_hasSum
  have hM_eval : ∀ t : ℝ, |t - t₁| < r_m → ∀ (x : Disc M) (i j : Fin n),
      Mser t x i j = g t x.val (b x.val i) (b x.val j) := by
    intro t ht x i j
    have htI : t ∈ I := hballI (by
      rw [Metric.mem_ball, Real.dist_eq]
      exact ht.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have htr₀ : |t - t₁| < r₀ := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    let proj : BMat →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun F => F x i j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        1
        (fun F => by
          rw [one_mul, Real.norm_eq_abs]
          exact (hentry_le (F x) i j).trans (BoundedContinuousFunction.norm_coe_le_norm F x))
    have h1 : HasSum (fun k => (t - t₁) ^ k * a k x.val (b x.val i) (b x.val j)) (Mser t x i j) :=
      (hM_hasSum t ht).map proj.toAddMonoidHom proj.continuous
    exact h1.unique (ha_sum t htI htr₀ x.val (b x.val i) (b x.val j))
  have hM_t₁ : Mser t₁ = 1 := by
    ext x i j
    rw [hM_eval t₁ (by simpa using hr_m) x i j, hb_orth]
    exact (Matrix.one_apply (i := i) (j := j)).symm
  have hinv_ana : AnalyticAt ℝ (fun t => Ring.inverse (Mser t)) t₁ := by
    have h1 := analyticAt_inverse (𝕜 := ℝ) (1 : BMatˣ)
    exact (show AnalyticAt ℝ (Ring.inverse : BMat → BMat) (Mser t₁) by simpa [hM_t₁] using h1).comp
      hM_ana
  obtain ⟨detSer, hdet_ana, hdet_eval⟩ := analyticAt_bmatDet n M hentry_le hM_ana
  have hdet_t₁ : detSer t₁ = 1 := by
    ext x
    rw [hdet_eval, hM_t₁]
    change (1 : Mat).det = 1
    exact Matrix.det_one
  obtain ⟨sqrtF, hsqrt_ana, hsqrt_eval⟩ := analyticAt_sqrtOneAdd_bounded M
  let scalarToMat : BReal →L[ℝ] BMat := scalarBMatCLM n M
  let subDet : ℝ → BReal := fun t => detSer t - 1
  have hsubDet_ana : AnalyticAt ℝ subDet t₁ := hdet_ana.sub analyticAt_const
  have hsubDet_0 : subDet t₁ = 0 := by simp [subDet, hdet_t₁]
  let Kser : ℝ → BMat := fun t => scalarToMat (sqrtF (subDet t)) * Ring.inverse (Mser t)
  have hK_ana : AnalyticAt ℝ Kser t₁ :=
    ((scalarToMat.analyticAt _).comp ((hsubDet_0 ▸ hsqrt_ana).comp hsubDet_ana)).mul hinv_ana
  obtain ⟨rK, CK, BK, Kk, hrK, hCK, hBK, hKk_bd, hKk_sum⟩ :=
    powerSeries_bound_of_analyticAt hK_ana
  obtain ⟨r_u1, hr_u1, hu1⟩ := Metric.continuousAt_iff.mp hM_ana.continuousAt 1 zero_lt_one
  obtain ⟨r_u2, hr_u2, hu2⟩ := Metric.continuousAt_iff.mp hsubDet_ana.continuousAt 1 zero_lt_one
  let r₁ : ℝ := min (min r_m rK) (min r_u1 r_u2)
  have hr₁ : 0 < r₁ := lt_min (lt_min hr_m hrK) (lt_min hr_u1 hr_u2)
  have hK_eval : ∀ t : ℝ, |t - t₁| < r₁ → ∀ (x : M) (i j : Fin n),
      Kser t ⟨x⟩ i j =
        volRatio (g t₁ x) (g t x) *
          (Matrix.of fun r s : Fin n => g t x (b x r) (b x s))⁻¹ i j := by
    intro t ht x i j
    have htm : |t - t₁| < r_m := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have htu1 : |t - t₁| < r_u1 := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have htu2 : |t - t₁| < r_u2 := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hnormM : ‖Mser t - 1‖ < 1 := by
      have := hu1 (by rwa [Real.dist_eq])
      rwa [hM_t₁, dist_eq_norm] at this
    have hunitM : IsUnit (Mser t) := by
      have hu := isUnit_one_sub_of_norm_lt_one (x := 1 - Mser t)
        (by rwa [norm_sub_rev])
      simpa using hu
    obtain ⟨uM, huM⟩ := hunitM
    have hinv_mul : Mser t * Ring.inverse (Mser t) = 1 := by
      rw [← huM, Ring.inverse_unit]
      exact uM.mul_inv
    have hinv_x : Ring.inverse (Mser t) ⟨x⟩ = (Mser t ⟨x⟩)⁻¹ := by
      have hmx : Mser t ⟨x⟩ * Ring.inverse (Mser t) ⟨x⟩ = 1 :=
        congr_arg (fun F : BMat => F ⟨x⟩) hinv_mul
      have hdet_u : IsUnit (Mser t ⟨x⟩).det := by
        have := congr_arg Matrix.det hmx
        rw [Matrix.det_mul, Matrix.det_one] at this
        exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, zero_mul] at this; exact zero_ne_one this
      have hmul := congr_arg ((Mser t ⟨x⟩)⁻¹ * ·) hmx
      rwa [← Matrix.mul_assoc, (Mser t ⟨x⟩).nonsing_inv_mul hdet_u, Matrix.one_mul,
        Matrix.mul_one] at hmul
    have hnormD : ‖subDet t‖ < 1 := by
      have := hu2 (by rwa [Real.dist_eq])
      rwa [hsubDet_0, dist_zero_right] at this
    have hsq_x : sqrtF (subDet t) ⟨x⟩ = Real.sqrt (Mser t ⟨x⟩).det := by
      rw [hsqrt_eval (subDet t) hnormD ⟨x⟩]
      change Real.sqrt (1 + (detSer t ⟨x⟩ - 1)) = _
      rw [add_sub_cancel, hdet_eval]
    have hMx : Mser t ⟨x⟩ = Matrix.of (fun r s : Fin n => g t x (b x r) (b x s)) := by
      ext r s
      exact hM_eval t htm ⟨x⟩ r s
    have hvr_x : volRatio (g t₁ x) (g t x) = Real.sqrt (Mser t ⟨x⟩).det := by
      have hvd : volRatio (g t₁ x) (g t x) =
          Real.sqrt (Matrix.of fun r s : Fin n => g t x (b x r) (b x s)).det := dif_pos (hq₁ x)
      rw [hvd, ← hMx]
    have hK_def : Kser t ⟨x⟩ = (sqrtF (subDet t) ⟨x⟩ • (1 : Mat)) * Ring.inverse (Mser t) ⟨x⟩ := rfl
    rw [hK_def]
    rw [Algebra.smul_mul_assoc, one_mul, hsq_x, ← hvr_x, hinv_x, hMx, Matrix.smul_apply,
      smul_eq_mul]
  let ψ : ℕ → ∀ x : M,
      (TangentSpace (𝓡∂ n) x →L[ℝ] ℝ) → (TangentSpace (𝓡∂ n) x →L[ℝ] ℝ) → ℝ :=
    fun k x α β => ∑ i : Fin n, ∑ j : Fin n, Kk k ⟨x⟩ i j * α (b x i) * β (b x j)
  refine ⟨r₁, (n : ℝ) * CK, BK, ψ, hr₁, by positivity, hBK, fun t ht => ?_,
    fun k x α β => ?_, fun t ht x α β => ?_⟩
  · exact hballI (by
      rw [Metric.mem_ball, Real.dist_eq]
      exact ht.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans
        ((min_le_left _ _).trans (min_le_right _ _))))
  · have hentry : ∀ i j, |Kk k ⟨x⟩ i j| ≤ CK * BK ^ k := fun i j =>
      ((hentry_le (Kk k ⟨x⟩) i j).trans (BoundedContinuousFunction.norm_coe_le_norm
        (Kk k) ⟨x⟩)).trans
        (hKk_bd k)
    have hsum_cs : ∀ γ : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ,
        ∑ i : Fin n, |γ (b x i)| ≤ Real.sqrt (n : ℝ) * Real.sqrt (cometric (g t₁ x) γ γ) := by
      intro γ
      have hco : cometric (g t₁ x) γ γ = ∑ i : Fin n, γ (b x i) * γ (b x i) :=
        cometric_eq_sum_onb (hq₁ x) (hb_orth x) (hb_span x) γ γ
      rw [hco, ← Real.sqrt_mul (Nat.cast_nonneg n),
        ← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
        (fun i : Fin n => |γ (b x i)|)
      simpa [sq_abs, sq] using this
    calc
      |ψ k x α β| ≤ ∑ i : Fin n, ∑ j : Fin n, |Kk k ⟨x⟩ i j * α (b x i) * β (b x j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, (CK * BK ^ k) * |α (b x i)| * |β (b x j)| :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hentry i j) (abs_nonneg _)) (abs_nonneg _)
      _ = (CK * BK ^ k) * (∑ i : Fin n, |α (b x i)|) * (∑ j : Fin n, |β (b x j)|) := by
        symm
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ (CK * BK ^ k) * (Real.sqrt (n : ℝ) * Real.sqrt (cometric (g t₁ x) α α)) *
            (Real.sqrt (n : ℝ) * Real.sqrt (cometric (g t₁ x) β β)) := by
        have h1 := hsum_cs α
        have h2 := hsum_cs β
        have hc : 0 ≤ CK * BK ^ k := by positivity
        rw [mul_assoc (CK * BK ^ k), mul_assoc (CK * BK ^ k)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) hc
      _ = ((n : ℝ) * CK) * BK ^ k *
            Real.sqrt (cometric (g t₁ x) α α) * Real.sqrt (cometric (g t₁ x) β β) := by
        have hsn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg n)
        linear_combination
          (CK * BK ^ k * Real.sqrt (cometric (g t₁ x) α α) *
            Real.sqrt (cometric (g t₁ x) β β)) * hsn
  · have htK : |t - t₁| < rK := ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have htI : t ∈ I := hballI (by
      rw [Metric.mem_ball, Real.dist_eq]
      exact ht.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans
        ((min_le_left _ _).trans (min_le_right _ _))))
    have hij_sum : ∀ i j : Fin n,
        HasSum (fun k => ((t - t₁) ^ k * Kk k ⟨x⟩ i j) * α (b x i) * β (b x j))
          (Kser t ⟨x⟩ i j * α (b x i) * β (b x j)) := by
      intro i j
      let proj : BMat →L[ℝ] ℝ :=
        LinearMap.mkContinuous
          { toFun := fun F => F ⟨x⟩ i j
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
          1
          (fun F => by
            rw [one_mul, Real.norm_eq_abs]
            exact (hentry_le (F ⟨x⟩) i j).trans
              (BoundedContinuousFunction.norm_coe_le_norm F ⟨x⟩))
      exact (((hKk_sum t htK).map proj.toAddMonoidHom proj.continuous).mul_right
        (α (b x i))).mul_right (β (b x j))
    have htot : HasSum (fun k => (t - t₁) ^ k * ψ k x α β)
        (∑ i : Fin n, ∑ j : Fin n, Kser t ⟨x⟩ i j * α (b x i) * β (b x j)) := by
      have h1 := hasSum_sum fun i (_ : i ∈ Finset.univ) =>
        hasSum_sum fun j (_ : j ∈ Finset.univ) => hij_sum i j
      exact h1.congr_fun fun k => by
        dsimp only [ψ]
        simp_rw [Finset.mul_sum, mul_assoc]
    have hspan_b' : ∀ w, w ∈ Submodule.span ℝ (Set.range (b x)) := fun w => by
      rw [hb_span x w]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨_, _, hcom_t⟩ := gram_det_ratio (hq₁ x) ((hg.1 t htI).1 x)
      (hb_orth x) (hb_span x) (b x) hspan_b'
    have hrhs : ∑ i : Fin n, ∑ j : Fin n, Kser t ⟨x⟩ i j * α (b x i) * β (b x j) =
        volRatio (g t₁ x) (g t x) * cometric (g t x) α β := by
      have hct : cometric (g t x) α β = ∑ i : Fin n, ∑ j : Fin n, (Matrix.of fun r s =>
        g t x (b x r) (b x s))⁻¹ i j * α (b x i) * β (b x j) := hcom_t α β
      rw [hct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hK_eval t ht x i j]
      ring
    rw [← hrhs]; exact htot

lemma stressCoeff_bilin_symm {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] {I : Set ℝ} {g : ℝ → TangentBilin n M}
    (hg : IsAnalyticRiemannianFamily n I g) {t₁ r₁ C₁ B₁ : ℝ}
    (hr₁ : 0 < r₁) (hC₁ : 0 ≤ C₁) (hB₁ : 0 < B₁)
    (ht_in_I : ∀ t : ℝ, |t - t₁| < r₁ → t ∈ I)
    (ψ : ℕ → ∀ x : M, (TangentSpace (𝓡∂ n) x →L[ℝ] ℝ) → (TangentSpace (𝓡∂ n) x →L[ℝ] ℝ) → ℝ)
    (hψ_bd : ∀ (k : ℕ) (x : M) (α β : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ),
      |ψ k x α β| ≤ C₁ * B₁ ^ k *
        Real.sqrt (cometric (g t₁ x) α α) * Real.sqrt (cometric (g t₁ x) β β))
    (hψ_sum : ∀ t : ℝ, |t - t₁| < r₁ → ∀ (x : M) (α β : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ),
      HasSum (fun k : ℕ => (t - t₁) ^ k * ψ k x α β)
        (volRatio (g t₁ x) (g t x) * cometric (g t x) α β))
    (k : ℕ) (x : M) :
    (∀ (α β₁ β₂ : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ),
      ψ k x α (β₁ + β₂) = ψ k x α β₁ + ψ k x α β₂) ∧
    (∀ (α β₁ : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ) (c : ℝ),
      ψ k x α (c • β₁) = c * ψ k x α β₁) ∧
    (∀ (α β : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ), ψ k x α β = ψ k x β α) := by
  refine ⟨fun α β₁ β₂ => ?_, fun α β₁ c => ?_, fun α β => ?_⟩
  · let Mα := Real.sqrt (cometric (g t₁ x) α α)
    let Mβ₁ := Real.sqrt (cometric (g t₁ x) β₁ β₁)
    let Mβ₂ := Real.sqrt (cometric (g t₁ x) β₂ β₂)
    let Mβs := Real.sqrt (cometric (g t₁ x) (β₁ + β₂) (β₁ + β₂))
    exact sub_eq_zero.mp <| powerSeries_coeff_zero
      (c := fun m => ψ m x α (β₁ + β₂) - (ψ m x α β₁ + ψ m x α β₂)) hr₁
      (fun s hs => by
        have hs' : |(t₁ + s) - t₁| < r₁ := by simpa using hs
        have h1 := hψ_sum (t₁ + s) hs' x α (β₁ + β₂)
        have h2 := hψ_sum (t₁ + s) hs' x α β₁
        have h3 := hψ_sum (t₁ + s) hs' x α β₂
        have hqt := (hg.1 (t₁ + s) (ht_in_I (t₁ + s) hs')).1 x
        obtain ⟨b, ho, hsp⟩ := exists_q_onb n hqt
        have hlin : cometric (g (t₁ + s) x) α (β₁ + β₂) =
            cometric (g (t₁ + s) x) α β₁ + cometric (g (t₁ + s) x) α β₂ :=
          (cometric_eq_sum_onb hqt ho hsp α (β₁ + β₂)).trans
            ((Finset.sum_congr rfl fun i _ => mul_add (α (b i)) (β₁ (b i)) (β₂ (b i))).trans
              (Finset.sum_add_distrib.trans (congr_arg₂ (· + ·)
                (cometric_eq_sum_onb hqt ho hsp α β₁).symm
                (cometric_eq_sum_onb hqt ho hsp α β₂).symm)))
        have hsub := h1.sub (h2.add h3)
        simp only [add_sub_cancel_left, hlin, mul_add, sub_self] at hsub
        exact hsub.congr_fun fun m => by ring)
      ⟨C₁ * Mα * (Mβs + Mβ₁ + Mβ₂), B₁, by positivity, hB₁, fun m => by
        have b1 := hψ_bd m x α (β₁ + β₂)
        have b2 := hψ_bd m x α β₁
        have b3 := hψ_bd m x α β₂
        have ht1 := abs_sub (ψ m x α (β₁ + β₂)) (ψ m x α β₁ + ψ m x α β₂)
        have ht2 := abs_add_le (ψ m x α β₁) (ψ m x α β₂)
        dsimp only [Mα, Mβ₁, Mβ₂, Mβs]
        linarith⟩ k
  · let Mα := Real.sqrt (cometric (g t₁ x) α α)
    let Mβ₁ := Real.sqrt (cometric (g t₁ x) β₁ β₁)
    let Mβc := Real.sqrt (cometric (g t₁ x) (c • β₁) (c • β₁))
    exact sub_eq_zero.mp <| powerSeries_coeff_zero
      (c := fun m => ψ m x α (c • β₁) - c * ψ m x α β₁) hr₁
      (fun s hs => by
        have hs' : |(t₁ + s) - t₁| < r₁ := by simpa using hs
        have h1 := hψ_sum (t₁ + s) hs' x α (c • β₁)
        have h2 := (hψ_sum (t₁ + s) hs' x α β₁).mul_left c
        have hqt := (hg.1 (t₁ + s) (ht_in_I (t₁ + s) hs')).1 x
        obtain ⟨b, ho, hsp⟩ := exists_q_onb n hqt
        have hlin : cometric (g (t₁ + s) x) α (c • β₁) = c * cometric (g (t₁ + s) x) α β₁ :=
          (cometric_eq_sum_onb hqt ho hsp α (c • β₁)).trans
            ((Finset.sum_congr rfl fun i _ => by
              change α (b i) * (c * β₁ (b i)) = c * (α (b i) * β₁ (b i)); ring).trans
              ((Finset.mul_sum _ _ _).symm.trans
                (congr_arg (c * ·) (cometric_eq_sum_onb hqt ho hsp α β₁).symm)))
        have hsub := h1.sub h2
        rw [add_sub_cancel_left, hlin,
          show volRatio (g t₁ x) (g (t₁ + s) x) * (c * cometric (g (t₁ + s) x) α β₁) -
            c * (volRatio (g t₁ x) (g (t₁ + s) x) * cometric (g (t₁ + s) x) α β₁) = 0 by ring]
          at hsub
        exact hsub.congr_fun fun m => by ring)
      ⟨C₁ * Mα * (Mβc + |c| * Mβ₁), B₁, by positivity, hB₁, fun m => by
        have b1 := hψ_bd m x α (c • β₁)
        have b2 := mul_le_mul_of_nonneg_left (hψ_bd m x α β₁) (abs_nonneg c)
        rw [← abs_mul] at b2
        have ht1 := abs_sub (ψ m x α (c • β₁)) (c * ψ m x α β₁)
        dsimp only [Mα, Mβ₁, Mβc]
        linarith⟩ k
  · exact sub_eq_zero.mp <| powerSeries_coeff_zero (c := fun m => ψ m x α β - ψ m x β α) hr₁
      (fun s hs => by
        have hs' : |(t₁ + s) - t₁| < r₁ := by simpa using hs
        have h1 := hψ_sum (t₁ + s) hs' x α β
        have h2 := hψ_sum (t₁ + s) hs' x β α
        have hqt := (hg.1 (t₁ + s) (ht_in_I (t₁ + s) hs')).1 x
        have hsub := h1.sub h2
        have hcsym : cometric (g (t₁ + s) x) α β = cometric (g (t₁ + s) x) β α :=
          cometric_symm_of_euc hqt α β
        rw [add_sub_cancel_left, hcsym, sub_self] at hsub
        exact hsub.congr_fun fun m => by ring)
      ⟨2 * C₁ * Real.sqrt (cometric (g t₁ x) α α) * Real.sqrt (cometric (g t₁ x) β β),
        B₁, by positivity, hB₁, fun m => by
          have b1 := hψ_bd m x α β
          have b2 := hψ_bd m x β α
          have ht1 := abs_sub (ψ m x α β) (ψ m x β α)
          linarith⟩ k

lemma dirichletEnergy_cs_sqrt {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    {q : TangentBilin n M} (hq : IsRiemannianMetric n q)
    (f₁ f₂ : smoothScalarSubmodule n M) :
    ∫ x : M,
      Real.sqrt (cometric (q x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₁.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₁.1 x)) *
        Real.sqrt (cometric (q x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₂.1 x)
          (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₂.1 x)) ∂(riemannianVolume n q) ≤
      Real.sqrt (dirichletEnergy n q f₁.1 f₁.1) *
        Real.sqrt (dirichletEnergy n q f₂.1 f₂.1) := by
  let μ := riemannianVolume n q
  have : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume hq
  let s₁ : M → ℝ := fun x =>
    Real.sqrt (cometric (q x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₁.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₁.1 x))
  let s₂ : M → ℝ := fun x =>
    Real.sqrt (cometric (q x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₂.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₂.1 x))
  have hs₁_c : Continuous s₁ := Real.continuous_sqrt.comp (continuous_cometric_smooth hq f₁ f₁)
  have hs₂_c : Continuous s₂ := Real.continuous_sqrt.comp (continuous_cometric_smooth hq f₂ f₂)
  have hi12 : Integrable (fun x => s₁ x * s₂ x) μ :=
    (hs₁_c.mul hs₂_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi1 : Integrable (fun x => (s₁ x) ^ 2) μ :=
    (hs₁_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun x => (s₂ x) ^ 2) μ :=
    (hs₂_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq1 : ∫ x, (s₁ x) ^ 2 ∂μ = dirichletEnergy n q f₁.1 f₁.1 :=
    integral_congr_ae (ae_of_all _ fun x => Real.sq_sqrt (cometric_nonneg_of_euc (hq.1 x) _))
  have hsq2 : ∫ x, (s₂ x) ^ 2 ∂μ = dirichletEnergy n q f₂.1 f₂.1 :=
    integral_congr_ae (ae_of_all _ fun x => Real.sq_sqrt (cometric_nonneg_of_euc (hq.1 x) _))
  set I₁ := dirichletEnergy n q f₁.1 f₁.1
  set I₂ := dirichletEnergy n q f₂.1 f₂.1
  set J := ∫ x, s₁ x * s₂ x ∂μ
  have hJ_nn : 0 ≤ J :=
    integral_nonneg fun x => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun x => cometric_nonneg_of_euc (hq.1 x) _
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun x => cometric_nonneg_of_euc (hq.1 x) _
  have hsq : J ^ 2 ≤ I₁ * I₂ := by
    by_cases hI₂0 : I₂ = 0
    · have hae : ∀ᵐ x ∂μ, (s₂ x) ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hi2).mp
          (hsq2.trans hI₂0)
      have hJ0 : J = 0 :=
        integral_eq_zero_of_ae (hae.mono fun x hx => by simp [sq_eq_zero_iff.mp hx])
      simp [hJ0, hI₂0]
    · have hI₂p : 0 < I₂ := lt_of_le_of_ne hI₂_nn (Ne.symm hI₂0)
      let r : ℝ := -J / I₂
      have hquad : 0 ≤ I₁ + 2 * r * J + r ^ 2 * I₂ := by
        have hnn : 0 ≤ ∫ x, (s₁ x + r * s₂ x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
        have hexp : (fun x => (s₁ x + r * s₂ x) ^ 2) =
            fun x => (s₁ x) ^ 2 + (2 * r * (s₁ x * s₂ x) + r ^ 2 * (s₂ x) ^ 2) := by
          funext x; ring
        have hi23 : Integrable (fun x => 2 * r * (s₁ x * s₂ x) + r ^ 2 * (s₂ x) ^ 2) μ :=
          (hi12.const_mul (2 * r)).add (hi2.const_mul (r ^ 2))
        rw [hexp, integral_add hi1 hi23,
          integral_add (hi12.const_mul (2 * r)) (hi2.const_mul (r ^ 2)),
          integral_const_mul, integral_const_mul, hsq1, hsq2] at hnn
        linarith
      have hmul := mul_le_mul_of_nonneg_right hquad hI₂p.le
      have hid : (I₁ + 2 * r * J + r ^ 2 * I₂) * I₂ = I₁ * I₂ - J ^ 2 := by
        dsimp only [r]; field_simp; ring
      linarith
  rw [← Real.sqrt_mul hI₁_nn]
  exact Real.le_sqrt_of_sq_le hsq

lemma exists_stressCoeff_clm {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    {q₁ : TangentBilin n M} (hq₁ : IsRiemannianMetric n q₁)
    {H1 : Type*} [NormedAddCommGroup H1] [InnerProductSpace ℝ H1] [CompleteSpace H1]
    (ι : smoothScalarSubmodule n M →ₗ[ℝ] H1)
    (hdense : DenseRange ι)
    {β₁ : ℝ} (hβ₁ : 0 < β₁)
    (hE₁_le : ∀ f : smoothScalarSubmodule n M,
      Real.sqrt (dirichletEnergy n q₁ f.1 f.1) ≤ Real.sqrt β₁ * ‖ι f‖)
    {C₁ B₁ : ℝ} (hC₁ : 0 ≤ C₁) (hB₁ : 0 < B₁)
    (ψ : ℕ → ∀ x : M, (TangentSpace (𝓡∂ n) x →L[ℝ] ℝ) → (TangentSpace (𝓡∂ n) x →L[ℝ] ℝ) → ℝ)
    (hψ_int : ∀ (k : ℕ) (f₁ f₂ : smoothScalarSubmodule n M),
      Integrable (fun x : M =>
        ψ k x (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₁.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₂.1 x))
        (riemannianVolume n q₁))
    (hψ_bd : ∀ (k : ℕ) (x : M) (α β : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ),
      |ψ k x α β| ≤ C₁ * B₁ ^ k *
        Real.sqrt (cometric (q₁ x) α α) * Real.sqrt (cometric (q₁ x) β β))
    (hψ_lin_pt : ∀ (k : ℕ) (x : M),
      (∀ α β₁ β₂, ψ k x α (β₁ + β₂) = ψ k x α β₁ + ψ k x α β₂) ∧
      (∀ α β₁ (c : ℝ), ψ k x α (c • β₁) = c * ψ k x α β₁) ∧
      (∀ α β, ψ k x α β = ψ k x β α))
    (k : ℕ) :
    ∃ Bk : H1 →L[ℝ] H1 →L[ℝ] ℝ,
      (∀ f₁ f₂ : smoothScalarSubmodule n M,
        Bk (ι f₁) (ι f₂) = ∫ x : M,
          ψ k x (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₁.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₂.1 x)
          ∂(riemannianVolume n q₁)) ∧
      ‖Bk‖ ≤ (C₁ * β₁) * B₁ ^ k := by
  let μ₁ := riemannianVolume n q₁
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_riemannianVolume hq₁
  let df (f : smoothScalarSubmodule n M) (x : M) : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ :=
    mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x
  let bk : smoothScalarSubmodule n M →ₗ[ℝ] smoothScalarSubmodule n M →ₗ[ℝ] ℝ :=
    { toFun := fun f₁ =>
        { toFun := fun f₂ => ∫ x, ψ k x (df f₁ x) (df f₂ x) ∂μ₁
          map_add' := fun f₂ g₂ => by
            rw [← integral_add (hψ_int k f₁ f₂) (hψ_int k f₁ g₂)]
            refine integral_congr_ae (ae_of_all _ fun x => ?_)
            change ψ k x (df f₁ x) (df (f₂ + g₂) x) =
              ψ k x (df f₁ x) (df f₂ x) + ψ k x (df f₁ x) (df g₂ x)
            rw [show df (f₂ + g₂) x = df f₂ x + df g₂ x from
              mfderiv_add_scalar (f₂.2.mdifferentiable smooth_ne_zero x)
                (g₂.2.mdifferentiable smooth_ne_zero x),
              (hψ_lin_pt k x).1]
          map_smul' := fun c f₂ => by
            dsimp only [RingHom.id_apply, smul_eq_mul]
            rw [← integral_const_mul]
            refine integral_congr_ae (ae_of_all _ fun x => ?_)
            change ψ k x (df f₁ x) (df (c • f₂) x) = c * ψ k x (df f₁ x) (df f₂ x)
            rw [show df (c • f₂) x = c • df f₂ x from
              mfderiv_smul_scalar c (f₂.2.mdifferentiable smooth_ne_zero x),
              (hψ_lin_pt k x).2.1] }
      map_add' := fun f₁ g₁ => by
        ext f₂
        change ∫ x, ψ k x (df (f₁ + g₁) x) (df f₂ x) ∂μ₁ =
          (∫ x, ψ k x (df f₁ x) (df f₂ x) ∂μ₁) + ∫ x, ψ k x (df g₁ x) (df f₂ x) ∂μ₁
        rw [← integral_add (hψ_int k f₁ f₂) (hψ_int k g₁ f₂)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        change ψ k x (df (f₁ + g₁) x) (df f₂ x) =
          ψ k x (df f₁ x) (df f₂ x) + ψ k x (df g₁ x) (df f₂ x)
        have hL := hψ_lin_pt k x
        rw [hL.2.2 (df (f₁ + g₁) x), show df (f₁ + g₁) x = df f₁ x + df g₁ x from
          mfderiv_add_scalar (f₁.2.mdifferentiable smooth_ne_zero x)
            (g₁.2.mdifferentiable smooth_ne_zero x),
          hL.1, hL.2.2 (df f₂ x) (df f₁ x), hL.2.2 (df f₂ x) (df g₁ x)]
      map_smul' := fun c f₁ => by
        ext f₂
        change ∫ x, ψ k x (df (c • f₁) x) (df f₂ x) ∂μ₁ = c * ∫ x, ψ k x (df f₁ x) (df f₂ x) ∂μ₁
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        change ψ k x (df (c • f₁) x) (df f₂ x) = c * ψ k x (df f₁ x) (df f₂ x)
        have hL := hψ_lin_pt k x
        rw [hL.2.2 (df (c • f₁) x), show df (c • f₁) x = c • df f₁ x from
          mfderiv_smul_scalar c (f₁.2.mdifferentiable smooth_ne_zero x),
          hL.2.1, hL.2.2 (df f₂ x) (df f₁ x)] }
  have hbk_bd : ∀ f₁ f₂, |bk f₁ f₂| ≤ ((C₁ * β₁) * B₁ ^ k) * ‖ι f₁‖ * ‖ι f₂‖ := fun f₁ f₂ => by
    have hgi : Integrable (fun x : M =>
        (C₁ * B₁ ^ k) * (Real.sqrt (cometric (q₁ x) (df f₁ x) (df f₁ x)) *
          Real.sqrt (cometric (q₁ x) (df f₂ x) (df f₂ x)))) μ₁ :=
      (((Real.continuous_sqrt.comp (continuous_cometric_smooth hq₁ f₁ f₁)).mul
        (Real.continuous_sqrt.comp (continuous_cometric_smooth hq₁ f₂ f₂))).const_mul
          _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have he1 := hE₁_le f₁
    have he2 := hE₁_le f₂
    calc
      |bk f₁ f₂| ≤ ∫ x, |ψ k x (df f₁ x) (df f₂ x)| ∂μ₁ := abs_integral_le_integral_abs
      _ ≤ ∫ x, (C₁ * B₁ ^ k) * (Real.sqrt (cometric (q₁ x) (df f₁ x) (df f₁ x)) *
            Real.sqrt (cometric (q₁ x) (df f₂ x) (df f₂ x))) ∂μ₁ :=
        integral_mono_ae (hψ_int k f₁ f₂).abs hgi (ae_of_all _ fun x => by
          have := hψ_bd k x (df f₁ x) (df f₂ x)
          simpa only [mul_assoc] using this)
      _ = (C₁ * B₁ ^ k) * ∫ x, Real.sqrt (cometric (q₁ x) (df f₁ x) (df f₁ x)) *
            Real.sqrt (cometric (q₁ x) (df f₂ x) (df f₂ x)) ∂μ₁ :=
        integral_const_mul _ _
      _ ≤ (C₁ * B₁ ^ k) * (Real.sqrt (dirichletEnergy n q₁ f₁.1 f₁.1) *
            Real.sqrt (dirichletEnergy n q₁ f₂.1 f₂.1)) :=
        mul_le_mul_of_nonneg_left (dirichletEnergy_cs_sqrt hq₁ f₁ f₂) (by positivity)
      _ ≤ (C₁ * B₁ ^ k) * ((Real.sqrt β₁ * ‖ι f₁‖) * (Real.sqrt β₁ * ‖ι f₂‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul he1 he2 (Real.sqrt_nonneg _) (by positivity)) (by positivity)
      _ = ((C₁ * β₁) * B₁ ^ k) * ‖ι f₁‖ * ‖ι f₂‖ := by
        have hsqβ : Real.sqrt β₁ * Real.sqrt β₁ = β₁ := Real.mul_self_sqrt hβ₁.le
        calc
          (C₁ * B₁ ^ k) * ((Real.sqrt β₁ * ‖ι f₁‖) * (Real.sqrt β₁ * ‖ι f₂‖)) =
              C₁ * (Real.sqrt β₁ * Real.sqrt β₁) * B₁ ^ k * ‖ι f₁‖ * ‖ι f₂‖ := by ring
          _ = ((C₁ * β₁) * B₁ ^ k) * ‖ι f₁‖ * ‖ι f₂‖ := by rw [hsqβ]
  obtain ⟨Bk, hBk_norm, hBk_eq⟩ :=
    extend_bilin_of_dense hdense bk (by positivity) hbk_bd
  exact ⟨Bk, hBk_eq, hBk_norm⟩

lemma hasSum_dirichletEnergy_stress {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    {q₁ qt : TangentBilin n M} (hq₁ : IsRiemannianMetric n q₁) (hqt : IsRiemannianMetric n qt)
    {C₁ B₁ : ℝ} (hC₁ : 0 ≤ C₁) (hB₁ : 0 < B₁)
    (ψ : ℕ → ∀ x : M, (TangentSpace (𝓡∂ n) x →L[ℝ] ℝ) → (TangentSpace (𝓡∂ n) x →L[ℝ] ℝ) → ℝ)
    (hψ_int : ∀ (k : ℕ) (f₁ f₂ : smoothScalarSubmodule n M),
      Integrable (fun x : M =>
        ψ k x (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₁.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₂.1 x))
        (riemannianVolume n q₁))
    (hψ_bd : ∀ (k : ℕ) (x : M) (α β : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ),
      |ψ k x α β| ≤ C₁ * B₁ ^ k *
        Real.sqrt (cometric (q₁ x) α α) * Real.sqrt (cometric (q₁ x) β β))
    {s : ℝ} (hsB : |s| * B₁ ≤ 1 / 2)
    (hψ_sum : ∀ (x : M) (α β : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ),
      HasSum (fun k : ℕ => s ^ k * ψ k x α β) (volRatio (q₁ x) (qt x) * cometric (qt x) α β))
    (f₁ f₂ : smoothScalarSubmodule n M) :
    HasSum (fun k : ℕ => s ^ k * ∫ x : M,
        ψ k x (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₁.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₂.1 x)
        ∂(riemannianVolume n q₁))
      (dirichletEnergy n qt f₁.1 f₂.1) := by
  let μ₁ := riemannianVolume n q₁
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_riemannianVolume hq₁
  let df (f : smoothScalarSubmodule n M) (x : M) : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ :=
    mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f.1 x
  have hprod_i : Integrable (fun x =>
      Real.sqrt (cometric (q₁ x) (df f₁ x) (df f₁ x)) *
        Real.sqrt (cometric (q₁ x) (df f₂ x) (df f₂ x))) μ₁ :=
    ((Real.continuous_sqrt.comp (continuous_cometric_smooth hq₁ f₁ f₁)).mul
      (Real.continuous_sqrt.comp
        (continuous_cometric_smooth hq₁ f₂ f₂))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_term : ∀ k : ℕ, Integrable (fun x => s ^ k * ψ k x (df f₁ x) (df f₂ x)) μ₁ :=
    fun k => (hψ_int k f₁ f₂).const_mul _
  have hnorm_sum : Summable (fun k : ℕ => ∫ x, ‖s ^ k * ψ k x (df f₁ x) (df f₂ x)‖ ∂μ₁) := by
    let Mf : ℝ := ∫ x, Real.sqrt (cometric (q₁ x) (df f₁ x) (df f₁ x)) *
      Real.sqrt (cometric (q₁ x) (df f₂ x) (df f₂ x)) ∂μ₁
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_)
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (C₁ * Mf))
    calc
      ∫ x, ‖s ^ k * ψ k x (df f₁ x) (df f₂ x)‖ ∂μ₁
          ≤ ∫ x, (C₁ * (|s| * B₁) ^ k) * (Real.sqrt (cometric (q₁ x) (df f₁ x) (df f₁ x)) *
              Real.sqrt (cometric (q₁ x) (df f₂ x) (df f₂ x))) ∂μ₁ :=
        integral_mono_ae (hint_term k).norm (hprod_i.const_mul _) (ae_of_all _ fun x => by
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_pow]
          calc
            |s| ^ k * |ψ k x (df f₁ x) (df f₂ x)| ≤
                |s| ^ k * (C₁ * B₁ ^ k * Real.sqrt (cometric (q₁ x) (df f₁ x) (df f₁ x)) *
                  Real.sqrt (cometric (q₁ x) (df f₂ x) (df f₂ x))) :=
              mul_le_mul_of_nonneg_left (hψ_bd k x _ _) (pow_nonneg (abs_nonneg _) k)
            _ = (C₁ * (|s| * B₁) ^ k) * (Real.sqrt (cometric (q₁ x) (df f₁ x) (df f₁ x)) *
                  Real.sqrt (cometric (q₁ x) (df f₂ x) (df f₂ x))) := by
              rw [mul_pow]; ring)
      _ = (C₁ * Mf) * (|s| * B₁) ^ k := by
        rw [integral_const_mul]; dsimp only [Mf]; ring
      _ ≤ (C₁ * Mf) * (1 / 2 : ℝ) ^ k := by
        have hMf : 0 ≤ Mf := integral_nonneg fun _ =>
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsB k) (by positivity)
  have hts := hasSum_integral_of_summable_integral_norm hint_term hnorm_sum
  obtain ⟨hvr_c, hvr_p, hvol_t⟩ := riemannianVolume_withDensity_volRatio hq₁ hqt
  have hint_eq : (∫ x, (∑' k : ℕ, s ^ k * ψ k x (df f₁ x) (df f₂ x)) ∂μ₁) =
      dirichletEnergy n qt f₁.1 f₂.1 := by
    unfold dirichletEnergy
    rw [hvol_t, integral_withDensity_eq_integral_toReal_smul hvr_c.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [df]
    rw [(hψ_sum x (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₁.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₂.1 x)).tsum_eq,
      ENNReal.toReal_ofReal (hvr_p x).le, smul_eq_mul]
  rw [hint_eq] at hts
  exact hts.congr_fun fun k => (integral_const_mul _ _).symm

lemma integrable_stressCoeff_smooth {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    {I : Set ℝ} {g : ℝ → TangentBilin n M} (hg : IsAnalyticRiemannianFamily n I g)
    {t₁ r₁ C₁ B₁ : ℝ} (ht₁ : t₁ ∈ I) (hr₁ : 0 < r₁) (hC₁ : 0 ≤ C₁) (hB₁ : 0 < B₁)
    (ht_in_I : ∀ t : ℝ, |t - t₁| < r₁ → t ∈ I)
    (ψ : ℕ → ∀ x : M, (TangentSpace (𝓡∂ n) x →L[ℝ] ℝ) → (TangentSpace (𝓡∂ n) x →L[ℝ] ℝ) → ℝ)
    (hψ_bd : ∀ (k : ℕ) (x : M) (α β : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ),
      |ψ k x α β| ≤ C₁ * B₁ ^ k *
        Real.sqrt (cometric (g t₁ x) α α) * Real.sqrt (cometric (g t₁ x) β β))
    (hψ_sum : ∀ t : ℝ, |t - t₁| < r₁ → ∀ (x : M) (α β : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ),
      HasSum (fun k : ℕ => (t - t₁) ^ k * ψ k x α β)
        (volRatio (g t₁ x) (g t x) * cometric (g t x) α β))
    (k : ℕ) (f₁ f₂ : smoothScalarSubmodule n M) :
    Integrable (fun x : M =>
      ψ k x (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₁.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₂.1 x))
      (riemannianVolume n (g t₁)) := by
  have hq₁ : IsRiemannianMetric n (g t₁) := hg.1 t₁ ht₁
  have : IsFiniteMeasure (riemannianVolume n (g t₁)) := isFiniteMeasure_riemannianVolume hq₁
  let s₁ : M → ℝ := fun x =>
    Real.sqrt (cometric (g t₁ x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₁.1 x)
      (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₁.1 x))
  let s₂ : M → ℝ := fun x =>
    Real.sqrt (cometric (g t₁ x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₂.1 x)
      (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₂.1 x))
  have hs_cont : Continuous (fun x : M => s₁ x * s₂ x) :=
    (Real.continuous_sqrt.comp (continuous_cometric_smooth hq₁ f₁ f₁)).mul
      (Real.continuous_sqrt.comp (continuous_cometric_smooth hq₁ f₂ f₂))
  obtain ⟨Mprod, hMprod⟩ := isCompact_univ.exists_bound_of_continuousOn hs_cont.continuousOn
  let M₀ : ℝ := max Mprod 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hmeas : Measurable (fun x : M =>
      ψ k x (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₁.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₂.1 x)) :=
    measurable_powerSeries_coeff (t₁ := t₁) (C := C₁ * M₀) hr₁ (by positivity) hB₁
      (fun t ht => by
        have hqt : IsRiemannianMetric n (g t) := hg.1 t (ht_in_I t ht)
        obtain ⟨hvr_c, _, _⟩ := riemannianVolume_withDensity_volRatio hq₁ hqt
        exact (hvr_c.mul (continuous_cometric_smooth hqt f₁ f₂)).measurable)
      (fun m x => by
        have hp : s₁ x * s₂ x ≤ M₀ := by
          have hb : |s₁ x * s₂ x| ≤ Mprod := by
            simpa only [Real.norm_eq_abs] using hMprod x (Set.mem_univ x)
          exact ((le_abs_self _).trans hb).trans (le_max_left _ _)
        calc
          |ψ m x (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₁.1 x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₂.1 x)| ≤
              (C₁ * B₁ ^ m) * (s₁ x * s₂ x) := by
            simpa only [s₁, s₂, mul_assoc] using hψ_bd m x _ _
          _ ≤ (C₁ * B₁ ^ m) * M₀ := mul_le_mul_of_nonneg_left hp (by positivity)
          _ = (C₁ * M₀) * B₁ ^ m := by ring)
      (fun t ht x => hψ_sum t ht x _ _) k
  have hdom_c : Continuous (fun x : M =>
      C₁ * B₁ ^ k *
        Real.sqrt (cometric (g t₁ x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₁.1 x)
          (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₁.1 x)) *
        Real.sqrt (cometric (g t₁ x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₂.1 x)
          (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f₂.1 x))) :=
    ((continuous_const.mul (Real.continuous_sqrt.comp (continuous_cometric_smooth hq₁ f₁ f₁))).mul
      (Real.continuous_sqrt.comp (continuous_cometric_smooth hq₁ f₂ f₂)))
  exact (hdom_c.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun x => hψ_bd k x _ _)

lemma summable_powerSeries_half {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {c : ℕ → F} {C B s : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hsB : |s| * B ≤ 1 / 2) (hbd : ∀ k : ℕ, ‖c k‖ ≤ C * B ^ k) :
    Summable (fun k : ℕ => s ^ k • c k) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left C)
    fun k => by
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      calc
        |s| ^ k * ‖c k‖ ≤ |s| ^ k * (C * B ^ k) :=
          mul_le_mul_of_nonneg_left (hbd k) (pow_nonneg (abs_nonneg s) k)
        _ = C * (|s| * B) ^ k := by rw [mul_pow]; ring
        _ ≤ C * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (abs_nonneg s) hB) hsB k) hC

lemma hasSum_clm_eval {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : ℕ → X →L[ℝ] Y} {S : X →L[ℝ] Y} (h : HasSum A S) (x : X) :
    HasSum (fun k : ℕ => A k x) (S x) := by
  rw [HasSum]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hden : 0 < ‖x‖ + 1 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp h (ε / (‖x‖ + 1)) (div_pos hε hden)] with F hF
  rw [dist_eq_norm] at hF ⊢
  have hval : (∑ k ∈ F, A k x) - S x = ((∑ k ∈ F, A k) - S) x := by
    rw [sub_apply, sum_apply]
  rw [hval]
  have h1 : ‖((∑ k ∈ F, A k) - S) x‖ ≤ ‖(∑ k ∈ F, A k) - S‖ * ‖x‖ :=
    ContinuousLinearMap.le_opNorm _ x
  have h2 : ‖(∑ k ∈ F, A k) - S‖ * ‖x‖ ≤ ‖(∑ k ∈ F, A k) - S‖ * (‖x‖ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  exact (h1.trans h2).trans_lt ((lt_div_iff₀ hden).mp hF)

lemma hasSum_bilin_eval {H1 : Type*} [NormedAddCommGroup H1] [NormedSpace ℝ H1]
    {Ek : ℕ → H1 →L[ℝ] H1 →L[ℝ] ℝ} {S : H1 →L[ℝ] H1 →L[ℝ] ℝ} {s : ℝ}
    (h : HasSum (fun k : ℕ => s ^ k • Ek k) S) (x y : H1) :
    HasSum (fun k : ℕ => s ^ k * Ek k x y) (S x y) :=
  hasSum_clm_eval (hasSum_clm_eval h x) y

lemma hasSum_powerSeries_of_unique {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {c : ℕ → F} {y : F} {C B s : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hsB : |s| * B ≤ 1 / 2) (hbd : ∀ k : ℕ, ‖c k‖ ≤ C * B ^ k)
    (heq : ∀ S : F, HasSum (fun k : ℕ => s ^ k • c k) S → S = y) :
    HasSum (fun k : ℕ => s ^ k • c k) y := by
  obtain ⟨S, hS⟩ := summable_powerSeries_half hC hB hsB hbd
  exact heq S hS ▸ hS

lemma analyticAt_bilin_of_coeff {D H1 : Type*} [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup H1] [NormedSpace ℝ H1] [CompleteSpace H1]
    {ι : D →ₗ[ℝ] H1} (hdense : DenseRange ι)
    {E : ℝ → H1 →L[ℝ] H1 →L[ℝ] ℝ} {Ek : ℕ → H1 →L[ℝ] H1 →L[ℝ] ℝ}
    {t₁ r₁ C B : ℝ} (hr₁ : 0 < r₁) (hC : 0 ≤ C) (hB : 0 < B)
    (hEk_norm : ∀ k : ℕ, ‖Ek k‖ ≤ C * B ^ k)
    (hpt : ∀ t : ℝ, |t - t₁| < r₁ → |t - t₁| * B ≤ 1 / 2 → ∀ f₁ f₂ : D,
      HasSum (fun k : ℕ => (t - t₁) ^ k * Ek k (ι f₁) (ι f₂)) (E t (ι f₁) (ι f₂))) :
    AnalyticAt ℝ E t₁ :=
  analyticAt_of_powerSeries_bound (lt_min hr₁ (half_pos (inv_pos.mpr hB))) hC hB hEk_norm
    fun t ht =>
      have htr₁ : |t - t₁| < r₁ := lt_of_lt_of_le ht (min_le_left _ _)
      have hsB : |t - t₁| * B ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_right (le_trans ht.le (min_le_right _ _)) hB.le).trans_eq
          (by rw [div_mul_eq_mul_div, inv_mul_cancel₀ hB.ne'])
      hasSum_powerSeries_of_unique hC hB.le hsB hEk_norm fun _ hS =>
        eq_bilin_of_dense hdense fun f₁ f₂ =>
          (hasSum_bilin_eval hS (ι f₁) (ι f₂)).unique (hpt t htr₁ hsB f₁ f₂)

/-- Operator-norm real-analyticity of the Dirichlet bilinear form family `t ↦ E_t` on `I`. -/
lemma analyticOnNhd_dirichletForm {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    {I : Set ℝ} (hI : IsOpen I) {g : ℝ → TangentBilin n M}
    (hg : IsAnalyticRiemannianFamily n I g) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {H1 : Type*} [NormedAddCommGroup H1] [InnerProductSpace ℝ H1] [CompleteSpace H1]
    {ι : smoothScalarSubmodule n M →ₗ[ℝ] H1} (hH1 : IsSobolevH1 n (g t₀) ι)
    (E : ℝ → H1 →L[ℝ] H1 →L[ℝ] ℝ) (hE : ∀ t ∈ I, IsDirichletForm n (g t) ι (E t)) :
    AnalyticOnNhd ℝ E I := by
  intro t₁ ht₁
  have hq₀ : IsRiemannianMetric n (g t₀) := hg.1 t₀ ht₀
  have hq₁ : IsRiemannianMetric n (g t₁) := hg.1 t₁ ht₁
  obtain ⟨_, β₁, hα₁, hαβ₁, hcmp₁⟩ := dirichletEnergy_comparable hq₀ hq₁
  have hβ₁ : 0 < β₁ := lt_of_lt_of_le hα₁ hαβ₁
  have hE₁_le : ∀ f : smoothScalarSubmodule n M,
      Real.sqrt (dirichletEnergy n (g t₁) f.1 f.1) ≤ Real.sqrt β₁ * ‖ι f‖ := by
    intro f
    have h0 : dirichletEnergy n (g t₀) f.1 f.1 ≤ ‖ι f‖ ^ 2 := by
      have h := hH1.2 f f
      rw [real_inner_self_eq_norm_sq] at h
      unfold sobolevH1Inner at h
      have : 0 ≤ ∫ x : M, f.1 x * f.1 x ∂(riemannianVolume n (g t₀)) :=
        integral_nonneg fun x => mul_self_nonneg (f.1 x)
      linarith
    rw [← Real.sqrt_sq (norm_nonneg (ι f)), ← Real.sqrt_mul hβ₁.le]
    exact Real.sqrt_le_sqrt ((hcmp₁ f).2.trans (mul_le_mul_of_nonneg_left h0 hβ₁.le))
  obtain ⟨r₁, C₁, B₁, ψ, hr₁, hC₁, hB₁, ht_in_I, hψ_bd, hψ_sum⟩ :=
    uniform_stress_powerSeries n hI hg ht₁
  have hψ_int := integrable_stressCoeff_smooth hg ht₁ hr₁ hC₁ hB₁ ht_in_I ψ hψ_bd hψ_sum
  choose Ek hEk_apply hEk_norm using fun k : ℕ =>
    exists_stressCoeff_clm hq₁ ι hH1.1 hβ₁ hE₁_le hC₁ hB₁ ψ hψ_int hψ_bd
      (stressCoeff_bilin_symm hg hr₁ hC₁ hB₁ ht_in_I ψ hψ_bd hψ_sum) k
  refine analyticAt_bilin_of_coeff hH1.1 hr₁ (by positivity) hB₁ hEk_norm
    fun t htr₁ hsB f₁ f₂ => ?_
  have htI : t ∈ I := ht_in_I t htr₁
  rw [hE t htI f₁ f₂]
  exact (hasSum_dirichletEnergy_stress hq₁ (hg.1 t htI) hC₁ hB₁ ψ hψ_int hψ_bd hsB
    (hψ_sum t htr₁) f₁ f₂).congr_fun fun k => by rw [hEk_apply k f₁ f₂]

/-! ## Section 5: Real-analyticity of harmonic extensions and `t ↦ DN_t(u)` -/

theorem analyticOnNhd_dirichletToNeumann
    (n : ℕ) [NeZero n] (_hn : 2 ≤ n)
    (M : Type*) [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    (_hbdry : HasNonemptyBoundary n M)
    (I : Set ℝ) (hI : IsOpen I)
    (g : ℝ → TangentBilin n M) (hg : IsAnalyticRiemannianFamily n I g)
    (t₀ : ℝ) (ht₀ : t₀ ∈ I)
    (H1 : Type*) [NormedAddCommGroup H1] [InnerProductSpace ℝ H1] [CompleteSpace H1]
    (ι : smoothScalarSubmodule n M →ₗ[ℝ] H1) (hH1 : IsSobolevH1 n (g t₀) ι)
    (Hhalf : Type*) [NormedAddCommGroup Hhalf] [NormedSpace ℝ Hhalf] [CompleteSpace Hhalf]
    (Tr : H1 →L[ℝ] Hhalf) (hTr : IsBoundaryTrace n ι Tr)
    (DN : ℝ → Hhalf →L[ℝ] HminusHalf Hhalf)
    (hDN : ∀ t ∈ I, IsDirichletToNeumann n (g t) ι Tr (DN t))
    (u : Hhalf) :
    AnalyticOnNhd ℝ (fun t => DN t u) I := by
  have hq₀ : IsRiemannianMetric n (g t₀) := hg.1 t₀ ht₀
  obtain ⟨E₀, hE₀_form, _, hE₀_sym, hE₀_nn, _⟩ := exists_unique_dirichletForm hq₀ hq₀ hH1
  classical
  let E : ℝ → H1 →L[ℝ] H1 →L[ℝ] ℝ := fun t =>
    if ht : t ∈ I then
      Classical.choose (exists_unique_dirichletForm hq₀ (hg.1 t ht) hH1)
    else 0
  have hE_spec : ∀ t ∈ I,
      IsDirichletForm n (g t) ι (E t) ∧
      (∀ E', IsDirichletForm n (g t) ι E' → E' = E t) ∧
      (∀ x y : H1, E t x y = E t y x) ∧
      (∀ x : H1, 0 ≤ E t x x) ∧
      ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧
        ∀ x : H1, α * E₀ x x ≤ E t x x ∧ E t x x ≤ β * E₀ x x := by
    intro t ht
    have hsp := Classical.choose_spec (exists_unique_dirichletForm hq₀ (hg.1 t ht) hH1)
    have hEq : E t = Classical.choose (exists_unique_dirichletForm hq₀ (hg.1 t ht) hH1) :=
      dif_pos ht
    rw [hEq]
    rcases hsp with ⟨h1, h2, h3, h4, α, β, hα, hαβ, h5⟩
    exact ⟨h1, h2, h3, h4, α, β, hα, hαβ, h5 E₀ hE₀_form⟩
  have hE_ana : AnalyticOnNhd ℝ E I :=
    analyticOnNhd_dirichletForm hI hg ht₀ hH1 E fun t ht => (hE_spec t ht).1
  let H10 : Submodule ℝ H1 := sobolevH1Zero n ι
  have : CompleteSpace H10 := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let Z : Submodule ℝ H10 := energyNullSubmodule H10 E₀ hE₀_sym hE₀_nn
  have hZ_closed : IsClosed (Z : Set H10) :=
    isClosed_energyNullSubmodule H10 E₀ hE₀_sym hE₀_nn
  have : CompleteSpace Z := hZ_closed.completeSpace_coe
  let W : Submodule ℝ H10 := Zᗮ
  have : CompleteSpace W := Z.isClosed_orthogonal.completeSpace_coe
  obtain ⟨γ₀, hγ₀, hcoer₀⟩ := poincare_coercive_on_orth hq₀ hH1 E₀ hE₀_form hE₀_sym hE₀_nn
  let ιW : W →L[ℝ] H1 := H10.subtypeL.comp W.subtypeL
  have hιW_norm : ∀ w : W, ‖ιW w‖ = ‖w‖ := fun _ => rfl
  let toRiesz : (H1 →L[ℝ] H1 →L[ℝ] ℝ) →L[ℝ] (W →L[ℝ] W) := rieszOperatorCLM ιW hιW_norm
  have htoRiesz_inner : ∀ (B : H1 →L[ℝ] H1 →L[ℝ] ℝ) (w v : W),
      inner ℝ (toRiesz B w) v = B (ιW w) (ιW v) := rieszOperatorCLM_inner ιW hιW_norm
  let R : ℝ → W →L[ℝ] W := fun t => toRiesz (E t)
  have hR_ana : AnalyticOnNhd ℝ R I := fun t ht =>
    rieszOperatorCLM_comp_analyticAt ιW hιW_norm (hE_ana t ht)
  have hR_unit : ∀ t ∈ I, IsUnit (R t) := by
    intro t ht
    obtain ⟨_, _, _, _, α, _, hα, _, hcmp⟩ := hE_spec t ht
    refine isUnit_of_coercive_hilbert (R t) (mul_pos hα hγ₀) fun w => ?_
    rw [htoRiesz_inner]
    calc
      (α * γ₀) * ‖w‖ ^ 2 = α * (γ₀ * ‖w‖ ^ 2) := mul_assoc α γ₀ _
      _ ≤ α * E₀ w.1.1 w.1.1 := mul_le_mul_of_nonneg_left (hcoer₀ w) hα.le
      _ ≤ E t (ιW w) (ιW w) := (hcmp w.1.1).1
  have hRinv_ana : AnalyticOnNhd ℝ (fun t => Ring.inverse (R t)) I := by
    intro t ht
    obtain ⟨uR, huR⟩ := hR_unit t ht
    have h1 : AnalyticAt ℝ (Ring.inverse : (W →L[ℝ] W) → (W →L[ℝ] W)) (R t) := by
      rw [← huR]
      exact analyticAt_inverse (𝕜 := ℝ) (A := W →L[ℝ] W) uR
    exact h1.comp (hR_ana t ht)
  obtain ⟨U, hU⟩ := hTr.1 u
  let toRhs : (H1 →L[ℝ] H1 →L[ℝ] ℝ) →L[ℝ] W :=
    (InnerProductSpace.toDual ℝ W).symm.toLinearIsometry.toContinuousLinearMap.comp
      (((ContinuousLinearMap.compL ℝ W H1 ℝ).flip ιW).comp
        (ContinuousLinearMap.apply ℝ (H1 →L[ℝ] ℝ) U))
  have hRhs_inner : ∀ (B : H1 →L[ℝ] H1 →L[ℝ] ℝ) (v : W),
      inner ℝ (toRhs B) v = B U (ιW v) := fun B v =>
    InnerProductSpace.toDual_symm_apply (x := v) (y := (B U).comp ιW)
  let uHat : ℝ → H1 := fun t => U - ιW ((Ring.inverse (R t)) (toRhs (E t)))
  have huHat_ana : AnalyticOnNhd ℝ uHat I := by
    intro t ht
    have hf : AnalyticAt ℝ (fun s => toRhs (E s)) t := clm_comp_analyticAt toRhs (hE_ana t ht)
    have happ : AnalyticAt ℝ (fun s => (Ring.inverse (R s)) (toRhs (E s))) t :=
      clm_apply_analyticAt (hRinv_ana t ht) hf
    exact analyticAt_const.sub ((ιW.analyticAt _).comp happ)
  have huHat_harm : ∀ t ∈ I, IsHarmonicExtension n ι Tr (E t) u (uHat t) := by
    intro t ht
    obtain ⟨_, _, hsym_t, hnn_t, _, β, _, _, hcmp_t⟩ := hE_spec t ht
    obtain ⟨uR, huR⟩ := hR_unit t ht
    have hRR : R t (Ring.inverse (R t) (toRhs (E t))) = toRhs (E t) := by
      have : R t * Ring.inverse (R t) = 1 := by rw [← huR, Ring.inverse_unit]; exact uR.mul_inv
      exact congr_arg (fun T : W →L[ℝ] W => T (toRhs (E t))) this
    refine ⟨?_, fun φ hφ => ?_⟩
    · dsimp only [uHat]
      rw [map_sub, hU]
      set wt : W := (Ring.inverse (R t)) (toRhs (E t))
      have hmem : ιW wt ∈ LinearMap.ker Tr.toLinearMap := by
        rw [hTr.2]
        exact wt.1.2
      have h0 : Tr (ιW wt) = 0 := hmem
      rw [h0, sub_zero]
    · let φ0 : H10 := ⟨φ, hφ⟩
      let z : Z := Z.orthogonalProjectionOnto φ0
      let v : W := ⟨φ0 - z.1, Z.sub_starProjection_mem_orthogonal φ0⟩
      have hdecomp : φ = z.1.1 + ιW v := by
        change φ0.1 = z.1.1 + (φ0.1 - z.1.1)
        abel
      have hz_zero : E t (uHat t) z.1.1 = 0 := by
        have hEz0 : E₀ z.1.1 z.1.1 = 0 := z.2
        have hEzt : E t z.1.1 z.1.1 = 0 :=
          le_antisymm ((hcmp_t z.1.1).2.trans (by rw [hEz0, mul_zero])) (hnn_t _)
        have hcs := psd_bilin_cs (E t) hsym_t hnn_t (uHat t) z.1.1
        rw [hEzt, mul_zero] at hcs
        exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
      have hv_zero : E t (uHat t) (ιW v) = 0 := by
        dsimp only [uHat]
        rw [map_sub, sub_apply, ← rieszOperatorCLM_inner ιW hιW_norm (E t), hRR, hRhs_inner,
          sub_self]
      rw [hdecomp, map_add, hz_zero, hv_zero, add_zero]
  let Q : ℝ → H1 →L[ℝ] ℝ := fun t => E t (uHat t)
  have hQ_ana : AnalyticOnNhd ℝ Q I := fun t ht =>
    clm_apply_analyticAt (hE_ana t ht) (huHat_ana t ht)
  have hDN_eq : ∀ t ∈ I, ∀ V : H1, DN t u (Tr V) = Q t V := by
    intro t ht V
    obtain ⟨Et', hEt'_form, _, hEt'_dn⟩ := hDN t ht
    have hEt'_eq : Et' = E t := (hE_spec t ht).2.1 Et' hEt'_form
    rw [hEt'_eq] at hEt'_dn
    exact hEt'_dn u (Tr V) (uHat t) V (huHat_harm t ht) rfl
  obtain ⟨Ktr, hKtr, hlift⟩ := Tr.exists_preimage_norm_le hTr.1
  intro t₁ ht₁
  obtain ⟨rI, hrI, hballI⟩ := Metric.isOpen_iff.mp hI t₁ ht₁
  obtain ⟨rQ, CQ, BQ, lam, hrQ, hCQ, hBQ, hlam_bd, hlam_sum⟩ :=
    powerSeries_bound_of_analyticAt (hQ_ana t₁ ht₁)
  let r : ℝ := min rI rQ
  have hr : 0 < r := lt_min hrI hrQ
  have hlam_ker : ∀ (k : ℕ) (φ : H1), Tr φ = 0 → lam k φ = 0 := by
    intro k φ hφ
    refine powerSeries_coeff_zero (c := fun m => lam m φ) hr
      (fun s hs => ?_)
      ⟨CQ * ‖φ‖, BQ, mul_nonneg hCQ (norm_nonneg φ), hBQ, fun m => by
        rw [← Real.norm_eq_abs]
        calc
          ‖lam m φ‖ ≤ ‖lam m‖ * ‖φ‖ := (lam m).le_opNorm φ
          _ ≤ (CQ * BQ ^ m) * ‖φ‖ := mul_le_mul_of_nonneg_right (hlam_bd m) (norm_nonneg φ)
          _ = (CQ * ‖φ‖) * BQ ^ m := by ring⟩ k
    have htI : t₁ + s ∈ I := hballI (by simpa [Real.dist_eq] using hs.trans_le (min_le_left _ _))
    have htQ : |(t₁ + s) - t₁| < rQ := by simpa using hs.trans_le (min_le_right _ _)
    have hQ0 : Q (t₁ + s) φ = 0 := by
      rw [← hDN_eq (t₁ + s) htI φ, hφ, map_zero]
    let evφ : (H1 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ φ
    have h1 := (hlam_sum (t₁ + s) htQ).map evφ.toAddMonoidHom evφ.continuous
    change HasSum (fun k : ℕ => ((t₁ + s) - t₁) ^ k * lam k φ) (Q (t₁ + s) φ) at h1
    simpa [hQ0] using h1
  let pick : Hhalf → H1 := fun ψ => Classical.choose (hlift ψ)
  have hpick_tr : ∀ ψ, Tr (pick ψ) = ψ := fun ψ => (Classical.choose_spec (hlift ψ)).1
  have hpick_norm : ∀ ψ, ‖pick ψ‖ ≤ Ktr * ‖ψ‖ := fun ψ => (Classical.choose_spec (hlift ψ)).2
  have hlam_wd : ∀ (k : ℕ) (V₁ V₂ : H1), Tr V₁ = Tr V₂ → lam k V₁ = lam k V₂ := by
    intro k V₁ V₂ heq
    have := hlam_ker k (V₁ - V₂) (by rw [map_sub, heq, sub_self])
    rwa [map_sub, sub_eq_zero] at this
  let μ : ℕ → HminusHalf Hhalf := fun k =>
    LinearMap.mkContinuous
      { toFun := fun ψ => lam k (pick ψ)
        map_add' := fun ψ₁ ψ₂ => by
          rw [hlam_wd k (pick (ψ₁ + ψ₂)) (pick ψ₁ + pick ψ₂)
            (by rw [map_add, hpick_tr, hpick_tr, hpick_tr]), map_add]
        map_smul' := fun c ψ => by
          rw [RingHom.id_apply, smul_eq_mul, hlam_wd k (pick (c • ψ)) (c • pick ψ)
            (by rw [map_smul, hpick_tr, hpick_tr]), map_smul, smul_eq_mul] }
      ((Ktr * CQ) * BQ ^ k)
      (fun ψ => calc
        ‖lam k (pick ψ)‖ ≤ ‖lam k‖ * ‖pick ψ‖ := (lam k).le_opNorm _
        _ ≤ (CQ * BQ ^ k) * (Ktr * ‖ψ‖) :=
          mul_le_mul (hlam_bd k) (hpick_norm ψ) (norm_nonneg _) (by positivity)
        _ = ((Ktr * CQ) * BQ ^ k) * ‖ψ‖ := by ring)
  have hμ_bd : ∀ k : ℕ, ‖μ k‖ ≤ (Ktr * CQ) * BQ ^ k := fun k =>
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  let r' : ℝ := min r (BQ⁻¹ / 2)
  have hr' : 0 < r' := lt_min hr (by positivity)
  refine analyticAt_of_powerSeries_bound hr' (by positivity) hBQ hμ_bd fun t ht => ?_
  have hsB : |t - t₁| * BQ ≤ 1 / 2 := by
    calc
      |t - t₁| * BQ ≤ (BQ⁻¹ / 2) * BQ :=
        mul_le_mul_of_nonneg_right (ht.le.trans (min_le_right _ _)) hBQ.le
      _ = 1 / 2 := by field_simp [hBQ.ne']
  have hsum_μ : Summable (fun k : ℕ => (t - t₁) ^ k • μ k) :=
    Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (Ktr *
        CQ)) fun k => by
        rw [norm_smul, Real.norm_eq_abs, abs_pow]
        calc
          |t - t₁| ^ k * ‖μ k‖ ≤ |t - t₁| ^ k * ((Ktr * CQ) * BQ ^ k) :=
            mul_le_mul_of_nonneg_left (hμ_bd k) (pow_nonneg (abs_nonneg _) k)
          _ = (Ktr * CQ) * (|t - t₁| * BQ) ^ k := by rw [mul_pow]; ring
          _ ≤ (Ktr * CQ) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsB k) (by positivity)
  suffices hEq : (∑' k : ℕ, (t - t₁) ^ k • μ k) = DN t u by
    exact hEq ▸ hsum_μ.hasSum
  have htr : |t - t₁| < r := ht.trans_le (min_le_left _ _)
  have htI : t ∈ I := hballI (by simpa [Real.dist_eq] using htr.trans_le (min_le_left _ _))
  have htQ : |t - t₁| < rQ := htr.trans_le (min_le_right _ _)
  ext ψ
  let evψ : HminusHalf Hhalf →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ψ
  let evV : (H1 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (pick ψ)
  have h1 : HasSum (fun k : ℕ => (t - t₁) ^ k * lam k (pick ψ))
      ((∑' k : ℕ, (t - t₁) ^ k • μ k) ψ) :=
    hsum_μ.hasSum.map evψ.toAddMonoidHom evψ.continuous
  have h2 : HasSum (fun k : ℕ => (t - t₁) ^ k * lam k (pick ψ)) (DN t u ψ) := by
    have := (hlam_sum t htQ).map evV.toAddMonoidHom evV.continuous
    have heq : Q t (pick ψ) = DN t u ψ := by
      rw [← hDN_eq t htI (pick ψ), hpick_tr]
    change HasSum (fun k : ℕ => (t - t₁) ^ k * lam k (pick ψ)) (Q t (pick ψ)) at this
    rwa [heq] at this
  exact h1.unique h2

end Mo458801

/-- Affirmative solution to MathOverflow 458801: for every compact smooth manifold with boundary
`M^n` (`n ≥ 2`), every real-analytic `1`-parameter family `I ∋ t ↦ g_t` of smooth Riemannian
metrics on `M`, and every `u ∈ H^{1/2}(∂M)`, the Dirichlet-to-Neumann curve
`t ↦ DN_t(u) ∈ H^{-1/2}(∂M)` is real-analytic on `I`. -/
theorem OMA.solution : type_of% @OMA.S_mo_458801.main := by
  intro n _ hn M _ _ _ _ _ _ _ hbdry I hI g hg t₀ ht₀ H1 _ _ _ ι hH1 Hhalf _ _ _ Tr hTr DN hDN u
  exact Mo458801.analyticOnNhd_dirichletToNeumann
    n hn M hbdry I hI g hg t₀ ht₀ H1 ι hH1 Hhalf Tr hTr DN hDN u
