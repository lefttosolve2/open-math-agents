import OMAStatements.S_mo_184241

/-!
# Disproof of global reducibility for universal coverings of locally reducible manifolds

We construct a smooth complete connected simply connected Riemannian metric on `ℝ³` of the form
`g = (1 + f₁(x, y) + f₂(x, z)) dx² + dy² + dz²`, where `f₁` and `f₂` are smooth nonnegative
compactly supported bumps concentrated near `(-2, 0)` and `(2, 0)` respectively. Every point
lies in one of the open regions `{x < 0}`, `{x > 0}`, or `{-1 < x < 1}`, each of which splits
isometrically as a `2 + 1` Riemannian product, yet `M` (which equals its own universal cover)
has no global nontrivial Riemannian product decomposition because the unique local parallel
line forced by curvature at `(-2, 0, 0)` is `ℝ · ∂_z` while that forced at `(2, 0, 0)` is
`ℝ · ∂_y`, yielding two orthogonal unit directions in the same line at `(0, 0, 0)`.
-/

noncomputable section

namespace MO184241

open OMA.S_mo_184241 Bundle Set Filter MeasureTheory Manifold
open scoped Bundle ContDiff Manifold Topology ENNReal

/-! ### Section 1: Diagonal Riemannian metrics on `Euc (k + 1)` -/

def proj0CLM (k : ℕ) : Euc (k + 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))

def diagForm {k : ℕ} (c : ℝ) : Euc (k + 1) →L[ℝ] Euc (k + 1) →L[ℝ] ℝ :=
  let b1 : Euc (k + 1) →L[ℝ] Euc (k + 1) →L[ℝ] ℝ := innerSL ℝ
  b1 + (c - 1) • (proj0CLM k).smulRight (proj0CLM k)

lemma diagForm_apply {k : ℕ} (c : ℝ) (v w : Euc (k + 1)) :
    diagForm c v w = c * (v 0 * w 0) + ∑ i : Fin k, v i.succ * w i.succ := by
  change inner ℝ v w + (c - 1) * (v 0 * w 0) = _
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm (w _) (v _)]
  ring

lemma diagForm_pos {k : ℕ} {c : ℝ} (hc : 0 < c) {v : Euc (k + 1)} (hv : v ≠ 0) :
    0 < diagForm c v v := by
  rw [diagForm_apply]
  have hnn : 0 ≤ c * (v 0 * v 0) := mul_nonneg hc.le (mul_self_nonneg _)
  have hsum : 0 ≤ ∑ i : Fin k, v i.succ * v i.succ :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  by_contra hle
  push Not at hle
  have h0 : v 0 = 0 := by
    have : c * (v 0 * v 0) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact mul_self_eq_zero.mp h
  have hs : ∀ i : Fin k, v i.succ = 0 := by
    have hseq : ∑ i : Fin k, v i.succ * v i.succ = 0 := by linarith
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (v j.succ))).mp
      hseq i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  apply hv
  ext j
  exact Fin.cases h0 hs j

lemma diagForm_ge_min {k : ℕ} {c m : ℝ} (hm : m ≤ min c 1) (v : Euc (k + 1)) :
    m * ‖v‖ ^ 2 ≤ diagForm c v v := by
  rw [diagForm_apply, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_succ, mul_add]
  have hmc : m ≤ c := hm.trans (min_le_left _ _)
  have hm1 : m ≤ 1 := hm.trans (min_le_right _ _)
  refine add_le_add ?_ ?_
  · simp only [Real.norm_eq_abs, sq_abs]; rw [sq]
    exact mul_le_mul_of_nonneg_right hmc (mul_self_nonneg _)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Real.norm_eq_abs, sq_abs]; rw [sq]
    have := mul_le_mul_of_nonneg_right hm1 (mul_self_nonneg (v i.succ)); linarith

lemma diagForm_le_max {k : ℕ} {c M : ℝ} (hM : max c 1 ≤ M) (v : Euc (k + 1)) :
    diagForm c v v ≤ M * ‖v‖ ^ 2 := by
  rw [diagForm_apply, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_succ, mul_add]
  have hMc : c ≤ M := (le_max_left _ _).trans hM
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  refine add_le_add ?_ ?_
  · simp only [Real.norm_eq_abs, sq_abs]; rw [sq]
    exact mul_le_mul_of_nonneg_right hMc (mul_self_nonneg _)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Real.norm_eq_abs, sq_abs]; rw [sq]
    have := mul_le_mul_of_nonneg_right hM1 (mul_self_nonneg (v i.succ)); linarith

def diagFormT {k : ℕ} (x : Euc (k + 1)) (c : ℝ) :
    TangentSpace 𝓘(ℝ, Euc (k + 1)) x →L[ℝ] TangentSpace 𝓘(ℝ, Euc (k + 1)) x →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun (v : TangentSpace 𝓘(ℝ, Euc (k + 1)) x) =>
        { toLinearMap :=
            { toFun := fun (w : TangentSpace 𝓘(ℝ, Euc (k + 1)) x) => diagForm c v w
              map_add' := fun w₁ w₂ => (diagForm c v).map_add w₁ w₂
              map_smul' := fun r w => (diagForm c v).map_smul r w }
          cont := (diagForm c v).continuous }
      map_add' := fun v₁ v₂ => ContinuousLinearMap.ext fun u =>
        DFunLike.congr_fun ((diagForm c).map_add v₁ v₂) u
      map_smul' := fun r v => ContinuousLinearMap.ext fun u =>
        DFunLike.congr_fun ((diagForm c).map_smul r v) u }
  cont := (diagForm c).continuous

def diagContMDiffMetric {k : ℕ} (α : Euc (k + 1) → ℝ)
    (hα : ContDiff ℝ ∞ α) (hpos : ∀ x, 0 < α x) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Euc (k + 1)) ∞ (Euc (k + 1))
      (fun x : Euc (k + 1) => TangentSpace 𝓘(ℝ, Euc (k + 1)) x) where
  inner x := diagFormT x (α x)
  symm x v w := by
    let v' : Euc (k + 1) := v
    let w' : Euc (k + 1) := w
    show diagForm (α x) v' w' = diagForm (α x) w' v'
    rw [diagForm_apply, diagForm_apply]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  pos x v hv := diagForm_pos (hpos x) hv
  isVonNBounded x := by
    let m : ℝ := min (α x) 1
    have hm : 0 < m := lt_min (hpos x) zero_lt_one
    have hsub : {v : Euc (k + 1) | diagForm (α x) v v < 1} ⊆
        Metric.ball (0 : Euc (k + 1)) (Real.sqrt m⁻¹) := by
      intro v hv
      change diagForm (α x) v v < 1 at hv
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : m * ‖v‖ ^ 2 < 1 := (diagForm_ge_min le_rfl v).trans_lt hv
      have h2 : ‖v‖ ^ 2 < m⁻¹ := by
        rw [← one_div, lt_div_iff₀' hm]; exact h1
      rw [← Real.sqrt_sq (norm_nonneg v)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h2
    exact (NormedSpace.isVonNBounded_ball ℝ (Euc (k + 1)) (Real.sqrt m⁻¹)).subset hsub
  contMDiff := by
    let p0 : Euc (k + 1) →L[ℝ] Euc (k + 1) →L[ℝ] ℝ := (proj0CLM k).smulRight (proj0CLM k)
    let b1 : Euc (k + 1) →L[ℝ] Euc (k + 1) →L[ℝ] ℝ := innerSL ℝ
    let n1 : NormedAddCommGroup (Euc (k + 1) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
    let s1 : NormedSpace ℝ (Euc (k + 1) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
    let n2 : NormedAddCommGroup (Euc (k + 1) →L[ℝ] Euc (k + 1) →L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let s2 : NormedSpace ℝ (Euc (k + 1) →L[ℝ] Euc (k + 1) →L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedSpace
    let lin : ℝ →L[ℝ] Euc (k + 1) →L[ℝ] Euc (k + 1) →L[ℝ] ℝ :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) p0
    have hmap : ContDiff ℝ ∞ (fun x : Euc (k + 1) => b1 + lin (α x - 1)) :=
      contDiff_const.add (lin.contDiff.comp (hα.sub contDiff_const))
    intro x
    refine (contMDiffAt_section x).mpr ?_
    refine (hmap.contDiffAt (x := x)).contMDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    have htriv1 :
        (trivializationAt (Euc (k + 1) →L[ℝ] Euc (k + 1) →L[ℝ] ℝ)
          (fun z : Euc (k + 1) =>
            TangentSpace 𝓘(ℝ, Euc (k + 1)) z →L[ℝ] TangentSpace 𝓘(ℝ, Euc (k + 1)) z →L[ℝ] ℝ)
          x ⟨y, diagFormT y (α y)⟩).2 =
        ContinuousLinearMap.inCoordinates (Euc (k + 1)) (TangentSpace 𝓘(ℝ, Euc (k + 1)))
          (Euc (k + 1) →L[ℝ] ℝ) (fun z => TangentSpace 𝓘(ℝ, Euc (k + 1)) z →L[ℝ] ℝ)
          x y x y (diagFormT y (α y)) := rfl
    have hy : y ∈ (trivializationAt (Euc (k + 1) →L[ℝ] ℝ)
        (fun z => TangentSpace 𝓘(ℝ, Euc (k + 1)) z →L[ℝ] ℝ) x).baseSet := by
      simp [chartAt_self_eq]
    have htriv2 : ∀ (φ : TangentSpace 𝓘(ℝ, Euc (k + 1)) y →L[ℝ] ℝ),
        (trivializationAt (Euc (k + 1) →L[ℝ] ℝ)
          (fun z => TangentSpace 𝓘(ℝ, Euc (k + 1)) z →L[ℝ] ℝ) x).continuousLinearMapAt ℝ y φ =
        ContinuousLinearMap.inCoordinates (Euc (k + 1)) (TangentSpace 𝓘(ℝ, Euc (k + 1)))
          ℝ (fun _ : Euc (k + 1) => ℝ) x y x y φ := fun φ => by
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, if_pos hy]
      rfl
    ext v w
    dsimp only
    rw [htriv1, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      htriv2, ContinuousLinearMap.comp_apply]
    simp [ContinuousLinearMap.inCoordinates, diagFormT, diagForm, b1, p0, lin]; rfl

abbrev diagRiemBundle {k : ℕ} (α : Euc (k + 1) → ℝ)
    (hα : ContDiff ℝ ∞ α) (hpos : ∀ x, 0 < α x) :
    RiemannianBundle (fun x : Euc (k + 1) => TangentSpace 𝓘(ℝ, Euc (k + 1)) x) :=
  ⟨(diagContMDiffMetric α hα hpos).toRiemannianMetric⟩

lemma diagEDist_ne_top {k : ℕ} (α : Euc (k + 1) → ℝ)
    (hα : ContDiff ℝ ∞ α) (hpos : ∀ x, 0 < α x) (x y : Euc (k + 1)) :
    letI : RiemannianBundle (fun z : Euc (k + 1) => TangentSpace 𝓘(ℝ, Euc (k + 1)) z) :=
      diagRiemBundle α hα hpos
    riemannianEDist 𝓘(ℝ, Euc (k + 1)) x y ≠ ⊤ := by
  let rb : RiemannianBundle (fun z : Euc (k + 1) => TangentSpace 𝓘(ℝ, Euc (k + 1)) z) :=
    diagRiemBundle α hα hpos
  let γ : ℝ → Euc (k + 1) := fun t => (1 - t) • x + t • y
  have hγ : ContDiff ℝ ∞ γ :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  have hK : IsCompact (γ '' Icc (0 : ℝ) 1) := isCompact_Icc.image hγ.continuous
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hα.continuous.continuousOn
  let M : ℝ := max M0 1
  have hMpos : 0 ≤ M := le_trans zero_le_one (le_max_right _ _)
  have hle : riemannianEDist 𝓘(ℝ, Euc (k + 1)) x y ≤ pathELength 𝓘(ℝ, Euc (k + 1)) γ 0 1 :=
    riemannianEDist_le_pathELength (hγ.contMDiff.contMDiffOn.of_le (by simp))
      (by simp [γ]) (by simp [γ]) zero_le_one
  refine ne_top_of_le_ne_top ?_ hle
  rw [pathELength]
  let C : NNReal := ⟨Real.sqrt M * ‖y - x‖, mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)⟩
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc (k + 1)) γ t 1 : TangentSpace 𝓘(ℝ, Euc (k + 1)) (γ t))‖ₑ ≤
        (C : ℝ≥0∞) := by
    intro t ht
    have hder : HasDerivAt γ (y - x) t := by
      have h1 : HasDerivAt γ ((-1 : ℝ) • x + (1 : ℝ) • y) t :=
        (((hasDerivAt_id t).const_sub (1 : ℝ)).smul_const x).add
          ((hasDerivAt_id t).smul_const y)
      simpa [sub_eq_add_neg, add_comm] using h1
    have hmf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc (k + 1)) γ t 1 = y - x := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ γ t 1 = y - x
      rw [hder.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    have hαle : α (γ t) ≤ M := by
      have h1 : ‖α (γ t)‖ ≤ M0 := hM0 (γ t) ⟨t, ht, rfl⟩
      exact ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h1)).trans (le_max_left _ _)
    have hnsq : diagForm (α (γ t)) (y - x) (y - x) ≤ (C : ℝ) ^ 2 := by
      show _ ≤ (Real.sqrt M * ‖y - x‖) ^ 2
      rw [mul_pow, Real.sq_sqrt hMpos]
      exact diagForm_le_max (max_le hαle (le_max_right _ _)) (y - x)
    let vt : TangentSpace 𝓘(ℝ, Euc (k + 1)) (γ t) := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc (k + 1)) γ t 1
    have hsq' : ‖vt‖ ^ 2 = diagForm (α (γ t)) (y - x) (y - x) := by
      rw [← real_inner_self_eq_norm_sq vt]
      change diagForm (α (γ t)) vt vt = _
      simp [vt, hmf]
    have hn : ‖vt‖ ≤ (C : ℝ) := by
      exact le_of_sq_le_sq (hsq'.trans_le hnsq) C.2
    rw [enorm_eq_nnnorm]
    exact ENNReal.coe_le_coe.mpr hn
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Icc hbd)
  simp

abbrev diagMetricSpace {k : ℕ} (α : Euc (k + 1) → ℝ)
    (hα : ContDiff ℝ ∞ α) (hpos : ∀ x, 0 < α x) : MetricSpace (Euc (k + 1)) :=
  letI : RiemannianBundle (fun z : Euc (k + 1) => TangentSpace 𝓘(ℝ, Euc (k + 1)) z) :=
    diagRiemBundle α hα hpos
  letI : IsContinuousRiemannianBundle (Euc (k + 1))
      (fun z : Euc (k + 1) => TangentSpace 𝓘(ℝ, Euc (k + 1)) z) :=
    ⟨(diagContMDiffMetric α hα hpos).inner,
      (diagContMDiffMetric α hα hpos).contMDiff.continuous, fun _ _ _ => rfl⟩
  (EMetricSpace.ofRiemannianMetric 𝓘(ℝ, Euc (k + 1)) (Euc (k + 1))).toMetricSpace
    (diagEDist_ne_top α hα hpos)

lemma diagIsSmoothBundle {k : ℕ} (α : Euc (k + 1) → ℝ)
    (hα : ContDiff ℝ ∞ α) (hpos : ∀ x, 0 < α x) :
    letI : RiemannianBundle (fun z : Euc (k + 1) => TangentSpace 𝓘(ℝ, Euc (k + 1)) z) :=
      diagRiemBundle α hα hpos
    IsContMDiffRiemannianBundle 𝓘(ℝ, Euc (k + 1)) ∞ (Euc (k + 1))
      (fun z : Euc (k + 1) => TangentSpace 𝓘(ℝ, Euc (k + 1)) z) :=
  let g := diagContMDiffMetric α hα hpos
  letI : RiemannianBundle (fun z : Euc (k + 1) => TangentSpace 𝓘(ℝ, Euc (k + 1)) z) :=
    diagRiemBundle α hα hpos
  ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩

abbrev mkDiagManifold {k : ℕ} (α : Euc (k + 1) → ℝ)
    (hα : ContDiff ℝ ∞ α) (hpos : ∀ x, 0 < α x) :
    RiemannianManifold (k + 1) :=
  { Carrier := Euc (k + 1)
    instMetric := diagMetricSpace α hα hpos
    instCharted := (inferInstance : ChartedSpace (Euc (k + 1)) (Euc (k + 1)))
    instManifold := (inferInstance : IsManifold 𝓘(ℝ, Euc (k + 1)) ∞ (Euc (k + 1)))
    instRiemBundle := diagRiemBundle α hα hpos
    instSmoothBundle := diagIsSmoothBundle α hα hpos
    instIsRiem :=
      @IsRiemannianManifold.mk (Euc (k + 1)) _ _ (Euc (k + 1)) _
        𝓘(ℝ, Euc (k + 1)) (Euc (k + 1)) inferInstance
        (diagMetricSpace α hα hpos).toPseudoEMetricSpace inferInstance
        (diagRiemBundle α hα hpos) (fun _ _ => rfl) }

lemma riemannianEDist_ge_eucl {k : ℕ} (α : Euc (k + 1) → ℝ)
    (hα : ContDiff ℝ ∞ α) (hge1 : ∀ x, 1 ≤ α x) (x y : Euc (k + 1)) :
    edist x y ≤
      (letI : RiemannianBundle (fun z : Euc (k + 1) => TangentSpace 𝓘(ℝ, Euc (k + 1)) z) :=
        diagRiemBundle α hα (fun z => lt_of_lt_of_le zero_lt_one (hge1 z))
      riemannianEDist 𝓘(ℝ, Euc (k + 1)) x y) := by
  have heucl : edist x y = riemannianEDist 𝓘(ℝ, Euc (k + 1)) x y :=
    IsRiemannianManifold.out x y
  have hpoint : ∀ (p : Euc (k + 1)) (v : TangentSpace 𝓘(ℝ, Euc (k + 1)) p),
      ‖v‖ₑ ≤ (letI : RiemannianBundle (fun z : Euc (k + 1) => TangentSpace 𝓘(ℝ, Euc (k + 1)) z) :=
        diagRiemBundle α hα (fun z => lt_of_lt_of_le zero_lt_one (hge1 z)); ‖v‖ₑ) := by
    intro p v
    let vE : Euc (k + 1) := v
    have h1 : ‖vE‖ ^ 2 ≤ diagForm (α p) vE vE := by
      simpa using diagForm_ge_min (c := α p) (m := 1) (le_min (hge1 p) le_rfl) vE
    have he1 : ‖v‖ₑ = ENNReal.ofReal ‖vE‖ := by
      have hv : ‖v‖ = ‖vE‖ := norm_tangentSpace_vectorSpace
      rw [← enorm_norm v, hv, Real.enorm_eq_ofReal (norm_nonneg vE)]
    rw [he1]
    let rb : RiemannianBundle (fun z : Euc (k + 1) => TangentSpace 𝓘(ℝ, Euc (k + 1)) z) :=
      diagRiemBundle α hα (fun z => lt_of_lt_of_le zero_lt_one (hge1 z))
    have h2 : ‖v‖ ^ 2 = diagForm (α p) vE vE := by
      rw [← real_inner_self_eq_norm_sq v]; rfl
    have hn : ‖vE‖ ≤ ‖v‖ := le_of_sq_le_sq (h1.trans_eq h2.symm) (norm_nonneg v)
    have he2 : ‖v‖ₑ = ENNReal.ofReal ‖v‖ := by
      rw [← Real.enorm_eq_ofReal (norm_nonneg v)]; exact (enorm_norm v).symm
    rw [he2]
    exact ENNReal.ofReal_le_ofReal hn
  rw [heucl, riemannianEDist, riemannianEDist]
  exact le_iInf fun γ => le_iInf fun hγ => iInf₂_le_of_le γ hγ
    (lintegral_mono fun t => hpoint (γ t) _)

lemma mkDiagManifold_complete {k : ℕ} (α : Euc (k + 1) → ℝ)
    (hα : ContDiff ℝ ∞ α) (hge1 : ∀ x, 1 ≤ α x) :
    let M := mkDiagManifold α hα (fun x => lt_of_lt_of_le zero_lt_one (hge1 x))
    @CompleteSpace M.Carrier M.instMetric.toUniformSpace := by
  intro M
  let eucMS : MetricSpace (Euc (k + 1)) := inferInstance
  let mES : EMetricSpace (Euc (k + 1)) := M.instMetric.toEMetricSpace
  let mPS : PseudoEMetricSpace (Euc (k + 1)) := mES.toPseudoEMetricSpace
  refine @EMetric.complete_of_cauchySeq_tendsto (Euc (k + 1)) mPS fun u hu => ?_
  have hu_euc : @CauchySeq (Euc (k + 1)) ℕ eucMS.toUniformSpace _ u := by
    rw [@EMetric.cauchySeq_iff _ _ eucMS.toPseudoEMetricSpace _]
    rw [@EMetric.cauchySeq_iff _ _ mPS _] at hu
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn =>
      (riemannianEDist_ge_eucl α hα hge1 (u m) (u n)).trans_lt (hN m hm n hn)⟩
  exact cauchySeq_tendsto_of_complete hu_euc

/-! ### Section 2: The counterexample manifold `M3` on `Euc 3` -/

def bump0 : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def bumpFn (t : ℝ) : ℝ := bump0 t * (1 - t ^ 2)

lemma bumpFn_contDiff : ContDiff ℝ ∞ bumpFn :=
  bump0.contDiff.mul (contDiff_const.sub (contDiff_id.pow 2))

lemma bumpFn_eq_zero {t : ℝ} (ht : 1 / 2 ≤ |t|) : bumpFn t = 0 := by
  have : bump0 t = 0 := bump0.zero_of_le_dist (by change (1 / 2 : ℝ) ≤ dist t 0; simpa [Real.dist_eq] using ht)
  simp [bumpFn, this]

lemma bumpFn_nonneg (t : ℝ) : 0 ≤ bumpFn t := by
  by_cases ht : |t| < 1 / 2
  · have h1 : t ^ 2 ≤ 1 := by nlinarith [abs_lt.mp ht]
    exact mul_nonneg bump0.nonneg (by linarith)
  · rw [bumpFn_eq_zero (not_lt.mp ht)]

lemma bumpFn_eq_near_zero {t : ℝ} (ht : |t| ≤ 1 / 4) : bumpFn t = 1 - t ^ 2 := by
  have : bump0 t = 1 := bump0.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact ht)
  simp [bumpFn, this]

def f1 (x y : ℝ) : ℝ := bumpFn (x + 2) * bumpFn y
def f2 (x z : ℝ) : ℝ := bumpFn (x - 2) * bumpFn z

def coeffA (p : Euc 3) : ℝ := 1 + f1 (p 0) (p 1) + f2 (p 0) (p 2)

lemma coeffA_contDiff : ContDiff ℝ ∞ coeffA := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun p : Euc 3 => p i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hf1 : ContDiff ℝ ∞ (fun p : Euc 3 => f1 (p 0) (p 1)) :=
    (bumpFn_contDiff.comp ((hp 0).add contDiff_const)).mul (bumpFn_contDiff.comp (hp 1))
  have hf2 : ContDiff ℝ ∞ (fun p : Euc 3 => f2 (p 0) (p 2)) :=
    (bumpFn_contDiff.comp ((hp 0).sub contDiff_const)).mul (bumpFn_contDiff.comp (hp 2))
  exact (contDiff_const.add hf1).add hf2

lemma coeffA_ge_one (p : Euc 3) : 1 ≤ coeffA p := by
  have h1 : 0 ≤ f1 (p 0) (p 1) := mul_nonneg (bumpFn_nonneg _) (bumpFn_nonneg _)
  have h2 : 0 ≤ f2 (p 0) (p 2) := mul_nonneg (bumpFn_nonneg _) (bumpFn_nonneg _)
  dsimp [coeffA]; linarith

lemma coeffA_pos (p : Euc 3) : 0 < coeffA p :=
  lt_of_lt_of_le zero_lt_one (coeffA_ge_one p)

lemma f2_eq_zero_of_lt {x : ℝ} (hx : x < 1) (z : ℝ) : f2 x z = 0 := by
  simp [f2, bumpFn_eq_zero (show 1 / 2 ≤ |x - 2| by rw [abs_of_neg (by linarith)]; linarith)]

lemma f1_eq_zero_of_gt {x : ℝ} (hx : -1 < x) (y : ℝ) : f1 x y = 0 := by
  simp [f1, bumpFn_eq_zero (show 1 / 2 ≤ |x + 2| by rw [abs_of_pos (by linarith)]; linarith)]

abbrev M3 : RiemannianManifold 3 := mkDiagManifold coeffA coeffA_contDiff coeffA_pos

abbrev Y1 : RiemannianManifold 1 :=
  mkDiagManifold (fun _ : Euc 1 => (1 : ℝ)) contDiff_const (fun _ => zero_lt_one)

lemma vec3_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c0 c1 c2 : E → ℝ} (h0 : ContDiff ℝ ∞ c0) (h1 : ContDiff ℝ ∞ c1) (h2 : ContDiff ℝ ∞ c2) :
    ContDiff ℝ ∞ (fun x : E => WithLp.toLp 2 ![c0 x, c1 x, c2 x]) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i => by fin_cases i <;> assumption)

lemma vec2_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {c0 c1 : E → ℝ} (h0 : ContDiffOn ℝ ∞ c0 s) (h1 : ContDiffOn ℝ ∞ c1 s) :
    ContDiffOn ℝ ∞ (fun x : E => WithLp.toLp 2 ![c0 x, c1 x]) s :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i => by fin_cases i <;> assumption)

lemma vec1_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c0 : E → ℝ} (h0 : ContDiff ℝ ∞ c0) :
    ContDiff ℝ ∞ (fun x : E => WithLp.toLp 2 ![c0 x]) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i => by fin_cases i; exact h0)

lemma fderiv_vec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c0 c1 c2 : E → ℝ} {d0 d1 d2 : E →L[ℝ] ℝ} {x : E}
    (h0 : HasFDerivAt c0 d0 x) (h1 : HasFDerivAt c1 d1 x) (h2 : HasFDerivAt c2 d2 x) (v : E) :
    fderiv ℝ (fun z : E => WithLp.toLp 2 ![c0 z, c1 z, c2 z]) x v =
      WithLp.toLp 2 ![d0 v, d1 v, d2 v] := by
  have hpi : HasFDerivAt (fun z : E => (![c0 z, c1 z, c2 z] : Fin 3 → ℝ))
      (ContinuousLinearMap.pi ![d0, d1, d2]) x :=
    hasFDerivAt_pi.mpr fun i => by fin_cases i <;> simpa
  have hall := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  have hall' : HasFDerivAt (fun z : E => WithLp.toLp 2 ![c0 z, c1 z, c2 z]) _ x := hall
  rw [hall'.fderiv]
  ext i; fin_cases i <;> rfl

/-! ### Section 3: `M3` is locally reducible -/

lemma M3_locallyReducible : IsLocallyReducible M3 := by
  intro p
  have hp_proj2 : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x : Euc 2 => x i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hp_proj1 : ContDiff ℝ ∞ (fun y : Euc 1 => y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hp_proj3 : ∀ i : Fin 3, ContDiff ℝ ∞ (fun q : Euc 3 => q i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  by_cases hneg : p 0 < 0
  · let U : Set M3.Carrier := {q : Euc 3 | q 0 < 0}
    let α1 : Euc 2 → ℝ := fun x => (1 + f1 (-Real.exp (x 0)) (x 1)) * Real.exp (x 0) ^ 2
    have hα1 : ContDiff ℝ ∞ α1 :=
      (contDiff_const.add
        ((bumpFn_contDiff.comp ((Real.contDiff_exp.comp (hp_proj2 0)).neg.add contDiff_const)).mul
          (bumpFn_contDiff.comp (hp_proj2 1)))).mul
        ((Real.contDiff_exp.comp (hp_proj2 0)).pow 2)
    have hα1_pos : ∀ x, 0 < α1 x := fun x =>
      mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (bumpFn_nonneg _) (bumpFn_nonneg _)))
        (sq_pos_of_pos (Real.exp_pos _))
    let X1 : RiemannianManifold 2 := mkDiagManifold α1 hα1 hα1_pos
    refine ⟨U, 2, 1, X1, Y1, isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const,
      hneg, by decide, by decide, ?_⟩
    let f : Euc 2 × Euc 1 → Euc 3 :=
      fun q => WithLp.toLp 2 ![-Real.exp (q.1 0), q.1 1, q.2 0]
    let g : Euc 3 → Euc 2 × Euc 1 :=
      fun r => (WithLp.toLp 2 ![Real.log (-r 0), r 1], WithLp.toLp 2 ![r 2])
    refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q _; show -Real.exp (q.1 0) < 0; linarith [Real.exp_pos (q.1 0)]
    · intro ⟨x, y⟩
      refine Prod.ext ?_ ?_
      · ext i; fin_cases i
        · simp [f, g]
        · rfl
      · ext i; fin_cases i; rfl
    · intro r (hr : r 0 < 0)
      ext i; fin_cases i
      · show -Real.exp (Real.log (-r 0)) = r 0; rw [Real.exp_log (neg_pos.mpr hr), neg_neg]
      · rfl
      · rfl
    · have hf : ContDiff ℝ ∞ f := vec3_contDiff
        (Real.contDiff_exp.comp ((hp_proj2 0).comp contDiff_fst)).neg
        ((hp_proj2 1).comp contDiff_fst)
        (hp_proj1.comp contDiff_snd)
      exact hf.comp_contMDiff (contMDiff_fst.prodMk_space contMDiff_snd)
    · have hlog : ContDiffOn ℝ ∞ (fun r : Euc 3 => Real.log (-r 0)) U :=
        ContDiffOn.log (hp_proj3 0).neg.contDiffOn (fun r (hr : r 0 < 0) => ne_of_gt (neg_pos.mpr hr))
      exact (vec2_contDiffOn hlog (hp_proj3 1).contDiffOn).contMDiffOn.prodMk
        (vec1_contDiff (hp_proj3 2)).contDiffOn.contMDiffOn
    · intro x y vx wx vy wy
      have hd1 : ∀ (xE : Euc 2) (v : Euc 2), mfderiv 𝓘(ℝ, Euc 2) 𝓘(ℝ, Euc 3) (fun x' : Euc 2 => f (x', y)) xE v =
          WithLp.toLp 2 ![-Real.exp (xE 0) * v 0, v 1, 0] := by
        intro xE v
        have h0e : HasFDerivAt (fun x' : Euc 2 => Real.exp (x' 0))
            (Real.exp (xE 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) xE :=
          HasDerivAt.comp_hasFDerivAt (h₂ := Real.exp) (f := fun x' : Euc 2 => x' 0) xE
            (Real.hasDerivAt_exp (xE 0)) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
        have hfv := fderiv_vec3 (c0 := fun x' : Euc 2 => -Real.exp (x' 0)) (c1 := fun x' : Euc 2 => x' 1) h0e.neg
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (hasFDerivAt_const (y 0) xE) v
        rw [mfderiv_eq_fderiv]; refine hfv.trans ?_
        ext i; fin_cases i <;> (simp; try ring)
      have hd2 : ∀ v : Euc 1, mfderiv 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 3) (fun y' : Euc 1 => f (x, y')) y v =
          WithLp.toLp 2 ![0, 0, v 0] := by
        intro v
        rw [mfderiv_eq_fderiv]
        exact fderiv_vec3 (c2 := fun y' : Euc 1 => y' 0)
          (hasFDerivAt_const (-Real.exp (x 0)) (y : Euc 1))
          (hasFDerivAt_const (x 1) (y : Euc 1))
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt v
      change diagForm (coeffA (f (x, y))) _ _ = diagForm (α1 x) vx wx + diagForm 1 vy wy
      rw [hd1 x vx, hd1 x wx, hd2 vy, hd2 wy]
      have hA : coeffA (f (x, y)) = 1 + f1 (-Real.exp (x 0)) (x 1) := by
        have hf20 : f2 (-Real.exp (x 0)) (y 0) = 0 :=
          f2_eq_zero_of_lt (by linarith [Real.exp_pos (x 0)]) (y 0)
        simp [coeffA, f, hf20]
      let vx' : Euc 2 := vx; let wx' : Euc 2 := wx; let vy' : Euc 1 := vy; let wy' : Euc 1 := wy
      let vL : Euc 3 := WithLp.toLp 2 ![-Real.exp (x 0) * vx' 0, vx' 1, 0] + WithLp.toLp 2 ![0, 0, vy' 0]
      let wL : Euc 3 := WithLp.toLp 2 ![-Real.exp (x 0) * wx' 0, wx' 1, 0] + WithLp.toLp 2 ![0, 0, wy' 0]
      have hL : diagForm (coeffA (f (x, y))) vL wL =
          (1 + f1 (-Real.exp (x 0)) (x 1)) * ((-Real.exp (x 0) * vx' 0) * (-Real.exp (x 0) * wx' 0)) +
            vx' 1 * wx' 1 + vy' 0 * wy' 0 := by
        rw [hA, diagForm_apply, Fin.sum_univ_two]; simp [vL, wL]; ring
      have hdx : diagForm (α1 x) vx' wx' = α1 x * (vx' 0 * wx' 0) + vx' 1 * wx' 1 := by
        simpa using diagForm_apply (k := 1) (α1 x) vx' wx'
      have hdy : diagForm 1 vy' wy' = vy' 0 * wy' 0 := by
        simpa using diagForm_apply (k := 0) 1 vy' wy'
      refine hL.trans (Eq.trans ?_ (congrArg₂ (· + ·) hdx hdy).symm)
      dsimp [α1]; ring
  · by_cases hpos : 0 < p 0
    · let U : Set M3.Carrier := {q : Euc 3 | 0 < q 0}
      let α2 : Euc 2 → ℝ := fun x => (1 + f2 (Real.exp (x 0)) (x 1)) * Real.exp (x 0) ^ 2
      have hα2 : ContDiff ℝ ∞ α2 :=
        (contDiff_const.add
          ((bumpFn_contDiff.comp ((Real.contDiff_exp.comp (hp_proj2 0)).sub contDiff_const)).mul
            (bumpFn_contDiff.comp (hp_proj2 1)))).mul
          ((Real.contDiff_exp.comp (hp_proj2 0)).pow 2)
      have hα2_pos : ∀ x, 0 < α2 x := fun x =>
        mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (bumpFn_nonneg _) (bumpFn_nonneg _)))
          (sq_pos_of_pos (Real.exp_pos _))
      let X2 : RiemannianManifold 2 := mkDiagManifold α2 hα2 hα2_pos
      refine ⟨U, 2, 1, X2, Y1, isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous,
        hpos, by decide, by decide, ?_⟩
      let f : Euc 2 × Euc 1 → Euc 3 :=
        fun q => WithLp.toLp 2 ![Real.exp (q.1 0), q.2 0, q.1 1]
      let g : Euc 3 → Euc 2 × Euc 1 :=
        fun r => (WithLp.toLp 2 ![Real.log (r 0), r 2], WithLp.toLp 2 ![r 1])
      refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q _; exact Real.exp_pos (q.1 0)
      · intro ⟨x, y⟩
        refine Prod.ext ?_ ?_
        · ext i; fin_cases i
          · simp [f, g]
          · rfl
        · ext i; fin_cases i; rfl
      · intro r (hr : 0 < r 0)
        ext i; fin_cases i
        · show Real.exp (Real.log (r 0)) = r 0; exact Real.exp_log hr
        · rfl
        · rfl
      · exact (vec3_contDiff
          (Real.contDiff_exp.comp ((hp_proj2 0).comp contDiff_fst))
          (hp_proj1.comp contDiff_snd)
          ((hp_proj2 1).comp contDiff_fst)).comp_contMDiff
          (contMDiff_fst.prodMk_space contMDiff_snd)
      · have hlog : ContDiffOn ℝ ∞ (fun r : Euc 3 => Real.log (r 0)) U :=
          ContDiffOn.log (hp_proj3 0).contDiffOn (fun r (hr : 0 < r 0) => ne_of_gt hr)
        exact (vec2_contDiffOn hlog (hp_proj3 2).contDiffOn).contMDiffOn.prodMk
          (vec1_contDiff (hp_proj3 1)).contDiffOn.contMDiffOn
      · intro x y vx wx vy wy
        have hd1 : ∀ (xE : Euc 2) (v : Euc 2), mfderiv 𝓘(ℝ, Euc 2) 𝓘(ℝ, Euc 3) (fun x' : Euc 2 => f (x', y)) xE v =
            WithLp.toLp 2 ![Real.exp (xE 0) * v 0, 0, v 1] := by
          intro xE v
          have h0 : HasFDerivAt (fun x' : Euc 2 => Real.exp (x' 0))
              (Real.exp (xE 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) xE :=
            HasDerivAt.comp_hasFDerivAt (h₂ := Real.exp) (f := fun x' : Euc 2 => x' 0) xE
              (Real.hasDerivAt_exp (xE 0)) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
          have hfv := fderiv_vec3 (c0 := fun x' : Euc 2 => Real.exp (x' 0)) (c2 := fun x' : Euc 2 => x' 1)
            h0 (hasFDerivAt_const (y 0) xE) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt v
          rw [mfderiv_eq_fderiv]; refine hfv.trans ?_
          ext i; fin_cases i <;> (simp; try ring)
        have hd2 : ∀ v : Euc 1, mfderiv 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 3) (fun y' : Euc 1 => f (x, y')) y v =
            WithLp.toLp 2 ![0, v 0, 0] := by
          intro v
          rw [mfderiv_eq_fderiv]
          exact fderiv_vec3 (c1 := fun y' : Euc 1 => y' 0)
            (hasFDerivAt_const (Real.exp (x 0)) (y : Euc 1))
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
            (hasFDerivAt_const (x 1) (y : Euc 1)) v
        change diagForm (coeffA (f (x, y))) _ _ = diagForm (α2 x) vx wx + diagForm 1 vy wy
        rw [hd1 x vx, hd1 x wx, hd2 vy, hd2 wy]
        have hA : coeffA (f (x, y)) = 1 + f2 (Real.exp (x 0)) (x 1) := by
          have hf10 : f1 (Real.exp (x 0)) (y 0) = 0 :=
            f1_eq_zero_of_gt (by linarith [Real.exp_pos (x 0)]) (y 0)
          simp [coeffA, f, hf10]
        let vx' : Euc 2 := vx; let wx' : Euc 2 := wx; let vy' : Euc 1 := vy; let wy' : Euc 1 := wy
        let vL : Euc 3 := WithLp.toLp 2 ![Real.exp (x 0) * vx' 0, 0, vx' 1] + WithLp.toLp 2 ![0, vy' 0, 0]
        let wL : Euc 3 := WithLp.toLp 2 ![Real.exp (x 0) * wx' 0, 0, wx' 1] + WithLp.toLp 2 ![0, wy' 0, 0]
        have hL : diagForm (coeffA (f (x, y))) vL wL =
            (1 + f2 (Real.exp (x 0)) (x 1)) * ((Real.exp (x 0) * vx' 0) * (Real.exp (x 0) * wx' 0)) +
              vy' 0 * wy' 0 + vx' 1 * wx' 1 := by
          rw [hA, diagForm_apply, Fin.sum_univ_two]; simp [vL, wL]; ring
        have hdx : diagForm (α2 x) vx' wx' = α2 x * (vx' 0 * wx' 0) + vx' 1 * wx' 1 := by
          simpa using diagForm_apply (k := 1) (α2 x) vx' wx'
        have hdy : diagForm 1 vy' wy' = vy' 0 * wy' 0 := by
          simpa using diagForm_apply (k := 0) 1 vy' wy'
        refine hL.trans (Eq.trans ?_ (congrArg₂ (· + ·) hdx hdy).symm)
        dsimp [α2]; ring
    · have hp0 : p 0 = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      let U : Set M3.Carrier := {q : Euc 3 | -1 < q 0 ∧ q 0 < 1}
      let φ : ℝ → ℝ := fun t => (2 / Real.pi) * Real.arctan t
      let φ' : ℝ → ℝ := fun t => (2 / Real.pi) * (1 + t ^ 2)⁻¹
      have hφ' : ∀ t, HasDerivAt φ (φ' t) t := fun t => by
        simpa [φ', one_div] using (Real.hasDerivAt_arctan t).const_mul (2 / Real.pi)
      let α0 : Euc 2 → ℝ := fun x => φ' (x 0) ^ 2
      have hα0 : ContDiff ℝ ∞ α0 :=
        ((contDiff_const.mul ((contDiff_const.add ((hp_proj2 0).pow 2)).inv
          (fun x => by positivity)))).pow 2
      have hα0_pos : ∀ x, 0 < α0 x := fun x => by
        dsimp [α0, φ']; have := Real.pi_pos; positivity
      let X0 : RiemannianManifold 2 := mkDiagManifold α0 hα0 hα0_pos
      have hUopen : IsOpen U :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const)
      refine ⟨U, 2, 1, X0, Y1, hUopen, by simp [U, hp0], by decide, by decide, ?_⟩
      let f : Euc 2 × Euc 1 → Euc 3 := fun q => WithLp.toLp 2 ![φ (q.1 0), q.1 1, q.2 0]
      let g : Euc 3 → Euc 2 × Euc 1 :=
        fun r => (WithLp.toLp 2 ![Real.tan ((Real.pi / 2) * r 0), r 1], WithLp.toLp 2 ![r 2])
      have hpi : 0 < Real.pi := Real.pi_pos
      refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q _
        have h1 := Real.neg_pi_div_two_lt_arctan (q.1 0)
        have h2 := Real.arctan_lt_pi_div_two (q.1 0)
        refine ⟨?_, ?_⟩
        · show -1 < (2 / Real.pi) * Real.arctan (q.1 0)
          field_simp; linarith
        · show (2 / Real.pi) * Real.arctan (q.1 0) < 1
          field_simp; linarith
      · intro ⟨x, y⟩
        refine Prod.ext ?_ ?_
        · ext i; fin_cases i
          · show Real.tan ((Real.pi / 2) * ((2 / Real.pi) * Real.arctan (x 0))) = x 0
            have : (Real.pi / 2) * ((2 / Real.pi) * Real.arctan (x 0)) = Real.arctan (x 0) := by
              field_simp
            rw [this, Real.tan_arctan]
          · rfl
        · ext i; fin_cases i; rfl
      · intro r ⟨hr1, hr2⟩
        ext i; fin_cases i
        · show (2 / Real.pi) * Real.arctan (Real.tan ((Real.pi / 2) * r 0)) = r 0
          have ha1 : -(Real.pi / 2) < (Real.pi / 2) * r 0 := by nlinarith
          have ha2 : (Real.pi / 2) * r 0 < Real.pi / 2 := by nlinarith
          rw [Real.arctan_tan ha1 ha2]; field_simp
        · rfl
        · rfl
      · exact (vec3_contDiff
          (contDiff_const.mul (Real.contDiff_arctan.comp ((hp_proj2 0).comp contDiff_fst)))
          ((hp_proj2 1).comp contDiff_fst)
          (hp_proj1.comp contDiff_snd)).comp_contMDiff
          (contMDiff_fst.prodMk_space contMDiff_snd)
      · have htan : ContDiffOn ℝ ∞ (fun r : Euc 3 => Real.tan ((Real.pi / 2) * r 0)) U := by
            intro r ⟨hr1, hr2⟩
            have ha1 : -(Real.pi / 2) < (Real.pi / 2) * r 0 := by nlinarith
            have ha2 : (Real.pi / 2) * r 0 < Real.pi / 2 := by nlinarith
            have hcos : Real.cos ((Real.pi / 2) * r 0) ≠ 0 :=
              ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨ha1, ha2⟩)
            have hsc : ContDiffAt ℝ ∞ (fun q : Euc 3 => Real.sin ((Real.pi / 2) * q 0) /
                Real.cos ((Real.pi / 2) * q 0)) r :=
              ((contDiff_const.mul (hp_proj3 0)).sin.contDiffAt).div
                ((contDiff_const.mul (hp_proj3 0)).cos.contDiffAt) hcos
            simpa only [Real.tan_eq_sin_div_cos] using hsc.contDiffWithinAt
        exact (vec2_contDiffOn htan (hp_proj3 1).contDiffOn).contMDiffOn.prodMk
          (vec1_contDiff (hp_proj3 2)).contDiffOn.contMDiffOn
      · intro x y vx wx vy wy
        have hd1 : ∀ (xE : Euc 2) (v : Euc 2), mfderiv 𝓘(ℝ, Euc 2) 𝓘(ℝ, Euc 3) (fun x' : Euc 2 => f (x', y)) xE v =
            WithLp.toLp 2 ![φ' (xE 0) * v 0, v 1, 0] := by
          intro xE v
          have h0 : HasFDerivAt (fun x' : Euc 2 => φ (x' 0))
              (φ' (xE 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) xE :=
            HasDerivAt.comp_hasFDerivAt (h₂ := φ) (f := fun x' : Euc 2 => x' 0) xE (hφ' (xE 0)) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
          have hfv := fderiv_vec3 (c0 := fun x' : Euc 2 => φ (x' 0)) (c1 := fun x' : Euc 2 => x' 1)
            h0 (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (hasFDerivAt_const (y 0) xE) v
          rw [mfderiv_eq_fderiv]; refine hfv.trans ?_
          ext i; fin_cases i <;> (simp; try ring)
        have hd2 : ∀ v : Euc 1, mfderiv 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 3) (fun y' : Euc 1 => f (x, y')) y v =
            WithLp.toLp 2 ![0, 0, v 0] := by
          intro v
          rw [mfderiv_eq_fderiv]
          exact fderiv_vec3 (c2 := fun y' : Euc 1 => y' 0)
            (hasFDerivAt_const (φ (x 0)) (y : Euc 1))
            (hasFDerivAt_const (x 1) (y : Euc 1))
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt v
        change diagForm (coeffA (f (x, y))) _ _ = diagForm (α0 x) vx wx + diagForm 1 vy wy
        rw [hd1 x vx, hd1 x wx, hd2 vy, hd2 wy]
        have hφ_bd : -1 < φ (x 0) ∧ φ (x 0) < 1 := by
          have h1 := Real.neg_pi_div_two_lt_arctan (x 0)
          have h2 := Real.arctan_lt_pi_div_two (x 0)
          constructor <;> (dsimp [φ]; field_simp; linarith)
        have hA : coeffA (f (x, y)) = 1 := by
          simp [coeffA, f, f1_eq_zero_of_gt hφ_bd.1, f2_eq_zero_of_lt hφ_bd.2]
        let vx' : Euc 2 := vx; let wx' : Euc 2 := wx; let vy' : Euc 1 := vy; let wy' : Euc 1 := wy
        let vL : Euc 3 := WithLp.toLp 2 ![φ' (x 0) * vx' 0, vx' 1, 0] + WithLp.toLp 2 ![0, 0, vy' 0]
        let wL : Euc 3 := WithLp.toLp 2 ![φ' (x 0) * wx' 0, wx' 1, 0] + WithLp.toLp 2 ![0, 0, wy' 0]
        have hL : diagForm (coeffA (f (x, y))) vL wL =
            (φ' (x 0) * vx' 0) * (φ' (x 0) * wx' 0) + vx' 1 * wx' 1 + vy' 0 * wy' 0 := by
          rw [hA, diagForm_apply, Fin.sum_univ_two]; simp [vL, wL]; ring
        have hdx : diagForm (α0 x) vx' wx' = α0 x * (vx' 0 * wx' 0) + vx' 1 * wx' 1 := by
          simpa using diagForm_apply (k := 1) (α0 x) vx' wx'
        have hdy : diagForm 1 vy' wy' = vy' 0 * wy' 0 := by
          simpa using diagForm_apply (k := 0) 1 vy' wy'
        refine hL.trans (Eq.trans ?_ (congrArg₂ (· + ·) hdx hdy).symm)
        dsimp [α0]; ring

/-! ### Section 4: Levi-Civita covariant derivative and global irreducibility of `M3` -/

def e3 (i : Fin 3) : Euc 3 := EuclideanSpace.single i 1

def partA (i : Fin 3) (p : Euc 3) : ℝ := fderiv ℝ coeffA p (e3 i)

lemma partA_contDiff (i : Fin 3) : ContDiff ℝ ∞ (partA i) :=
  (coeffA_contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

lemma fderiv_coeffA_eq (p w : Euc 3) :
    fderiv ℝ coeffA p w = partA 0 p * w 0 + partA 1 p * w 1 + partA 2 p * w 2 := by
  have hw : w = w 0 • e3 0 + w 1 • e3 1 + w 2 • e3 2 := by
    ext i; fin_cases i <;> simp [e3]
  conv_lhs => rw [hw]
  simp only [map_add, map_smul, smul_eq_mul, partA]
  ring

def covTerm (p w z : Euc 3) : Euc 3 :=
  WithLp.toLp 2
    ![(partA 0 p * (w 0 * z 0) + partA 1 p * (w 0 * z 1 + w 1 * z 0) +
        partA 2 p * (w 0 * z 2 + w 2 * z 0)) / (2 * coeffA p),
      -(partA 1 p * (w 0 * z 0)) / 2,
      -(partA 2 p * (w 0 * z 0)) / 2]

def g3 (p v w : Euc 3) : ℝ := diagForm (coeffA p) v w

lemma g3_eq (p v w : Euc 3) : g3 p v w = coeffA p * (v 0 * w 0) + v 1 * w 1 + v 2 * w 2 := by
  rw [g3, diagForm_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

lemma g3_symm (p v w : Euc 3) : g3 p v w = g3 p w v := by
  simp only [g3_eq]; ring

lemma covTerm_symm (p w z : Euc 3) : covTerm p w z = covTerm p z w := by
  ext i; fin_cases i <;> (dsimp [covTerm]; ring)

lemma covTerm_smul_right (p w z : Euc 3) (c : ℝ) :
    covTerm p w (c • z) = c • covTerm p w z := by
  ext i; fin_cases i <;> (simp [covTerm, PiLp.smul_apply]; ring)

lemma covTerm_metric (p w z1 z2 : Euc 3) :
    g3 p (covTerm p w z1) z2 + g3 p z1 (covTerm p w z2) =
      fderiv ℝ coeffA p w * (z1 0 * z2 0) := by
  have hA : coeffA p ≠ 0 := ne_of_gt (coeffA_pos p)
  rw [g3_eq, g3_eq, fderiv_coeffA_eq]
  dsimp [covTerm]
  field_simp
  ring

lemma deriv_g3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ Z1 Z2 : E → Euc 3} {q d : E}
    (hψ : DifferentiableAt ℝ ψ q)
    (hZ1 : DifferentiableAt ℝ Z1 q) (hZ2 : DifferentiableAt ℝ Z2 q) :
    fderiv ℝ (fun r => g3 (ψ r) (Z1 r) (Z2 r)) q d =
      g3 (ψ q) (fderiv ℝ Z1 q d + covTerm (ψ q) (fderiv ℝ ψ q d) (Z1 q)) (Z2 q) +
      g3 (ψ q) (Z1 q) (fderiv ℝ Z2 q d + covTerm (ψ q) (fderiv ℝ ψ q d) (Z2 q)) := by
  have hcoord : ∀ (F : E → Euc 3), DifferentiableAt ℝ F q → ∀ i : Fin 3,
      HasFDerivAt (fun r => F r i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ F q)) q :=
    fun F hF i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q hF.hasFDerivAt
  have hAc : HasFDerivAt (fun r => coeffA (ψ r))
      ((fderiv ℝ coeffA (ψ q)).comp (fderiv ℝ ψ q)) q :=
    ((coeffA_contDiff.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable one_ne_zero (ψ q)).hasFDerivAt.comp q hψ.hasFDerivAt
  have hfn : (fun r : E => g3 (ψ r) (Z1 r) (Z2 r)) =
      fun r => coeffA (ψ r) * (Z1 r 0 * Z2 r 0) + Z1 r 1 * Z2 r 1 + Z1 r 2 * Z2 r 2 := by
    ext r; exact g3_eq _ _ _
  have hd := (((HasFDerivAt.mul hAc (HasFDerivAt.mul (hcoord Z1 hZ1 0) (hcoord Z2 hZ2 0))).add
    (HasFDerivAt.mul (hcoord Z1 hZ1 1) (hcoord Z2 hZ2 1))).add
    (HasFDerivAt.mul (hcoord Z1 hZ1 2) (hcoord Z2 hZ2 2)))
  have hd_f : fderiv ℝ (fun r => coeffA (ψ r) * (Z1 r 0 * Z2 r 0) +
      Z1 r 1 * Z2 r 1 + Z1 r 2 * Z2 r 2) q = _ := hd.fderiv
  rw [hfn, hd_f]
  have hm := covTerm_metric (ψ q) (fderiv ℝ ψ q d) (Z1 q) (Z2 q)
  rw [g3_eq, g3_eq] at hm ⊢
  have hpr : ∀ (i : Fin 3) (v : Euc 3), (EuclideanSpace.proj (𝕜 := ℝ) i) v = v i := fun _ _ => rfl
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, hpr,
    Pi.mul_apply, smul_eq_mul, PiLp.add_apply]
  linarith

lemma fderiv_of_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {p v : E} {c : ℝ} (hF : DifferentiableAt ℝ F p)
    (hline : HasDerivAt (fun t : ℝ => F (p + t • v)) c 0) :
    fderiv ℝ F p v = c := by
  have hg : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hp0 : p + (0 : ℝ) • v = p := by simp
  have hF0 : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • v) := by rw [hp0]; exact hF.hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ => F (p + t • v)) (fderiv ℝ F p v) 0 :=
    hF0.comp_hasDerivAt (0 : ℝ) hg
  exact hc.unique hline

def IsParallelField (V : Euc 3 → Euc 3) (W : Set (Euc 3)) : Prop :=
  IsOpen W ∧ ContDiffOn ℝ ∞ V W ∧
    (∀ p ∈ W, g3 p (V p) (V p) = 1) ∧
    (∀ p ∈ W, ∀ w : Euc 3, fderiv ℝ V p w + covTerm p w (V p) = 0)

set_option maxHeartbeats 600000 in
lemma parallel_vanish_p1 {V : Euc 3 → Euc 3} {W : Set (Euc 3)}
    (hV : IsParallelField V W) :
    let p1 : Euc 3 := WithLp.toLp 2 ![-2, 0, 0]
    p1 ∈ W → V p1 0 = 0 ∧ V p1 1 = 0 := by
  intro p1 hp1
  rcases hV with ⟨hWopen, hVsmooth, _, hpar⟩
  have hVnhds : W ∈ 𝓝 p1 := hWopen.mem_nhds hp1
  have hA_loc : ∀ᶠ p in 𝓝 p1, coeffA p = 1 + (1 - (p 0 + 2) ^ 2) * (1 - p 1 ^ 2) := by
    have h0 : ContinuousAt (fun p : Euc 3 => p 0) p1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt
    have h1 : ContinuousAt (fun p : Euc 3 => p 1) p1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.continuousAt
    have ev0 : ∀ᶠ p in 𝓝 p1, |p 0 + 2| < 1 / 4 := by
      have : ContinuousAt (fun p : Euc 3 => |p 0 + 2|) p1 := (h0.add continuousAt_const).abs
      exact this.eventually (gt_mem_nhds (by simp [p1]))
    have ev1 : ∀ᶠ p in 𝓝 p1, |p 1| < 1 / 4 :=
      h1.abs.eventually (gt_mem_nhds (by simp [p1]))
    filter_upwards [ev0, ev1] with p hp0 hp1'
    have hx : p 0 < 1 := by linarith [(abs_lt.mp hp0).2]
    simp [coeffA, f1, f2_eq_zero_of_lt hx, bumpFn_eq_near_zero hp0.le, bumpFn_eq_near_zero hp1'.le]
  have hAp1 : coeffA p1 = 2 := by
    have := hA_loc.self_of_nhds; simp [p1] at this; linarith
  let qA : Euc 3 → ℝ := fun p => 1 + (1 - (p 0 + 2) ^ 2) * (1 - p 1 ^ 2)
  have hpart0 : ∀ᶠ p in 𝓝 p1, partA 0 p = -2 * (p 0 + 2) * (1 - p 1 ^ 2) := by
    filter_upwards [hA_loc.eventually_nhds] with p hp
    unfold partA
    rw [Filter.EventuallyEq.fderiv_eq hp]
    have hd : HasFDerivAt qA
        ((-2 * (p 0 + 2) * (1 - p 1 ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
          ((1 - (p 0 + 2) ^ 2) * (-2 * p 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p := by
      have h0 : HasFDerivAt (fun r : Euc 3 => r 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) p :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
      have h1 : HasFDerivAt (fun r : Euc 3 => r 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
      have hsub0 : HasFDerivAt (fun r : Euc 3 => 1 - (r 0 + 2) ^ 2) _ p :=
        ((h0.add_const (2 : ℝ)).pow 2).const_sub (1 : ℝ)
      have hsub1 : HasFDerivAt (fun r : Euc 3 => 1 - r 1 ^ 2) _ p :=
        (h1.pow 2).const_sub (1 : ℝ)
      have htot : HasFDerivAt qA _ p := (hsub0.mul hsub1).const_add (1 : ℝ)
      refine htot.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [add_apply, smul_apply, neg_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
      change (1 - (p 0 + 2) ^ 2) * -(2 * p 1 ^ (2 - 1) * v 1) +
          (1 - p 1 ^ 2) * -(2 * (p 0 + 2) ^ (2 - 1) * v 0) =
        -2 * (p 0 + 2) * (1 - p 1 ^ 2) * v 0 + (1 - (p 0 + 2) ^ 2) * (-2 * p 1) * v 1
      ring
    rw [hd.fderiv]; simp [e3]
  have hpart1 : ∀ᶠ p in 𝓝 p1, partA 1 p = (1 - (p 0 + 2) ^ 2) * (-2 * p 1) := by
    filter_upwards [hA_loc.eventually_nhds] with p hp
    unfold partA
    rw [Filter.EventuallyEq.fderiv_eq hp]
    have hd : HasFDerivAt qA
        ((-2 * (p 0 + 2) * (1 - p 1 ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
          ((1 - (p 0 + 2) ^ 2) * (-2 * p 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p := by
      have h0 : HasFDerivAt (fun r : Euc 3 => r 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) p :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
      have h1 : HasFDerivAt (fun r : Euc 3 => r 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
      have hsub0 : HasFDerivAt (fun r : Euc 3 => 1 - (r 0 + 2) ^ 2) _ p :=
        ((h0.add_const (2 : ℝ)).pow 2).const_sub (1 : ℝ)
      have hsub1 : HasFDerivAt (fun r : Euc 3 => 1 - r 1 ^ 2) _ p :=
        (h1.pow 2).const_sub (1 : ℝ)
      have htot : HasFDerivAt qA _ p := (hsub0.mul hsub1).const_add (1 : ℝ)
      refine htot.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [add_apply, smul_apply, neg_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
      change (1 - (p 0 + 2) ^ 2) * -(2 * p 1 ^ (2 - 1) * v 1) +
          (1 - p 1 ^ 2) * -(2 * (p 0 + 2) ^ (2 - 1) * v 0) =
        -2 * (p 0 + 2) * (1 - p 1 ^ 2) * v 0 + (1 - (p 0 + 2) ^ 2) * (-2 * p 1) * v 1
      ring
    rw [hd.fderiv]; simp [e3]
  have hqA_diff : ∀ p : Euc 3, DifferentiableAt ℝ qA p := fun p => by
    have h0 : DifferentiableAt ℝ (fun r : Euc 3 => r 0) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
    have h1 : DifferentiableAt ℝ (fun r : Euc 3 => r 1) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt
    exact ((((h0.add_const (2 : ℝ)).pow 2).const_sub (1 : ℝ)).mul
      ((h1.pow 2).const_sub (1 : ℝ))).const_add (1 : ℝ)
  have hpart2 : ∀ᶠ p in 𝓝 p1, partA 2 p = 0 := by
    filter_upwards [hA_loc.eventually_nhds] with p hp
    unfold partA; rw [Filter.EventuallyEq.fderiv_eq hp]
    refine fderiv_of_line (hqA_diff p) ?_
    have : (fun t : ℝ => qA (p + t • e3 2)) = fun _ => qA p := by ext t; simp [qA, e3]
    rw [this]; exact hasDerivAt_const 0 (qA p)
  have hp1_p0 : partA 0 p1 = 0 := by simpa [p1] using hpart0.self_of_nhds
  have hp1_p1 : partA 1 p1 = 0 := by simpa [p1] using hpart1.self_of_nhds
  have hp1_p2 : partA 2 p1 = 0 := by simpa [p1] using hpart2.self_of_nhds
  have hg1_diff : DifferentiableAt ℝ (fun p : Euc 3 => (1 - (p 0 + 2) ^ 2) * (-2 * p 1)) p1 := by
    have h0 : DifferentiableAt ℝ (fun r : Euc 3 => r 0) p1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
    have h1 : DifferentiableAt ℝ (fun r : Euc 3 => r 1) p1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt
    exact (((h0.add_const (2 : ℝ)).pow 2).const_sub (1 : ℝ)).mul (h1.const_mul (-2 : ℝ))
  have hdp1_e1 : fderiv ℝ (partA 1) p1 (e3 1) = -2 := by
    rw [Filter.EventuallyEq.fderiv_eq hpart1]
    refine fderiv_of_line hg1_diff ?_
    have : (fun t : ℝ => (1 - ((p1 + t • e3 1) 0 + 2) ^ 2) * (-2 * (p1 + t • e3 1) 1)) =
        fun t => -2 * t := by ext t; simp [p1, e3]
    rw [this]; simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
  have hdp2_e1 : fderiv ℝ (partA 2) p1 (e3 1) = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq hpart2]; simp
  have hVcd : ContDiffAt ℝ ∞ V p1 := hVsmooth.contDiffAt hVnhds
  have hsym : ∀ k : Fin 3,
      fderiv ℝ (fun p => fderiv ℝ (fun q => V q k) p (e3 0)) p1 (e3 1) =
      fderiv ℝ (fun p => fderiv ℝ (fun q => V q k) p (e3 1)) p1 (e3 0) := by
    intro k
    have hk : ContDiffAt ℝ ∞ (fun q => V q k) p1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp p1 hVcd
    have hclm : ∀ w : Euc 3,
        fderiv ℝ (fun p => fderiv ℝ (fun q => V q k) p w) p1 =
        (ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ (fun q => V q k)) p1) := by
      intro w
      exact ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p1
        (((hk.fderiv_right (m := (2 : ℕ∞)) (by decide)).differentiableAt
          (by decide)).hasFDerivAt)).fderiv
    rw [hclm (e3 0), hclm (e3 1)]
    have h2 : ContDiffAt ℝ 2 (fun q => V q k) p1 := hk.of_le (by decide)
    exact h2.isSymmSndFDerivAt (by simp) (e3 1) (e3 0)
  have hVk_deriv : ∀ p ∈ W, ∀ i k : Fin 3,
      fderiv ℝ (fun q => V q k) p (e3 i) = -covTerm p (e3 i) (V p) k := by
    intro p hp i k
    have hd : DifferentiableAt ℝ V p := (hVsmooth.contDiffAt (hWopen.mem_nhds hp)).differentiableAt (by decide)
    have hfk : fderiv ℝ (fun q => V q k) p = (EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ V p) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p hd.hasFDerivAt).fderiv
    have := congrArg (fun u : Euc 3 => u k) (hpar p hp (e3 i))
    rw [hfk, ContinuousLinearMap.comp_apply]
    change (fderiv ℝ V p (e3 i)) k = -(covTerm p (e3 i) (V p)) k
    simp only [PiLp.add_apply, PiLp.zero_apply] at this
    linarith
  have hV0_diff : ∀ k : Fin 3, DifferentiableAt ℝ (fun q => V q k) p1 :=
    fun k => ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp p1 hVcd).differentiableAt (by decide)
  have hV0_eq : V p1 0 = 0 := by
    have hs1 := hsym 1
    have he0 : (fun p => fderiv ℝ (fun q => V q 1) p (e3 0)) =ᶠ[𝓝 p1]
        fun p => (1 / 2 : ℝ) * (partA 1 p * V p 0) := by
      filter_upwards [hVnhds] with p hp
      rw [hVk_deriv p hp 0 1]; simp [covTerm, e3]; ring
    have he1 : (fun p => fderiv ℝ (fun q => V q 1) p (e3 1)) =ᶠ[𝓝 p1] fun _ => 0 := by
      filter_upwards [hVnhds] with p hp
      rw [hVk_deriv p hp 1 1]; simp [covTerm, e3]
    rw [he0.fderiv_eq, he1.fderiv_eq] at hs1
    have hd := (((partA_contDiff 1).differentiable (by decide) p1).hasFDerivAt.mul
      (hV0_diff 0).hasFDerivAt).const_mul (1 / 2 : ℝ)
    have hd_f : fderiv ℝ (fun p => (1 / 2 : ℝ) * (partA 1 p * V p 0)) p1 = _ := hd.fderiv
    rw [hd_f] at hs1
    simp [hp1_p1, hdp1_e1] at hs1
    exact hs1
  have hV1_eq : V p1 1 = 0 := by
    have hs0 := hsym 0
    have he0 : (fun p => fderiv ℝ (fun q => V q 0) p (e3 0)) =ᶠ[𝓝 p1]
        fun p => -(partA 0 p * V p 0 + partA 1 p * V p 1 + partA 2 p * V p 2) *
          (2 * coeffA p)⁻¹ := by
      filter_upwards [hVnhds] with p hp
      rw [hVk_deriv p hp 0 0]; simp [covTerm, e3, div_eq_mul_inv]; ring
    have he1 : (fun p => fderiv ℝ (fun q => V q 0) p (e3 1)) =ᶠ[𝓝 p1]
        fun p => -(partA 1 p * V p 0) * (2 * coeffA p)⁻¹ := by
      filter_upwards [hVnhds] with p hp
      rw [hVk_deriv p hp 1 0]; simp [covTerm, e3, div_eq_mul_inv]
    rw [he0.fderiv_eq, he1.fderiv_eq] at hs0
    let num0 : Euc 3 → ℝ := fun p => partA 0 p * V p 0 + partA 1 p * V p 1 + partA 2 p * V p 2
    have hnum0_p1 : num0 p1 = 0 := by simp [num0, hp1_p0, hp1_p1, hp1_p2]
    have hdnum0 := ((((partA_contDiff 0).differentiable (by decide) p1).hasFDerivAt.mul
      (hV0_diff 0).hasFDerivAt).add
      (((partA_contDiff 1).differentiable (by decide) p1).hasFDerivAt.mul
        (hV0_diff 1).hasFDerivAt)).add
      (((partA_contDiff 2).differentiable (by decide) p1).hasFDerivAt.mul
        (hV0_diff 2).hasFDerivAt)
    have hinv : DifferentiableAt ℝ (fun p => (2 * coeffA p)⁻¹) p1 :=
      ((contDiff_const.mul coeffA_contDiff).inv (fun p => ne_of_gt (by linarith [coeffA_pos p]))).differentiable
        (by decide) p1
    have hlhs := hdnum0.neg.mul hinv.hasFDerivAt
    have hdnum1 := (((partA_contDiff 1).differentiable (by decide) p1).hasFDerivAt.mul
      (hV0_diff 0).hasFDerivAt)
    have hrhs := hdnum1.neg.mul hinv.hasFDerivAt
    have hlhs_f : fderiv ℝ (fun p => -num0 p * (2 * coeffA p)⁻¹) p1 = _ := hlhs.fderiv
    have hrhs_f : fderiv ℝ (fun p => -(partA 1 p * V p 0) * (2 * coeffA p)⁻¹) p1 = _ := hrhs.fderiv
    rw [hlhs_f, hrhs_f] at hs0
    simp [hp1_p0, hp1_p1, hp1_p2, hdp1_e1, hdp2_e1, hAp1, hV0_eq] at hs0
    linarith
  exact ⟨hV0_eq, hV1_eq⟩

lemma parallel_vanish_p2 {V : Euc 3 → Euc 3} {W : Set (Euc 3)}
    (hV : IsParallelField V W) :
    let p2 : Euc 3 := WithLp.toLp 2 ![2, 0, 0]
    p2 ∈ W → V p2 0 = 0 ∧ V p2 2 = 0 := by
  intro p2 hp2
  have hScont : Continuous (fun p : Euc 3 => WithLp.toLp 2 ![-p 0, p 2, p 1]) :=
    (vec3_contDiff (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.neg
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).continuous
  let S : Euc 3 ≃L[ℝ] Euc 3 :=
    { toFun := fun p => WithLp.toLp 2 ![-p 0, p 2, p 1]
      map_add' := fun p q => by
        ext i; fin_cases i
        · show -(p 0 + q 0) = -p 0 + -q 0; ring
        · rfl
        · rfl
      map_smul' := fun c p => by ext i; fin_cases i <;> (change _ = c * _; simp [mul_neg])
      invFun := fun p => WithLp.toLp 2 ![-p 0, p 2, p 1]
      left_inv := fun p => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext i; fin_cases i <;> simp
      continuous_toFun := hScont
      continuous_invFun := hScont }
  have hb_even : ∀ t, bumpFn (-t) = bumpFn t := by
    intro t
    have : bump0 (-t) = bump0 t := bump0.neg t
    simp [bumpFn, this]
  have hAS : coeffA ∘ S = coeffA := by
    ext p; simp [S, coeffA, f1, f2]
    have h1 : bumpFn (-p 0 + 2) = bumpFn (p 0 - 2) := by
      rw [← hb_even (-p 0 + 2)]; congr 1; ring
    have h2 : bumpFn (-p 0 - 2) = bumpFn (p 0 + 2) := by
      rw [← hb_even (-p 0 - 2)]; congr 1; ring
    rw [h1, h2]; ring
  have hpA0 : ∀ p, partA 0 (S p) = -partA 0 p := by
    intro p
    have hc : fderiv ℝ (coeffA ∘ S) p (e3 0) = fderiv ℝ coeffA (S p) (S (e3 0)) := by
      exact DFunLike.congr_fun ((coeffA_contDiff.differentiable (by decide) (S p)).hasFDerivAt.comp p S.hasFDerivAt).fderiv (e3 0)
    have hSe0 : S (e3 0) = -e3 0 := by ext i; fin_cases i <;> simp [S, e3]
    rw [hAS, hSe0, map_neg] at hc; unfold partA; linarith
  have hpA1 : ∀ p, partA 1 (S p) = partA 2 p := by
    intro p
    have hc : fderiv ℝ (coeffA ∘ S) p (e3 2) = fderiv ℝ coeffA (S p) (S (e3 2)) :=
      DFunLike.congr_fun ((coeffA_contDiff.differentiable (by decide) (S p)).hasFDerivAt.comp p S.hasFDerivAt).fderiv (e3 2)
    have hSe : S (e3 2) = e3 1 := by ext i; fin_cases i <;> simp [S, e3]
    rw [hAS, hSe] at hc; exact hc.symm
  have hpA2 : ∀ p, partA 2 (S p) = partA 1 p := by
    intro p
    have hc : fderiv ℝ (coeffA ∘ S) p (e3 1) = fderiv ℝ coeffA (S p) (S (e3 1)) :=
      DFunLike.congr_fun ((coeffA_contDiff.differentiable (by decide) (S p)).hasFDerivAt.comp p S.hasFDerivAt).fderiv (e3 1)
    have hSe : S (e3 1) = e3 2 := by ext i; fin_cases i <;> simp [S, e3]
    rw [hAS, hSe] at hc; exact hc.symm
  have hcovS : ∀ p w z, S (covTerm (S p) (S w) (S z)) = covTerm p w z := by
    intro p w z
    have hS0 : ∀ u : Euc 3, (S u) 0 = -u 0 := fun _ => rfl
    have hS1 : ∀ u : Euc 3, (S u) 1 = u 2 := fun _ => rfl
    have hS2 : ∀ u : Euc 3, (S u) 2 = u 1 := fun _ => rfl
    have hAp : coeffA (S p) = coeffA p := congrFun hAS p
    ext i; fin_cases i
    · change -((partA 0 (S p) * ((S w) 0 * (S z) 0) + partA 1 (S p) * ((S w) 0 * (S z) 1 + (S w) 1 * (S z) 0) +
          partA 2 (S p) * ((S w) 0 * (S z) 2 + (S w) 2 * (S z) 0)) / (2 * coeffA (S p))) =
        (partA 0 p * (w 0 * z 0) + partA 1 p * (w 0 * z 1 + w 1 * z 0) +
          partA 2 p * (w 0 * z 2 + w 2 * z 0)) / (2 * coeffA p)
      rw [hpA0, hpA1, hpA2, hAp, hS0 w, hS0 z, hS1 w, hS1 z, hS2 w, hS2 z]; ring
    · change -(partA 2 (S p) * ((S w) 0 * (S z) 0)) / 2 = -(partA 1 p * (w 0 * z 0)) / 2
      rw [hpA2, hS0 w, hS0 z]; ring
    · change -(partA 1 (S p) * ((S w) 0 * (S z) 0)) / 2 = -(partA 2 p * (w 0 * z 0)) / 2
      rw [hpA1, hS0 w, hS0 z]; ring
  rcases hV with ⟨hWopen, hVsmooth, hunit, hpar⟩
  let V' : Euc 3 → Euc 3 := fun p => S (V (S p))
  let W' : Set (Euc 3) := S ⁻¹' W
  have hV' : IsParallelField V' W' := by
    refine ⟨hWopen.preimage S.continuous,
      S.contDiff.comp_contDiffOn (hVsmooth.comp S.contDiff.contDiffOn fun _ h => h), ?_, ?_⟩
    · intro p hp
      have hAp : coeffA (S p) = coeffA p := congrFun hAS p
      have hu := hunit (S p) hp
      simp only [g3_eq] at hu ⊢
      have h0 : V' p 0 = -V (S p) 0 := rfl
      have h1 : V' p 1 = V (S p) 2 := rfl
      have h2 : V' p 2 = V (S p) 1 := rfl
      rw [h0, h1, h2, ← hAp]; linarith
    · intro p (hp : S p ∈ W) w
      have hdV : DifferentiableAt ℝ V (S p) :=
        (hVsmooth.contDiffAt (hWopen.mem_nhds hp)).differentiableAt (by decide)
      have hf : fderiv ℝ V' p w = S (fderiv ℝ V (S p) (S w)) := by
        change fderiv ℝ ((S : Euc 3 → Euc 3) ∘ V ∘ (S : Euc 3 → Euc 3)) p w = _
        exact DFunLike.congr_fun (S.hasFDerivAt.comp p (hdV.hasFDerivAt.comp p S.hasFDerivAt)).fderiv w
      have hSS : S (V' p) = V (S p) := S.symm_apply_apply (V (S p))
      rw [hf, ← hcovS p w (V' p), hSS, ← map_add, hpar (S p) hp (S w), map_zero]
  let p1 : Euc 3 := WithLp.toLp 2 ![-2, 0, 0]
  have hSp1 : S p1 = p2 := by ext i; fin_cases i <;> simp [S, p1, p2]
  have ⟨h0, h1⟩ := parallel_vanish_p1 hV' (show S p1 ∈ W by rwa [hSp1])
  have h0' : -V (S p1) 0 = 0 := h0
  have h1' : V (S p1) 2 = 0 := h1
  rw [hSp1] at h0' h1'
  exact ⟨by linarith, h1'⟩

/-! ### Section 5: Parallel line field from a global product decomposition -/

lemma koszul_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → Euc 3} {q ds d1 d2 : E} (hψcd : ContDiffAt ℝ ∞ ψ q) :
    2 * g3 (ψ q)
        (fderiv ℝ (fun r => fderiv ℝ ψ r ds) q d1 +
          covTerm (ψ q) (fderiv ℝ ψ q d1) (fderiv ℝ ψ q ds))
        (fderiv ℝ ψ q d2) =
      fderiv ℝ (fun r => g3 (ψ r) (fderiv ℝ ψ r ds) (fderiv ℝ ψ r d2)) q d1 +
      fderiv ℝ (fun r => g3 (ψ r) (fderiv ℝ ψ r d1) (fderiv ℝ ψ r d2)) q ds -
      fderiv ℝ (fun r => g3 (ψ r) (fderiv ℝ ψ r d1) (fderiv ℝ ψ r ds)) q d2 := by
  have hψd : DifferentiableAt ℝ ψ q := hψcd.differentiableAt (by decide)
  have hZd : ∀ d : E, DifferentiableAt ℝ (fun r => fderiv ℝ ψ r d) q := fun d =>
    ((hψcd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      contDiffAt_const).differentiableAt (by decide)
  have hcomm : ∀ a1 a2 : E,
      fderiv ℝ (fun r => fderiv ℝ ψ r a2) q a1 +
        covTerm (ψ q) (fderiv ℝ ψ q a1) (fderiv ℝ ψ q a2) =
      fderiv ℝ (fun r => fderiv ℝ ψ r a1) q a2 +
        covTerm (ψ q) (fderiv ℝ ψ q a2) (fderiv ℝ ψ q a1) := by
    intro a1 a2
    have hclm : ∀ b : E, fderiv ℝ (fun r => fderiv ℝ ψ r b) q =
        (ContinuousLinearMap.apply ℝ (Euc 3) b).comp (fderiv ℝ (fderiv ℝ ψ) q) := fun b =>
      ((ContinuousLinearMap.apply ℝ (Euc 3) b).hasFDerivAt.comp q
        ((hψcd.fderiv_right (m := (2 : ℕ∞))
          (by decide : ((2 : ℕ∞) + 1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiableAt
          (by decide)).hasFDerivAt).fderiv
    have hs : fderiv ℝ (fun r => fderiv ℝ ψ r a2) q a1 =
        fderiv ℝ (fun r => fderiv ℝ ψ r a1) q a2 := by
      rw [hclm a2, hclm a1]
      have h2 : ContDiffAt ℝ 2 ψ q := hψcd.of_le (by decide)
      exact h2.isSymmSndFDerivAt (by simp) a1 a2
    rw [hs, covTerm_symm]
  have e1 := deriv_g3 hψd (hZd ds) (hZd d2) (d := d1)
  have e2 := deriv_g3 hψd (hZd d1) (hZd d2) (d := ds)
  have e3' := deriv_g3 hψd (hZd d1) (hZd ds) (d := d2)
  let N : E → E → Euc 3 := fun a1 a2 =>
    fderiv ℝ (fun r => fderiv ℝ ψ r a2) q a1 +
      covTerm (ψ q) (fderiv ℝ ψ q a1) (fderiv ℝ ψ q a2)
  have hNcomm : ∀ a1 a2 : E, N a1 a2 = N a2 a1 := hcomm
  rw [e1, e2, e3']
  change 2 * g3 (ψ q) (N d1 ds) (fderiv ℝ ψ q d2) =
    (g3 (ψ q) (N d1 ds) (fderiv ℝ ψ q d2) + g3 (ψ q) (fderiv ℝ ψ q ds) (N d1 d2)) +
    (g3 (ψ q) (N ds d1) (fderiv ℝ ψ q d2) + g3 (ψ q) (fderiv ℝ ψ q d1) (N ds d2)) -
    (g3 (ψ q) (N d2 d1) (fderiv ℝ ψ q ds) + g3 (ψ q) (fderiv ℝ ψ q d1) (N d2 ds))
  rw [hNcomm ds d1, hNcomm ds d2, hNcomm d2 d1,
    g3_symm (ψ q) (fderiv ℝ ψ q ds) (N d1 d2),
    g3_symm (ψ q) (fderiv ℝ ψ q d1) (N d2 ds)]
  ring

lemma vtilde_parallel {a : ℕ} {ψ : Euc a × Euc 1 → Euc 3} {O : Set (Euc a × Euc 1)}
    (hOopen : IsOpen O) (hψ_smooth : ContDiffOn ℝ ∞ ψ O)
    (hdψ_surj : ∀ q ∈ O, Function.Surjective (fderiv ℝ ψ q))
    (horth : ∀ q ∈ O, ∀ u : Euc a,
      g3 (ψ q) (fderiv ℝ ψ q (0, EuclideanSpace.single 0 1)) (fderiv ℝ ψ q (u, 0)) = 0)
    (hG_indep : ∀ q ∈ O, ∀ u1 u2 : Euc a,
      fderiv ℝ (fun r => g3 (ψ r) (fderiv ℝ ψ r (u1, 0)) (fderiv ℝ ψ r (u2, 0))) q
        (0, EuclideanSpace.single 0 1) = 0)
    (hh_indep : ∀ q ∈ O, ∀ u : Euc a,
      fderiv ℝ (fun r => g3 (ψ r) (fderiv ℝ ψ r (0, EuclideanSpace.single 0 1))
        (fderiv ℝ ψ r (0, EuclideanSpace.single 0 1))) q (u, 0) = 0)
    (hh_pos : ∀ q ∈ O, 0 < g3 (ψ q) (fderiv ℝ ψ q (0, EuclideanSpace.single 0 1))
      (fderiv ℝ ψ q (0, EuclideanSpace.single 0 1)))
    (hη_smooth : ContDiffOn ℝ ∞ (fun q => fderiv ℝ ψ q (0, EuclideanSpace.single 0 1)) O)
    (hh_smooth : ContDiffOn ℝ ∞ (fun q =>
      g3 (ψ q) (fderiv ℝ ψ q (0, EuclideanSpace.single 0 1))
        (fderiv ℝ ψ q (0, EuclideanSpace.single 0 1))) O)
    (hc_smooth : ContDiffOn ℝ ∞ (fun q =>
      (Real.sqrt (g3 (ψ q) (fderiv ℝ ψ q (0, EuclideanSpace.single 0 1))
        (fderiv ℝ ψ q (0, EuclideanSpace.single 0 1))))⁻¹) O)
    {q : Euc a × Euc 1} (hq : q ∈ O) (d : Euc a × Euc 1) :
    let ds : Euc a × Euc 1 := (0, EuclideanSpace.single 0 1)
    let η : Euc a × Euc 1 → Euc 3 := fun r => fderiv ℝ ψ r ds
    let hfn : Euc a × Euc 1 → ℝ := fun r => g3 (ψ r) (η r) (η r)
    let cfn : Euc a × Euc 1 → ℝ := fun r => (Real.sqrt (hfn r))⁻¹
    let Vtilde : Euc a × Euc 1 → Euc 3 := fun r => cfn r • η r
    fderiv ℝ Vtilde q d + covTerm (ψ q) (fderiv ℝ ψ q d) (Vtilde q) = 0 := by
  intro ds η hfn cfn Vtilde
  have hkoszul_η : ∀ d1 d2 : Euc a × Euc 1,
      2 * g3 (ψ q) (fderiv ℝ η q d1 + covTerm (ψ q) (fderiv ℝ ψ q d1) (η q))
        (fderiv ℝ ψ q d2) =
        fderiv ℝ (fun r => g3 (ψ r) (η r) (fderiv ℝ ψ r d2)) q d1 +
        fderiv ℝ (fun r => g3 (ψ r) (fderiv ℝ ψ r d1) (fderiv ℝ ψ r d2)) q ds -
        fderiv ℝ (fun r => g3 (ψ r) (fderiv ℝ ψ r d1) (η r)) q d2 :=
    fun _ _ => koszul_coord (hψ_smooth.contDiffAt (hOopen.mem_nhds hq))
  suffices hall : ∀ d2 : Euc a × Euc 1,
      g3 (ψ q) (fderiv ℝ Vtilde q d + covTerm (ψ q) (fderiv ℝ ψ q d) (Vtilde q))
        (fderiv ℝ ψ q d2) = 0 by
    let z := fderiv ℝ Vtilde q d + covTerm (ψ q) (fderiv ℝ ψ q d) (Vtilde q)
    obtain ⟨d2, hd2⟩ := hdψ_surj q hq z
    have hz0 : g3 (ψ q) z z = 0 := by simpa [z, hd2] using hall d2
    by_contra hne
    exact (ne_of_gt (diagForm_pos (coeffA_pos (ψ q)) hne)) hz0
  have hhq : 0 < hfn q := hh_pos q hq
  have hsq : Real.sqrt (hfn q) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hhq)
  have hcd_deriv : ∀ b : Euc a × Euc 1,
      fderiv ℝ cfn q b = -(fderiv ℝ hfn q b) / (2 * hfn q * Real.sqrt (hfn q)) := by
    intro b
    have hhd : HasFDerivAt hfn (fderiv ℝ hfn q) q :=
      (hh_smooth.contDiffAt (hOopen.mem_nhds hq)).differentiableAt (by decide) |>.hasFDerivAt
    have hsd : HasFDerivAt (fun r => Real.sqrt (hfn r))
        ((1 / (2 * Real.sqrt (hfn q))) • fderiv ℝ hfn q) q :=
      (Real.hasDerivAt_sqrt (ne_of_gt hhq)).comp_hasFDerivAt q hhd
    have hid : HasFDerivAt cfn _ q := (hasDerivAt_inv hsq).comp_hasFDerivAt q hsd
    rw [hid.fderiv]
    simp only [smul_apply, smul_eq_mul]
    have hss : Real.sqrt (hfn q) ^ 2 = hfn q := Real.sq_sqrt hhq.le
    have hhne : hfn q ≠ 0 := ne_of_gt hhq
    field_simp; rw [hss]; ring
  have hVt_deriv : ∀ b : Euc a × Euc 1,
      fderiv ℝ Vtilde q b + covTerm (ψ q) (fderiv ℝ ψ q b) (Vtilde q) =
        (fderiv ℝ cfn q b) • η q +
          cfn q • (fderiv ℝ η q b + covTerm (ψ q) (fderiv ℝ ψ q b) (η q)) := by
    intro b
    have h1 : DifferentiableAt ℝ cfn q :=
      (hc_smooth.contDiffAt (hOopen.mem_nhds hq)).differentiableAt (by decide)
    have h2 : DifferentiableAt ℝ η q :=
      (hη_smooth.contDiffAt (hOopen.mem_nhds hq)).differentiableAt (by decide)
    have hsm : HasFDerivAt Vtilde _ q := h1.hasFDerivAt.smul h2.hasFDerivAt
    rw [hsm.fderiv]
    change cfn q • fderiv ℝ η q b + (fderiv ℝ cfn q b) • η q + covTerm (ψ q) (fderiv ℝ ψ q b) (cfn q • η q) = _
    rw [covTerm_smul_right, smul_add]; abel
  have hcase : ∀ b d2 : Euc a × Euc 1,
      (b = (b.1, 0) ∨ b = ds) → (d2 = (d2.1, 0) ∨ d2 = ds) →
      g3 (ψ q) (fderiv ℝ Vtilde q b + covTerm (ψ q) (fderiv ℝ ψ q b) (Vtilde q))
        (fderiv ℝ ψ q d2) = 0 := by
    intro b d2 hb hd2
    rw [hVt_deriv b]
    have hlin : ∀ (r1 r2 : ℝ) (v1 v2 w : Euc 3),
        g3 (ψ q) (r1 • v1 + r2 • v2) w = r1 * g3 (ψ q) v1 w + r2 * g3 (ψ q) v2 w := by
      intro r1 r2 v1 v2 w; simp only [g3_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    change g3 (ψ q) ((fderiv ℝ cfn q b) • η q + cfn q • _) _ = 0
    rw [hlin]
    have horth_ev : ∀ u : Euc a, (fun r => g3 (ψ r) (η r) (fderiv ℝ ψ r (u, 0))) =ᶠ[𝓝 q]
        fun _ => 0 := fun u =>
      Filter.eventually_of_mem (hOopen.mem_nhds hq) fun r hr => horth r hr u
    have horth_ev' : ∀ u : Euc a, (fun r => g3 (ψ r) (fderiv ℝ ψ r (u, 0)) (η r)) =ᶠ[𝓝 q]
        fun _ => 0 := fun u =>
      Filter.eventually_of_mem (hOopen.mem_nhds hq) fun r hr =>
        (g3_symm (ψ r) _ _).trans (horth r hr u)
    rcases hb with hb | rfl <;> rcases hd2 with hd2 | rfl
    · rw [hb, hd2]
      have hk := hkoszul_η (b.1, 0) (d2.1, 0)
      rw [(horth_ev d2.1).fderiv_eq, (horth_ev' b.1).fderiv_eq, hG_indep q hq b.1 d2.1] at hk
      simp at hk
      rw [hcd_deriv (b.1, 0), hh_indep q hq b.1, hk]; simp
    · rw [hb]
      have hk := hkoszul_η (b.1, 0) ds
      change _ = fderiv ℝ hfn q (b.1, 0) + _ - _ at hk
      rw [hh_indep q hq b.1, (horth_ev' b.1).fderiv_eq] at hk
      simp at hk
      rw [hcd_deriv (b.1, 0), hh_indep q hq b.1, hk]; simp
    · rw [hd2]
      have hk := hkoszul_η ds (d2.1, 0)
      change _ = _ + _ - fderiv ℝ hfn q (d2.1, 0) at hk
      rw [(horth_ev d2.1).fderiv_eq, hh_indep q hq d2.1] at hk
      simp at hk
      rw [horth q hq d2.1, hk]; simp
    · have hk := hkoszul_η ds ds
      change 2 * g3 (ψ q) _ (η q) = fderiv ℝ hfn q ds + fderiv ℝ hfn q ds - fderiv ℝ hfn q ds at hk
      have hkg : g3 (ψ q) (fderiv ℝ η q ds + covTerm (ψ q) (fderiv ℝ ψ q ds) (η q)) (η q) =
          fderiv ℝ hfn q ds / 2 := by linarith
      change fderiv ℝ cfn q ds * hfn q + cfn q * g3 (ψ q) _ (η q) = 0
      rw [hcd_deriv ds, hkg]
      dsimp [cfn]
      have hne : hfn q ≠ 0 := ne_of_gt hhq
      field_simp; ring
  have hd_split : d = (d.1, 0) + d.2 0 • ds := by
    refine Prod.ext ?_ ?_
    · change d.1 = d.1 + d.2 0 • (0 : Euc a); simp
    · ext i; fin_cases i; change d.2 0 = 0 + d.2 0 * 1; ring
  have hcov_add : ∀ w1 w2 z, covTerm (ψ q) (w1 + w2) z =
      covTerm (ψ q) w1 z + covTerm (ψ q) w2 z := by
    intro w1 w2 z; ext i; fin_cases i <;> (simp [covTerm]; ring)
  have hcov_smul : ∀ (r : ℝ) w z, covTerm (ψ q) (r • w) z = r • covTerm (ψ q) w z := by
    intro r w z; ext i; fin_cases i <;> (simp [covTerm]; ring)
  have hzb : fderiv ℝ Vtilde q d + covTerm (ψ q) (fderiv ℝ ψ q d) (Vtilde q) =
      (fderiv ℝ Vtilde q (d.1, 0) + covTerm (ψ q) (fderiv ℝ ψ q (d.1, 0)) (Vtilde q)) +
      d.2 0 • (fderiv ℝ Vtilde q ds + covTerm (ψ q) (fderiv ℝ ψ q ds) (Vtilde q)) := by
    conv_lhs => rw [hd_split]
    simp only [map_add, map_smul, hcov_add, hcov_smul, smul_add]; abel
  intro d2
  have hd2_split : d2 = (d2.1, 0) + d2.2 0 • ds := by
    refine Prod.ext ?_ ?_
    · change d2.1 = d2.1 + d2.2 0 • (0 : Euc a); simp
    · ext i; fin_cases i; change d2.2 0 = 0 + d2.2 0 * 1; ring
  rw [hzb, hd2_split, map_add, map_smul]
  have hbil : ∀ (r s : ℝ) (u1 u2 w1 w2 : Euc 3),
      g3 (ψ q) (u1 + r • u2) (w1 + s • w2) =
        g3 (ψ q) u1 w1 + s * g3 (ψ q) u1 w2 + r * g3 (ψ q) u2 w1 +
        (r * s) * g3 (ψ q) u2 w2 := by
    intro r s u1 u2 w1 w2
    simp only [g3_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hbil, hcase (d.1, 0) (d2.1, 0) (Or.inl rfl) (Or.inl rfl),
    hcase (d.1, 0) ds (Or.inl rfl) (Or.inr rfl),
    hcase ds (d2.1, 0) (Or.inr rfl) (Or.inl rfl),
    hcase ds ds (Or.inr rfl) (Or.inr rfl)]
  ring

lemma contDiffOn_g3_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ η : E → Euc 3} {O : Set E} (hψ : ContDiffOn ℝ ∞ ψ O) (hη : ContDiffOn ℝ ∞ η O) :
    ContDiffOn ℝ ∞ (fun q => g3 (ψ q) (η q) (η q)) O := by
  have hc : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun q => η q i) O :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hη
  have heq : (fun q => g3 (ψ q) (η q) (η q)) =
      fun q => coeffA (ψ q) * (η q 0 * η q 0) + η q 1 * η q 1 + η q 2 * η q 2 :=
    funext fun _ => g3_eq _ _ _
  rw [heq]
  exact (((coeffA_contDiff.comp_contDiffOn hψ).mul ((hc 0).mul (hc 0))).add
    ((hc 1).mul (hc 1))).add ((hc 2).mul (hc 2))

lemma differentiableAt_g3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ Z1 Z2 : E → Euc 3} {q : E} (hψ : DifferentiableAt ℝ ψ q)
    (h1 : DifferentiableAt ℝ Z1 q) (h2 : DifferentiableAt ℝ Z2 q) :
    DifferentiableAt ℝ (fun r => g3 (ψ r) (Z1 r) (Z2 r)) q := by
  have heq : (fun r => g3 (ψ r) (Z1 r) (Z2 r)) =
      fun r => coeffA (ψ r) * (Z1 r 0 * Z2 r 0) + Z1 r 1 * Z2 r 1 + Z1 r 2 * Z2 r 2 :=
    funext fun _ => g3_eq _ _ _
  rw [heq]
  have hc : ∀ (Z : E → Euc 3), DifferentiableAt ℝ Z q → ∀ i : Fin 3,
      DifferentiableAt ℝ (fun r => Z r i) q :=
    fun Z hZ i => (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp q hZ
  have hA : DifferentiableAt ℝ (fun r => coeffA (ψ r)) q :=
    ((coeffA_contDiff.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable
      one_ne_zero (ψ q)).comp q hψ
  exact (((hA.mul ((hc Z1 h1 0).mul (hc Z2 h2 0))).add
    ((hc Z1 h1 1).mul (hc Z2 h2 1))).add ((hc Z1 h1 2).mul (hc Z2 h2 2)))

lemma g3_unit_span_eq_pair (p u : Euc 3) (hu : g3 p u u = 1) (v : Euc 3) :
    (g3 p v v = 1 ∧ ∃ t : ℝ, v = t • u) ↔ v ∈ ({u, -u} : Set (Euc 3)) := by
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hv1, t, rfl⟩
    have ht2 : t ^ 2 = 1 := by
      have hsm : g3 p (t • u) (t • u) = t ^ 2 * g3 p u u := by
        simp only [g3_eq, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hsm, hu, mul_one] at hv1; exact hv1
    rcases sq_eq_one_iff.mp ht2 with rfl | rfl
    · left; simp
    · right; simp
  · rintro (rfl | rfl)
    · exact ⟨hu, 1, by simp⟩
    · refine ⟨?_, -1, by simp⟩
      have : g3 p (-u) (-u) = g3 p u u := by simp only [g3_eq, PiLp.neg_apply]; ring
      rw [this, hu]

lemma g3_inv_sqrt_unit (p v : Euc 3) (hv : 0 < g3 p v v) :
    g3 p ((Real.sqrt (g3 p v v))⁻¹ • v) ((Real.sqrt (g3 p v v))⁻¹ • v) = 1 := by
  have hsm : g3 p ((Real.sqrt (g3 p v v))⁻¹ • v) ((Real.sqrt (g3 p v v))⁻¹ • v) =
      ((Real.sqrt (g3 p v v))⁻¹) ^ 2 * g3 p v v := by
    simp only [g3_eq, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hsm, inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ (ne_of_gt hv)]

set_option maxHeartbeats 600000 in
lemma exists_local_parallel_of_product1 {a : ℕ} (X : RiemannianManifold a)
    (Y : RiemannianManifold 1) (hiso : IsIsometricToProductOn M3 univ X Y) :
    ∃ L : Euc 3 → Set (Euc 3),
      (∀ p₀ : Euc 3, ∃ V W, p₀ ∈ W ∧ IsParallelField V W ∧
        ∀ p ∈ W, L p = {V p, -V p}) := by
  rcases hiso with ⟨f, g, _, hgf, hfg_u, hf, hg_u, hmetric⟩
  have hfg : ∀ p, f (g p) = p := fun p => hfg_u p (mem_univ p)
  have hg : ContMDiff 𝓘(ℝ, Euc 3) (𝓘(ℝ, Euc a).prod 𝓘(ℝ, Euc 1)) ∞ g :=
    contMDiffOn_univ.mp hg_u
  let L : Euc 3 → Set (Euc 3) := fun p =>
    {v : Euc 3 | g3 p v v = 1 ∧ ∃ vy : TangentSpace 𝓘(ℝ, Euc 1) (g p).2,
      v = mfderiv 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 3) (fun y' => f ((g p).1, y')) (g p).2 vy}
  refine ⟨L, fun p₀ => ?_⟩
  let x₀ : X.Carrier := (g p₀).1
  let y₀ : Y.Carrier := (g p₀).2
  let eX := chartAt (Euc a) x₀
  let eY := chartAt (Euc 1) y₀
  have hx₀ : x₀ ∈ eX.source := mem_chart_source (Euc a) x₀
  have hy₀ : y₀ ∈ eY.source := mem_chart_source (Euc 1) y₀
  let E := Euc a × Euc 1
  let O : Set E := eX.target ×ˢ eY.target
  have hOopen : IsOpen O := eX.open_target.prod eY.open_target
  let q₀ : E := (eX x₀, eY y₀)
  have hq₀ : q₀ ∈ O := ⟨eX.map_source hx₀, eY.map_source hy₀⟩
  let ψ : E → Euc 3 := fun q => f (eX.symm q.1, eY.symm q.2)
  let φ : Euc 3 → E := fun p => (eX (g p).1, eY (g p).2)
  let W : Set (Euc 3) := g ⁻¹' (eX.source ×ˢ eY.source)
  have hWopen : IsOpen W := (eX.open_source.prod eY.open_source).preimage hg.continuous
  have hp₀ : p₀ ∈ W := ⟨hx₀, hy₀⟩
  have hφ_maps : MapsTo φ W O := fun p ⟨h1, h2⟩ => ⟨eX.map_source h1, eY.map_source h2⟩
  have hψ_maps : MapsTo ψ O W := fun q ⟨h1, h2⟩ => by
    change g (f (eX.symm q.1, eY.symm q.2)) ∈ eX.source ×ˢ eY.source
    rw [hgf]; exact ⟨eX.map_target h1, eY.map_target h2⟩
  have hψφ : ∀ p ∈ W, ψ (φ p) = p := fun p ⟨h1, h2⟩ => by
    dsimp [ψ, φ]; rw [eX.left_inv h1, eY.left_inv h2, Prod.mk.eta, hfg]
  have hφψ : ∀ q ∈ O, φ (ψ q) = q := fun q ⟨h1, h2⟩ => by
    dsimp [ψ, φ]; rw [hgf, eX.right_inv h1, eY.right_inv h2]
  have heX_symm : ContMDiffOn 𝓘(ℝ, Euc a) 𝓘(ℝ, Euc a) ∞ eX.symm eX.target :=
    contMDiffOn_chart_symm
  have heY_symm : ContMDiffOn 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 1) ∞ eY.symm eY.target :=
    contMDiffOn_chart_symm
  have hψ_smooth : ContDiffOn ℝ ∞ ψ O := by
    have hmd : ContMDiffOn (𝓘(ℝ, Euc a).prod 𝓘(ℝ, Euc 1)) 𝓘(ℝ, Euc 3) ∞ ψ O :=
      hf.comp_contMDiffOn
        ((heX_symm.comp contMDiff_fst.contMDiffOn fun _ h => h.1).prodMk
          (heY_symm.comp contMDiff_snd.contMDiffOn fun _ h => h.2))
    exact contMDiffOn_iff_contDiffOn.mp (hmd.comp (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff).contMDiffOn fun _ h => h)
  have hφ_smooth : ContDiffOn ℝ ∞ φ W := by
    have hg1 : ContMDiff 𝓘(ℝ, Euc 3) 𝓘(ℝ, Euc a) ∞ (fun p => (g p).1) := contMDiff_fst.comp hg
    have hg2 : ContMDiff 𝓘(ℝ, Euc 3) 𝓘(ℝ, Euc 1) ∞ (fun p => (g p).2) := contMDiff_snd.comp hg
    have hc1 : ContMDiffOn 𝓘(ℝ, Euc 3) 𝓘(ℝ, Euc a) ∞ (fun p => eX (g p).1) W :=
      contMDiffOn_chart.comp hg1.contMDiffOn (fun _ h => h.1)
    have hc2 : ContMDiffOn 𝓘(ℝ, Euc 3) 𝓘(ℝ, Euc 1) ∞ (fun p => eY (g p).2) W :=
      contMDiffOn_chart.comp hg2.contMDiffOn (fun _ h => h.2)
    exact (contMDiffOn_iff_contDiffOn.mp hc1).prodMk (contMDiffOn_iff_contDiffOn.mp hc2)
  let ds : E := (0, EuclideanSpace.single 0 1)
  have hψ_part1 : ∀ q ∈ O, ∀ u : Euc a,
      fderiv ℝ ψ q (u, 0) =
        mfderiv 𝓘(ℝ, Euc a) 𝓘(ℝ, Euc 3) (fun x' => f (x', eY.symm q.2)) (eX.symm q.1)
          (mfderiv 𝓘(ℝ, Euc a) 𝓘(ℝ, Euc a) eX.symm q.1 u) := by
    intro q hq u
    have hcd : DifferentiableAt ℝ ψ q :=
      (hψ_smooth.contDiffAt (hOopen.mem_nhds hq)).differentiableAt (by decide)
    have hlhs : fderiv ℝ (fun u' : Euc a => ψ (u', q.2)) q.1 u = fderiv ℝ ψ q (u, 0) := by
      have h1 : HasFDerivAt (fun u' : Euc a => (u', q.2))
          (ContinuousLinearMap.inl ℝ (Euc a) (Euc 1)) q.1 :=
        (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
      exact DFunLike.congr_fun (hcd.hasFDerivAt.comp q.1 h1).fderiv u
    rw [← hlhs]
    have hfx : MDifferentiableAt 𝓘(ℝ, Euc a) 𝓘(ℝ, Euc 3) (fun x' => f (x', eY.symm q.2))
        (eX.symm q.1) :=
      ((hf.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by decide : (∞ : ℕ∞ω) ≠ 0)) (eX.symm q.1)
    have hex : MDifferentiableAt 𝓘(ℝ, Euc a) 𝓘(ℝ, Euc a) eX.symm q.1 :=
      (heX_symm.contMDiffAt (eX.open_target.mem_nhds hq.1)).mdifferentiableAt (by decide)
    have hcomp := mfderiv_comp q.1 hfx hex
    have hmf_eq : mfderiv 𝓘(ℝ, Euc a) 𝓘(ℝ, Euc 3) (fun u' : Euc a => ψ (u', q.2)) q.1 =
        fderiv ℝ (fun u' : Euc a => ψ (u', q.2)) q.1 :=
      mfderiv_eq_fderiv
    rw [← hmf_eq]; exact DFunLike.congr_fun hcomp u
  have hψ_part2 : ∀ q ∈ O, ∀ s : Euc 1,
      fderiv ℝ ψ q (0, s) =
        mfderiv 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 3) (fun y' => f (eX.symm q.1, y')) (eY.symm q.2)
          (mfderiv 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 1) eY.symm q.2 s) := by
    intro q hq s
    have hcd : DifferentiableAt ℝ ψ q :=
      (hψ_smooth.contDiffAt (hOopen.mem_nhds hq)).differentiableAt (by decide)
    have hlhs : fderiv ℝ (fun s' : Euc 1 => ψ (q.1, s')) q.2 s = fderiv ℝ ψ q (0, s) := by
      have h1 : HasFDerivAt (fun s' : Euc 1 => (q.1, s'))
          (ContinuousLinearMap.inr ℝ (Euc a) (Euc 1)) q.2 :=
        (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
      exact DFunLike.congr_fun (hcd.hasFDerivAt.comp q.2 h1).fderiv s
    rw [← hlhs]
    have hfy : MDifferentiableAt 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 3) (fun y' => f (eX.symm q.1, y'))
        (eY.symm q.2) :=
      ((hf.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by decide : (∞ : ℕ∞ω) ≠ 0)) (eY.symm q.2)
    have hey : MDifferentiableAt 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 1) eY.symm q.2 :=
      (heY_symm.contMDiffAt (eY.open_target.mem_nhds hq.2)).mdifferentiableAt (by decide)
    have hcomp := mfderiv_comp q.2 hfy hey
    have hmf_eq : mfderiv 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 3) (fun s' : Euc 1 => ψ (q.1, s')) q.2 =
        fderiv ℝ (fun s' : Euc 1 => ψ (q.1, s')) q.2 :=
      mfderiv_eq_fderiv
    rw [← hmf_eq]; exact DFunLike.congr_fun hcomp s
  let η : E → Euc 3 := fun q => fderiv ℝ ψ q ds
  have hη_smooth : ContDiffOn ℝ ∞ η O :=
    (hψ_smooth.fderivWithin hOopen.uniqueDiffOn (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffOn_const |>.congr
      (fun q hq => by rw [fderivWithin_of_isOpen hOopen hq])
  let hfn : E → ℝ := fun q => g3 (ψ q) (η q) (η q)
  have hh_smooth : ContDiffOn ℝ ∞ hfn O := contDiffOn_g3_self hψ_smooth hη_smooth
  have hdψ_surj : ∀ q ∈ O, Function.Surjective (fderiv ℝ ψ q) := by
    intro q hq w
    have hqW : ψ q ∈ W := hψ_maps hq
    have hdψ : DifferentiableAt ℝ ψ q :=
      (hψ_smooth.contDiffAt (hOopen.mem_nhds hq)).differentiableAt (by decide)
    have hdφ : DifferentiableAt ℝ φ (ψ q) :=
      (hφ_smooth.contDiffAt (hWopen.mem_nhds hqW)).differentiableAt (by decide)
    refine ⟨fderiv ℝ φ (ψ q) w, ?_⟩
    have hev : ψ ∘ φ =ᶠ[𝓝 (ψ q)] id :=
      Filter.eventually_of_mem (hWopen.mem_nhds hqW) fun p hp => hψφ p hp
    have hqφ : φ (ψ q) = q := hφψ q hq
    have hdψ' : HasFDerivAt ψ (fderiv ℝ ψ q) (φ (ψ q)) := by rw [hqφ]; exact hdψ.hasFDerivAt
    have hc := (hdψ'.comp (ψ q) hdφ.hasFDerivAt).fderiv
    rw [hev.fderiv_eq] at hc
    simpa using (DFunLike.congr_fun hc w).symm
  have hdψ_inj : ∀ q ∈ O, Function.Injective (fderiv ℝ ψ q) := by
    intro q hq d1 d2 heq
    have hqW : ψ q ∈ W := hψ_maps hq
    have hdψ : DifferentiableAt ℝ ψ q :=
      (hψ_smooth.contDiffAt (hOopen.mem_nhds hq)).differentiableAt (by decide)
    have hdφ : DifferentiableAt ℝ φ (ψ q) :=
      (hφ_smooth.contDiffAt (hWopen.mem_nhds hqW)).differentiableAt (by decide)
    have hev : φ ∘ ψ =ᶠ[𝓝 q] id :=
      Filter.eventually_of_mem (hOopen.mem_nhds hq) fun r hr => hφψ r hr
    have hc := (hdφ.hasFDerivAt.comp q hdψ.hasFDerivAt).fderiv
    rw [hev.fderiv_eq] at hc
    have h1 : d1 = fderiv ℝ φ (ψ q) (fderiv ℝ ψ q d1) := by simpa using DFunLike.congr_fun hc d1
    have h2 : d2 = fderiv ℝ φ (ψ q) (fderiv ℝ ψ q d2) := by simpa using DFunLike.congr_fun hc d2
    rw [h1, h2, heq]
  have hh_pos : ∀ q ∈ O, 0 < hfn q := by
    intro q hq
    have hne : η q ≠ 0 := fun h0 => by
      have : ds = 0 := hdψ_inj q hq (by simpa [η] using h0)
      have : (1 : ℝ) = 0 := by simpa [ds] using congrArg (fun r : E => r.2 0) this
      norm_num at this
    exact diagForm_pos (coeffA_pos (ψ q)) hne
  have hg_metric : ∀ q ∈ O, ∀ d1 d2 : E,
      g3 (ψ q) (fderiv ℝ ψ q d1) (fderiv ℝ ψ q d2) =
        inner ℝ (mfderiv 𝓘(ℝ, Euc a) 𝓘(ℝ, Euc a) eX.symm q.1 d1.1)
          (mfderiv 𝓘(ℝ, Euc a) 𝓘(ℝ, Euc a) eX.symm q.1 d2.1) +
        inner ℝ (mfderiv 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 1) eY.symm q.2 d1.2)
          (mfderiv 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 1) eY.symm q.2 d2.2) := by
    intro q hq d1 d2
    have hsplit : ∀ d : E, fderiv ℝ ψ q d = fderiv ℝ ψ q (d.1, 0) + fderiv ℝ ψ q (0, d.2) := by
      intro d; rw [← map_add]; congr 1; exact Prod.ext (add_zero d.1).symm (zero_add d.2).symm
    rw [hsplit d1, hsplit d2, hψ_part1 q hq d1.1, hψ_part1 q hq d2.1,
      hψ_part2 q hq d1.2, hψ_part2 q hq d2.2]
    exact hmetric (eX.symm q.1) (eY.symm q.2) _ _ _ _
  have horth : ∀ q ∈ O, ∀ u : Euc a, g3 (ψ q) (η q) (fderiv ℝ ψ q (u, 0)) = 0 := by
    intro q hq u
    rw [hg_metric q hq ds (u, 0)]
    change inner ℝ ((mfderiv 𝓘(ℝ, Euc a) 𝓘(ℝ, Euc a) eX.symm q.1) 0) _ + inner ℝ _ ((mfderiv 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 1) eY.symm q.2) 0) = 0
    rw [map_zero, map_zero, inner_zero_left, inner_zero_right, add_zero]
  have hG_indep : ∀ q ∈ O, ∀ u1 u2 : Euc a,
      fderiv ℝ (fun r => g3 (ψ r) (fderiv ℝ ψ r (u1, 0)) (fderiv ℝ ψ r (u2, 0))) q ds = 0 := by
    intro q hq u1 u2
    have hev : ∀ᶠ t : ℝ in 𝓝 0, q + t • ds ∈ O :=
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).eventually
        (by simpa using hOopen.mem_nhds hq)
    let F : E → ℝ := fun r => g3 (ψ r) (fderiv ℝ ψ r (u1, 0)) (fderiv ℝ ψ r (u2, 0))
    have hFconst : (fun t : ℝ => F (q + t • ds)) =ᶠ[𝓝 0] fun _ => F q := by
      filter_upwards [hev] with t ht
      dsimp [F]
      have h1 : (q + t • ds).1 = q.1 := by change q.1 + t • (0 : Euc a) = q.1; simp
      rw [hg_metric (q + t • ds) ht (u1, 0) (u2, 0), hg_metric q hq (u1, 0) (u2, 0), h1]
      have hz : ∀ y, inner ℝ ((mfderiv 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 1) eY.symm y) 0) ((mfderiv 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 1) eY.symm y) 0) = 0 := fun y => by rw [map_zero, inner_zero_left]
      exact congrArg _ ((hz _).trans (hz _).symm)
    have hψcd : ContDiffAt ℝ ∞ ψ q := hψ_smooth.contDiffAt (hOopen.mem_nhds hq)
    have hFd : DifferentiableAt ℝ F q := differentiableAt_g3 (hψcd.differentiableAt (by decide))
      (((hψcd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const).differentiableAt (by decide))
      (((hψcd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const).differentiableAt (by decide))
    exact fderiv_of_line hFd ((hasDerivAt_const (0 : ℝ) (F q)).congr_of_eventuallyEq hFconst)
  have hh_indep : ∀ q ∈ O, ∀ u : Euc a, fderiv ℝ hfn q (u, 0) = 0 := by
    intro q hq u
    have hev : ∀ᶠ t : ℝ in 𝓝 0, q + t • (u, (0 : Euc 1)) ∈ O :=
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).eventually
        (by simpa using hOopen.mem_nhds hq)
    have hconst : (fun t : ℝ => hfn (q + t • (u, (0 : Euc 1)))) =ᶠ[𝓝 0] fun _ => hfn q := by
      filter_upwards [hev] with t ht
      dsimp [hfn, η]
      have h2 : (q + t • (u, (0 : Euc 1))).2 = q.2 := by change q.2 + t • (0 : Euc 1) = q.2; simp
      have hrw := hg_metric (q + t • (u, (0 : Euc 1))) ht ds ds
      have hrw0 := hg_metric q hq ds ds
      refine hrw.trans (Eq.trans ?_ hrw0.symm)
      rw [h2]; congr 1; change inner ℝ ((mfderiv 𝓘(ℝ, Euc a) 𝓘(ℝ, Euc a) eX.symm _) 0) _ = inner ℝ ((mfderiv 𝓘(ℝ, Euc a) 𝓘(ℝ, Euc a) eX.symm _) 0) _; simp only [map_zero, inner_zero_left]
    have hd : DifferentiableAt ℝ hfn q :=
      (hh_smooth.contDiffAt (hOopen.mem_nhds hq)).differentiableAt (by decide)
    exact fderiv_of_line hd ((hasDerivAt_const (0 : ℝ) (hfn q)).congr_of_eventuallyEq hconst)
  let cfn : E → ℝ := fun q => (Real.sqrt (hfn q))⁻¹
  have hc_smooth : ContDiffOn ℝ ∞ cfn O := by
    refine ContDiffOn.inv ?_ (fun q hq => ne_of_gt (Real.sqrt_pos.mpr (hh_pos q hq)))
    intro q hq
    exact ((Real.contDiffAt_sqrt (ne_of_gt (hh_pos q hq))).comp q
      (hh_smooth.contDiffAt (hOopen.mem_nhds hq))).contDiffWithinAt
  let Vtilde : E → Euc 3 := fun q => cfn q • η q
  have hVt_smooth : ContDiffOn ℝ ∞ Vtilde O := hc_smooth.smul hη_smooth
  have hVt_par : ∀ q ∈ O, ∀ d : E,
      fderiv ℝ Vtilde q d + covTerm (ψ q) (fderiv ℝ ψ q d) (Vtilde q) = 0 :=
    fun q hq d => vtilde_parallel hOopen hψ_smooth hdψ_surj horth hG_indep hh_indep
      hh_pos hη_smooth hh_smooth hc_smooth hq d
  let V : Euc 3 → Euc 3 := fun p => Vtilde (φ p)
  refine ⟨V, W, hp₀, ⟨hWopen, hVt_smooth.comp hφ_smooth hφ_maps, ?_, ?_⟩, ?_⟩
  · intro p hp
    have hq : φ p ∈ O := hφ_maps hp
    change g3 p ((Real.sqrt (hfn (φ p)))⁻¹ • η (φ p)) ((Real.sqrt (hfn (φ p)))⁻¹ • η (φ p)) = 1
    conv_lhs => arg 1; rw [← hψφ p hp]
    have hhq : 0 < hfn (φ p) := hh_pos (φ p) hq
    have hsm : g3 (ψ (φ p)) ((Real.sqrt (hfn (φ p)))⁻¹ • η (φ p))
        ((Real.sqrt (hfn (φ p)))⁻¹ • η (φ p)) =
        ((Real.sqrt (hfn (φ p)))⁻¹) ^ 2 * hfn (φ p) := by
      simp only [g3_eq, PiLp.smul_apply, smul_eq_mul, hfn]; ring
    rw [hsm, inv_pow, Real.sq_sqrt hhq.le, inv_mul_cancel₀ (ne_of_gt hhq)]
  · intro p hp w
    have hq : φ p ∈ O := hφ_maps hp
    have hdφ : DifferentiableAt ℝ φ p :=
      (hφ_smooth.contDiffAt (hWopen.mem_nhds hp)).differentiableAt (by decide)
    have hdVt : DifferentiableAt ℝ Vtilde (φ p) :=
      (hVt_smooth.contDiffAt (hOopen.mem_nhds hq)).differentiableAt (by decide)
    have hdψ : DifferentiableAt ℝ ψ (φ p) :=
      (hψ_smooth.contDiffAt (hOopen.mem_nhds hq)).differentiableAt (by decide)
    have hfV : fderiv ℝ V p w = fderiv ℝ Vtilde (φ p) (fderiv ℝ φ p w) := by
      change fderiv ℝ (Vtilde ∘ φ) p w = _
      rw [fderiv_comp p hdVt hdφ]; rfl
    have hev : ψ ∘ φ =ᶠ[𝓝 p] id :=
      Filter.eventually_of_mem (hWopen.mem_nhds hp) fun r hr => hψφ r hr
    have hψφ_d : fderiv ℝ ψ (φ p) (fderiv ℝ φ p w) = w := by
      have hc := (hdψ.hasFDerivAt.comp p hdφ.hasFDerivAt).fderiv
      rw [hev.fderiv_eq, fderiv_id] at hc
      exact DFunLike.congr_fun hc.symm w
    have := hVt_par (φ p) hq (fderiv ℝ φ p w)
    rw [hψφ p hp, hψφ_d] at this
    rwa [hfV]
  · intro p hp
    have hq : φ p ∈ O := hφ_maps hp
    have hunitV : g3 p (V p) (V p) = 1 := by
      have h0 : g3 (ψ (φ p)) (V p) (V p) = 1 :=
        g3_inv_sqrt_unit (ψ (φ p)) (η (φ p)) (hh_pos (φ p) hq)
      rwa [hψφ p hp] at h0
    have heY_surj : Function.Surjective (mfderiv 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 1) eY.symm (φ p).2) := by
      intro vy
      have h1 : MDifferentiableAt 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 1) eY.symm (eY (g p).2) :=
        (heY_symm.contMDiffAt (eY.open_target.mem_nhds hq.2)).mdifferentiableAt (by decide)
      have h2 : MDifferentiableAt 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 1) eY (g p).2 :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, Euc 1)) (H := Euc 1) (n := ∞) (x := y₀)).contMDiffAt (eY.open_source.mem_nhds hp.2)).mdifferentiableAt (by decide)
      refine ⟨mfderiv 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 1) eY (g p).2 vy, ?_⟩
      have hc := mfderiv_comp (g p).2 h1 h2
      have hev : eY.symm ∘ eY =ᶠ[𝓝 (g p).2] id :=
        Filter.eventually_of_mem (eY.open_source.mem_nhds hp.2) fun y hy => eY.left_inv hy
      rw [hev.mfderiv_eq, mfderiv_id] at hc
      exact (DFunLike.congr_fun hc vy).symm
    have hV_span : ∀ v : Euc 3,
        (∃ vy : TangentSpace 𝓘(ℝ, Euc 1) (g p).2,
          v = mfderiv 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 3) (fun y' => f ((g p).1, y')) (g p).2 vy) ↔
        ∃ t : ℝ, v = t • V p := by
      intro v
      have hη_eq : ∀ s : Euc 1,
          mfderiv 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 3) (fun y' => f ((g p).1, y')) (g p).2
            (mfderiv 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 1) eY.symm (φ p).2 s) = s 0 • η (φ p) := by
        intro s
        have hp2 := hψ_part2 (φ p) hq s
        have heq1 : eX.symm (φ p).1 = (g p).1 := eX.left_inv hp.1
        have heq2 : eY.symm (φ p).2 = (g p).2 := eY.left_inv hp.2
        have hs : ((0 : Euc a), s) = s 0 • ds := by
          refine Prod.ext (show (0 : Euc a) = s 0 • 0 by simp) ?_
          ext i; fin_cases i; change s 0 = s 0 * 1; ring
        rw [← heq1, ← heq2, ← hp2, hs, map_smul]
      have hhq : 0 < Real.sqrt (hfn (φ p)) := Real.sqrt_pos.mpr (hh_pos (φ p) hq)
      constructor
      · rintro ⟨vy, rfl⟩
        obtain ⟨s, rfl⟩ := heY_surj vy
        let sE : Euc 1 := s
        refine ⟨sE 0 * Real.sqrt (hfn (φ p)), ?_⟩
        rw [hη_eq sE]
        dsimp [V, Vtilde, cfn]
        rw [smul_smul, mul_inv_cancel_right₀ (ne_of_gt hhq)]
      · rintro ⟨t, rfl⟩
        let s : Euc 1 := (t * (Real.sqrt (hfn (φ p)))⁻¹) • EuclideanSpace.single 0 1
        refine ⟨mfderiv 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 1) eY.symm (φ p).2 s, ?_⟩
        rw [hη_eq s]
        simp [s, V, Vtilde, cfn, smul_smul]
    refine Set.ext fun v => ?_
    change (g3 p v v = 1 ∧ _) ↔ v ∈ ({V p, -V p} : Set (Euc 3))
    rw [hV_span v]
    exact g3_unit_span_eq_pair p (V p) hunitV v

lemma product_symm {m a b : ℕ} {M : RiemannianManifold m} {X : RiemannianManifold a}
    {Y : RiemannianManifold b} (h : IsIsometricToProductOn M univ X Y) :
    IsIsometricToProductOn M univ Y X := by
  rcases h with ⟨f, g, _, hgf, hfg, hf, hg, hmetric⟩
  refine ⟨f ∘ Prod.swap, Prod.swap ∘ g, mapsTo_univ _ _,
    fun q => by simp [hgf], fun p hp => by simp [hfg p hp],
    hf.comp (contMDiff_snd.prodMk contMDiff_fst),
    (contMDiff_snd.prodMk contMDiff_fst).comp_contMDiffOn hg, ?_⟩
  intro y x vy wy vx wx
  simpa [Function.comp_def, add_comm] using hmetric x y vx wx vy wy

lemma dim_add_eq_three {a b : ℕ} (X : RiemannianManifold a) (Y : RiemannianManifold b)
    (h : IsIsometricToProductOn M3 univ X Y) : a + b = 3 := by
  rcases h with ⟨f, g, _, hgf, hfg, hf, hg_u, _⟩
  have hg : ContMDiff 𝓘(ℝ, Euc 3) (𝓘(ℝ, Euc a).prod 𝓘(ℝ, Euc b)) ∞ g :=
    contMDiffOn_univ.mp hg_u
  let p₀ : Euc 3 := 0
  let x₀ := (g p₀).1
  let y₀ := (g p₀).2
  let eX := chartAt (Euc a) x₀
  let eY := chartAt (Euc b) y₀
  have hx₀ : x₀ ∈ eX.source := mem_chart_source (Euc a) x₀
  have hy₀ : y₀ ∈ eY.source := mem_chart_source (Euc b) y₀
  let O : Set (Euc a × Euc b) := eX.target ×ˢ eY.target
  have hOopen : IsOpen O := eX.open_target.prod eY.open_target
  let q₀ : Euc a × Euc b := (eX x₀, eY y₀)
  have hq₀ : q₀ ∈ O := ⟨eX.map_source hx₀, eY.map_source hy₀⟩
  let W : Set (Euc 3) := g ⁻¹' (eX.source ×ˢ eY.source)
  have hWopen : IsOpen W := (eX.open_source.prod eY.open_source).preimage hg.continuous
  have hp₀ : p₀ ∈ W := ⟨hx₀, hy₀⟩
  let ψ : Euc a × Euc b → Euc 3 := fun q => f (eX.symm q.1, eY.symm q.2)
  let φ : Euc 3 → Euc a × Euc b := fun p => (eX (g p).1, eY (g p).2)
  have hψ_cd : ContDiffAt ℝ ∞ ψ q₀ := by
    have hmd : ContMDiffOn (𝓘(ℝ, Euc a).prod 𝓘(ℝ, Euc b)) 𝓘(ℝ, Euc 3) ∞ ψ O :=
      hf.comp_contMDiffOn
        ((contMDiffOn_chart_symm.comp contMDiff_fst.contMDiffOn fun _ h => h.1).prodMk
          (contMDiffOn_chart_symm.comp contMDiff_snd.contMDiffOn fun _ h => h.2))
    exact (contMDiffOn_iff_contDiffOn.mp (hmd.comp (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff).contMDiffOn fun _ h => h)).contDiffAt (hOopen.mem_nhds hq₀)
  have hφ_cd : ContDiffAt ℝ ∞ φ p₀ := by
    have hc1 : ContMDiffOn 𝓘(ℝ, Euc 3) 𝓘(ℝ, Euc a) ∞ (fun p => eX (g p).1) W :=
      contMDiffOn_chart.comp (contMDiff_fst.comp hg).contMDiffOn (fun _ h => h.1)
    have hc2 : ContMDiffOn 𝓘(ℝ, Euc 3) 𝓘(ℝ, Euc b) ∞ (fun p => eY (g p).2) W :=
      contMDiffOn_chart.comp (contMDiff_snd.comp hg).contMDiffOn (fun _ h => h.2)
    exact ((contMDiffOn_iff_contDiffOn.mp hc1).prodMk
      (contMDiffOn_iff_contDiffOn.mp hc2)).contDiffAt (hWopen.mem_nhds hp₀)
  have hψq₀ : ψ q₀ = p₀ := by
    dsimp [ψ, q₀]; rw [eX.left_inv hx₀, eY.left_inv hy₀, Prod.mk.eta, hfg p₀ (mem_univ _)]
  have hφp₀ : φ p₀ = q₀ := rfl
  have hdψ : DifferentiableAt ℝ ψ q₀ := hψ_cd.differentiableAt (by decide)
  have hdφ : DifferentiableAt ℝ φ p₀ := hφ_cd.differentiableAt (by decide)
  have hc1 : (fderiv ℝ ψ q₀).comp (fderiv ℝ φ p₀) = ContinuousLinearMap.id ℝ (Euc 3) := by
    have hev : ψ ∘ φ =ᶠ[𝓝 p₀] id := Filter.eventually_of_mem (hWopen.mem_nhds hp₀) fun p ⟨h1, h2⟩ => by
      dsimp [ψ, φ]; rw [eX.left_inv h1, eY.left_inv h2, Prod.mk.eta, hfg p (mem_univ _)]
    have hc := (hdψ.hasFDerivAt.comp p₀ hdφ.hasFDerivAt).fderiv
    rw [hev.fderiv_eq] at hc; exact hc.symm.trans (by exact fderiv_id)
  have hc2 : (fderiv ℝ φ p₀).comp (fderiv ℝ ψ q₀) = ContinuousLinearMap.id ℝ (Euc a × Euc b) := by
    have hev : φ ∘ ψ =ᶠ[𝓝 q₀] id := Filter.eventually_of_mem (hOopen.mem_nhds hq₀) fun q ⟨h1, h2⟩ => by
      dsimp [ψ, φ]; rw [hgf, eX.right_inv h1, eY.right_inv h2]
    have hdφ' : HasFDerivAt φ (fderiv ℝ φ p₀) (ψ q₀) := by rw [hψq₀]; exact hdφ.hasFDerivAt
    have hc := (hdφ'.comp q₀ hdψ.hasFDerivAt).fderiv
    rw [hev.fderiv_eq] at hc; exact hc.symm.trans (by exact fderiv_id)
  let e : (Euc a × Euc b) ≃ₗ[ℝ] Euc 3 :=
    LinearEquiv.ofLinearMap (fderiv ℝ ψ q₀).toLinearMap (fderiv ℝ φ p₀).toLinearMap
      (congrArg ContinuousLinearMap.toLinearMap hc1)
      (congrArg ContinuousLinearMap.toLinearMap hc2)
  have hfr := e.finrank_eq
  simp [Module.finrank_prod] at hfr
  exact hfr

lemma partA2_zero_of_lt {q : Euc 3} (hq : q 0 < 1) : partA 2 q = 0 := by
  have hev : coeffA =ᶠ[𝓝 q] fun r => 1 + f1 (r 0) (r 1) := by
    filter_upwards [(isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
      continuous_const).mem_nhds hq] with r (hr : r 0 < 1)
    simp [coeffA, f2_eq_zero_of_lt hr]
  unfold partA; rw [hev.fderiv_eq]
  have hd : DifferentiableAt ℝ (fun r : Euc 3 => 1 + f1 (r 0) (r 1)) q :=
    (contDiff_const.add
      ((bumpFn_contDiff.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.add contDiff_const)).mul
        (bumpFn_contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff))).differentiable
      (by decide) q
  refine fderiv_of_line hd ?_
  have hfn : (fun t : ℝ => 1 + f1 ((q + t • e3 2) 0) ((q + t • e3 2) 1)) =
      fun _ => 1 + f1 (q 0) (q 1) := by ext t; simp [e3]
  rw [hfn]; exact hasDerivAt_const 0 _

lemma partA1_zero_of_gt {q : Euc 3} (hq : -1 < q 0) : partA 1 q = 0 := by
  have hev : coeffA =ᶠ[𝓝 q] fun r => 1 + f2 (r 0) (r 2) := by
    filter_upwards [(isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).mem_nhds hq] with r (hr : -1 < r 0)
    simp [coeffA, f1_eq_zero_of_gt hr]
  unfold partA; rw [hev.fderiv_eq]
  have hd : DifferentiableAt ℝ (fun r : Euc 3 => 1 + f2 (r 0) (r 2)) q :=
    (contDiff_const.add
      ((bumpFn_contDiff.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.sub contDiff_const)).mul
        (bumpFn_contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff))).differentiable
      (by decide) q
  refine fderiv_of_line hd ?_
  have hfn : (fun t : ℝ => 1 + f2 ((q + t • e3 1) 0) ((q + t • e3 1) 2)) =
      fun _ => 1 + f2 (q 0) (q 2) := by ext t; simp [e3]
  rw [hfn]; exact hasDerivAt_const 0 _

lemma sqCoord_locallyConstant {U : Set (Euc 3)} (hUo : IsOpen U) (k : Fin 3)
    (Vloc : Euc 3 → Euc 3 → Euc 3) (Wloc : Euc 3 → Set (Euc 3))
    (hp_mem : ∀ p, p ∈ Wloc p) (hpar : ∀ p, IsParallelField (Vloc p) (Wloc p))
    (hsq : ∀ p₀ p, p ∈ Wloc p₀ → (Vloc p p k) ^ 2 = (Vloc p₀ p k) ^ 2)
    (hcov0 : ∀ q ∈ U, ∀ w z : Euc 3, covTerm q w z k = 0) :
    IsLocallyConstant (fun x : U => (Vloc x.1 x.1 k) ^ 2) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨p₀, hp₀⟩
  rcases hpar p₀ with ⟨hWo, hVs, _, hpV⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hWo.inter hUo) p₀ ⟨hp_mem p₀, hp₀⟩
  let projk : Euc 3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  have hdiff : DifferentiableOn ℝ (fun r => projk (Vloc p₀ r)) (Metric.ball p₀ ε) :=
    fun q hq => (projk.differentiableAt.comp q
      ((hVs.contDiffAt (hWo.mem_nhds (hball hq).1)).differentiableAt (by decide))).differentiableWithinAt
  have hder0 : ∀ q ∈ Metric.ball p₀ ε,
      fderivWithin ℝ (fun r => projk (Vloc p₀ r)) (Metric.ball p₀ ε) q = 0 := by
    intro q hq
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hq]
    obtain ⟨hqW, hqU⟩ := hball hq
    have hdV : DifferentiableAt ℝ (Vloc p₀) q :=
      (hVs.contDiffAt (hWo.mem_nhds hqW)).differentiableAt (by decide)
    have hcomp : HasFDerivAt (fun r => projk (Vloc p₀ r)) _ q := projk.hasFDerivAt.comp q hdV.hasFDerivAt
    rw [hcomp.fderiv]
    ext w
    have hpw := congrArg (fun u : Euc 3 => u k) (hpV q hqW w)
    simp only [PiLp.add_apply, PiLp.zero_apply, hcov0 q hqU, add_zero] at hpw
    exact hpw
  have hev : ∀ᶠ x : U in 𝓝 ⟨p₀, hp₀⟩, x.1 ∈ Metric.ball p₀ ε :=
    continuous_subtype_val.continuousAt.eventually
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
  filter_upwards [hev] with x hx
  have hcst : Vloc p₀ x.1 k = Vloc p₀ p₀ k :=
    (convex_ball p₀ ε).is_const_of_fderivWithin_eq_zero hdiff hder0 hx (Metric.mem_ball_self hε)
  rw [hsq p₀ x.1 (hball hx).1, hcst, hsq p₀ p₀ (hp_mem p₀)]

lemma M3_not_globallyReducible : ¬ IsGloballyReducible M3 := by
  rintro ⟨a, b, X, Y, ha, hb, hiso⟩
  have hab : a + b = 3 := dim_add_eq_three X Y hiso
  have hex : ∃ L : Euc 3 → Set (Euc 3),
      ∀ p₀ : Euc 3, ∃ V W, p₀ ∈ W ∧ IsParallelField V W ∧
        ∀ p ∈ W, L p = {V p, -V p} := by
    have hcases : b = 1 ∨ a = 1 := by omega
    rcases hcases with rfl | rfl
    · exact exists_local_parallel_of_product1 X Y hiso
    · exact exists_local_parallel_of_product1 Y X (product_symm hiso)
  rcases hex with ⟨L, hL⟩
  choose Vloc Wloc hp_mem hpar hL_eq using hL
  have hsq_eq : ∀ (k : Fin 3) (p₀ p : Euc 3), p ∈ Wloc p₀ →
      (Vloc p p k) ^ 2 = (Vloc p₀ p k) ^ 2 := by
    intro k p₀ p hp
    have hmem : Vloc p p ∈ L p := by rw [hL_eq p p (hp_mem p)]; simp
    rw [hL_eq p₀ p hp, mem_insert_iff, mem_singleton_iff] at hmem
    rcases hmem with heq | heq <;> simp [heq]
  have hsq2_const := sqCoord_locallyConstant
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const)
    2 Vloc Wloc hp_mem hpar (hsq_eq 2)
    (fun q (hq : q 0 < 1) w z => by simp [covTerm, partA2_zero_of_lt hq])
  have hsq1_const := sqCoord_locallyConstant
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)
    1 Vloc Wloc hp_mem hpar (hsq_eq 1)
    (fun q (hq : -1 < q 0) w z => by simp [covTerm, partA1_zero_of_gt hq])
  have hconnL : PreconnectedSpace {q : Euc 3 | q 0 < 1} :=
    Subtype.preconnectedSpace
      ((convex_halfSpace_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap.isLinear 1).isPreconnected)
  have hconnR : PreconnectedSpace {q : Euc 3 | -1 < q 0} :=
    Subtype.preconnectedSpace
      ((convex_halfSpace_gt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap.isLinear (-1)).isPreconnected)
  let p1 : Euc 3 := WithLp.toLp 2 ![-2, 0, 0]
  let p2 : Euc 3 := WithLp.toLp 2 ![2, 0, 0]
  have hsq2_0 : (Vloc 0 0 2) ^ 2 = 1 := by
    have heq : (Vloc 0 0 2) ^ 2 = (Vloc p1 p1 2) ^ 2 :=
      @IsLocallyConstant.apply_eq_of_preconnectedSpace {q : Euc 3 | q 0 < 1} ℝ _
        hconnL (fun x => (Vloc x.1 x.1 2) ^ 2) hsq2_const
        ⟨0, by show (0 : ℝ) < 1; norm_num⟩ ⟨p1, by show (-2 : ℝ) < 1; norm_num⟩
    rw [heq]
    have ⟨hv0, hv1⟩ := parallel_vanish_p1 (hpar p1) (hp_mem p1)
    have hu := (hpar p1).2.2.1 p1 (hp_mem p1)
    rw [g3_eq, hv0, hv1] at hu; nlinarith
  have hsq1_0 : (Vloc 0 0 1) ^ 2 = 1 := by
    have heq : (Vloc 0 0 1) ^ 2 = (Vloc p2 p2 1) ^ 2 :=
      @IsLocallyConstant.apply_eq_of_preconnectedSpace {q : Euc 3 | -1 < q 0} ℝ _
        hconnR (fun x => (Vloc x.1 x.1 1) ^ 2) hsq1_const
        ⟨0, by show (-1 : ℝ) < 0; norm_num⟩ ⟨p2, by show (-1 : ℝ) < 2; norm_num⟩
    rw [heq]
    have ⟨hv0, hv2⟩ := parallel_vanish_p2 (hpar p2) (hp_mem p2)
    have hu := (hpar p2).2.2.1 p2 (hp_mem p2)
    rw [g3_eq, hv0, hv2] at hu; nlinarith
  have hu0 := (hpar 0).2.2.1 0 (hp_mem 0)
  rw [g3_eq] at hu0
  have hA0 : 0 ≤ coeffA 0 * (Vloc 0 0 0 * Vloc 0 0 0) :=
    mul_nonneg (coeffA_pos 0).le (mul_self_nonneg _)
  nlinarith

/-! ### Section 6: Refutation of the main statement -/

theorem disproof_main :
    ¬ (∀ (m : ℕ) (M Mtilde : OMA.S_mo_184241.RiemannianManifold m)
        (proj : Mtilde.Carrier → M.Carrier),
        ConnectedSpace M.Carrier →
        CompleteSpace M.Carrier →
        SecondCountableTopology M.Carrier →
        IsLocallyReducible M →
        IsRiemannianUniversalCover M Mtilde proj →
        IsGloballyReducible Mtilde) := by
  intro hall
  apply M3_not_globallyReducible
  refine hall 3 M3 M3 id ?_ ?_ ?_ M3_locallyReducible ?_
  · exact (inferInstance : ConnectedSpace (Euc 3))
  · exact mkDiagManifold_complete coeffA coeffA_contDiff coeffA_ge_one
  · exact (inferInstance : SecondCountableTopology (Euc 3))
  · have hcov : IsCoveringMap (id : M3.Carrier → M3.Carrier) :=
      let t : Trivialization Unit (id : Euc 3 → Euc 3) :=
        { toFun := fun z => (z, ())
          invFun := fun z => z.1
          source := univ
          target := univ ×ˢ univ
          map_source' := fun _ _ => ⟨mem_univ _, mem_univ _⟩
          map_target' := fun _ _ => mem_univ _
          left_inv' := fun _ _ => rfl
          right_inv' := fun ⟨_, u⟩ _ => by cases u; rfl
          open_source := isOpen_univ
          open_target := isOpen_univ.prod isOpen_univ
          continuousOn_toFun := (continuous_id.prodMk continuous_const).continuousOn
          continuousOn_invFun := continuous_fst.continuousOn
          baseSet := univ
          open_baseSet := isOpen_univ
          source_eq := rfl
          target_eq := rfl
          proj_toFun := fun _ _ => rfl }
      IsCoveringMap.mk (f := (id : M3.Carrier → M3.Carrier)) (fun _ => Unit) (fun _ => t) (fun x => mem_univ x)
    refine ⟨@SimplyConnectedSpace.ofContractible (Euc 3) inferInstance
      RealTopologicalVectorSpace.contractibleSpace, hcov, contMDiff_id, fun p v w => ?_⟩
    rw [mfderiv_id]; rfl

end MO184241

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_184241.main) :=
  MO184241.disproof_main
