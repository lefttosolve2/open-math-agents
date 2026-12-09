import OMAStatements.S_mo_423095
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

open scoped Bundle ContDiff Manifold

namespace Mathoverflow423095

open OMA.S_mo_423095
open scoped Bundle ContDiff Manifold

section VolAndCompletion
open scoped Bundle ContDiff Manifold
section S1A
open MeasureTheory Metric Filter Set Bundle Function
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
def s1_sc (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Prop :=
  ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target
def s1_sm (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] (σ : ∀ x, V x) : Prop :=
  ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ fun y => TotalSpace.mk' F y (σ y)
def s1_smOn (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] (σ : ∀ x, V x) (U : Set M) : Prop :=
  ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ (fun y => TotalSpace.mk' F y (σ y)) U
def s1_smAt (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] (σ : ∀ x, V x) (x : M) : Prop :=
  ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ (fun y => TotalSpace.mk' F y (σ y)) x
def s1_mdAt (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] (σ : ∀ x, V x) (x : M) : Prop :=
  MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) (fun y => TotalSpace.mk' F y (σ y)) x
theorem s1_scInv (he : s1_sc n e) {y} (hy : y ∈ e.target) :
    (∀ v, mfderiv (𝓡 n) (𝓡 n) e (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y v) = v) ∧
      ∀ v, mfderiv (𝓡 n) (𝓡 n) e.symm y (mfderiv (𝓡 n) (𝓡 n) e (e.symm y) v) = v := by
  have h1 := ((he.2 y hy).contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have h2 := ((he.1 _ (e.map_target hy)).contMDiffAt
    (e.open_source.mem_nhds (e.map_target hy))).mdifferentiableAt (by simp)
  exact ⟨fun v => congrArg (· v) ((mfderiv_comp y h2 h1).symm.trans ((EventuallyEq.mfderiv_eq
    (eventually_of_mem (e.open_target.mem_nhds hy) fun _ => e.right_inv)).trans mfderiv_id)),
    fun v => (congrArg (mfderiv (𝓡 n) (𝓡 n) e.symm · _) (e.right_inv hy).symm).trans
      (congrArg (· v) ((mfderiv_comp _ ((e.right_inv hy).symm ▸ h1) h2).symm.trans
        ((EventuallyEq.mfderiv_eq (eventually_of_mem (e.open_source.mem_nhds (e.map_target hy))
          fun _ => e.left_inv)).trans mfderiv_id)))⟩
noncomputable def s1_tEq (he : s1_sc n e) {y} (hy : y ∈ e.target) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] TangentSpace (𝓡 n) (e.symm y) :=
  .equivOfInverse (mfderiv (𝓡 n) (𝓡 n) e.symm y) (mfderiv (𝓡 n) (𝓡 n) e (e.symm y))
    (s1_scInv he hy).1 (s1_scInv he hy).2
theorem s1_tanFD (x : M) : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
theorem s1_fibFD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
    [VectorBundle ℝ F V] (x : M) : FiniteDimensional ℝ (V x) :=
  Module.Finite.equiv ((trivializationAt F V x).linearEquivAt ℝ x
    (mem_baseSet_trivializationAt ..)).symm
theorem s1_fibFR {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V] (x : M) :
    Module.finrank ℝ (V x) = Module.finrank ℝ F :=
  ((trivializationAt F V x).linearEquivAt ℝ x (mem_baseSet_trivializationAt ..)).finrank_eq
noncomputable def s1_gM (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)] (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  .of fun i j => inner ℝ (mfderiv (𝓡 n) (𝓡 n) e.symm y (.single i 1))
    (mfderiv (𝓡 n) (𝓡 n) e.symm y (.single j 1))
variable [IsManifold (𝓡 n) ∞ M]
theorem s1_scAt (he : e ∈ atlas _ M) : s1_sc n e :=
  ⟨contMDiffOn_of_mem_maximalAtlas (StructureGroupoid.subset_maximalAtlas _ he),
    contMDiffOn_symm_of_mem_maximalAtlas (StructureGroupoid.subset_maximalAtlas _ he)⟩
theorem s1_tanFR (x : M) : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n := by
  have hx := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
  have h := (s1_tEq (s1_scAt (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x))
    ((chartAt _ x).map_source hx)).toLinearEquiv.finrank_eq
  rw [(chartAt _ x).left_inv hx] at h; exact h.symm.trans (finrank_euclideanSpace_fin (n := n))
theorem s1_cVec (he : s1_sc n e) (i : Fin n) :
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun y => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (e.symm y)
        (mfderiv (𝓡 n) (𝓡 n) e.symm y (.single i 1))) e.target :=
  ((he.2.contMDiffOn_tangentMapWithin le_rfl e.open_target.uniqueMDiffOn).comp
    (ContMDiff.contMDiffOn fun y => (contMDiffAt_section y).mpr
      (by simpa using contMDiffAt_const (c := EuclideanSpace.single i (1 : ℝ))))
    fun _ h => h).congr fun y hy =>
    TotalSpace.ext rfl (heq_of_eq (congrArg (· (EuclideanSpace.single i 1))
      (mfderivWithin_eq_mfderiv
      (e.open_target.uniqueMDiffWithinAt hy) (((he.2 y hy).contMDiffAt
        (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp))).symm))
variable [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
theorem s1_gMPos (he : s1_sc n e) {y} (hy : y ∈ e.target) : 0 < (s1_gM e y).det := by
  let b := (tangentONB (e.symm y)).reindex (finCongr (s1_tanFR (n := n) (e.symm y)))
  let L := mfderiv (𝓡 n) (𝓡 n) e.symm y
  let B : Matrix (Fin n) (Fin n) ℝ := .of fun p i => inner ℝ (b p) (L (.single i 1))
  rw [show s1_gM e y = B.transpose * B from Matrix.ext fun i j => by
    simpa [s1_gM, L, B, Matrix.mul_apply, real_inner_comm (b _)] using
      show _ = ∑ k, _ from
      (b.sum_inner_mul_inner (L (.single i 1)) (L (.single j 1))).symm,
    Matrix.det_mul, Matrix.det_transpose, ← sq]
  refine sq_pos_of_ne_zero fun h0 => ?_
  obtain ⟨v, hv, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  let u : TangentSpace (𝓡 n) y := ∑ j, v j • EuclideanSpace.single j 1
  have hLu : L u = 0 := ext_inner_left ℝ fun w => by
    rw [inner_zero_right, ← b.sum_repr' w, sum_inner]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [real_inner_smul_left]; exact mul_eq_zero_of_right _ (by
      rw [show L u = ∑ i, v i • L (.single i 1) from (map_sum L ..).trans
        (Finset.sum_congr rfl fun _ _ => L.map_smul ..)]
      simpa [Matrix.mulVec, dotProduct, B, inner_sum, real_inner_smul_right, mul_comm] using
        congrFun hBv p)
  have hu : (∑ j, v j • EuclideanSpace.single j (1 : ℝ)) = 0 :=
    ((s1_scInv he hy).1 u).symm.trans ((congrArg _ hLu).trans (map_zero _))
  exact hv (funext fun j => by
    simpa [Finset.sum_apply, PiLp.single_apply, Pi.single_apply] using
      congrArg (fun w : EuclideanSpace ℝ (Fin n) => w.ofLp j) hu)
theorem s1_gMSm [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (TangentSpace (𝓡 n) : M → Type _)] (he : s1_sc n e) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun y => s1_gM e y i j) e.target :=
  contMDiffOn_iff_contDiffOn.mp ((s1_cVec he i).inner_bundle (s1_cVec he j))
theorem s1_detSm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin n) (Fin n) ℝ} {s : Set E}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y => A y i j) s) : ContDiffOn ℝ ∞ (fun y => (A y).det) s := by
  have hp : ∀ (σ : Equiv.Perm (Fin n)) (u : Finset (Fin n)),
      ContDiffOn ℝ ∞ (fun y => ∏ i ∈ u, A y (σ i) i) s := fun σ u =>
    Finset.cons_induction contDiffOn_const (fun a _ ha ih =>
      ((hA (σ a) a).mul ih).congr fun _ _ => Finset.prod_cons ha) u
  exact (ContDiffOn.sum fun σ (_ : σ ∈ Finset.univ) => (contDiffOn_const (c := ((Equiv.Perm.sign
    σ : ℤ) : ℝ))).mul (hp σ Finset.univ)).congr fun _ _ => by
      simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
theorem s1_gDSm [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (TangentSpace (𝓡 n) : M → Type _)] (he : s1_sc n e) :
    ContDiffOn ℝ ∞ (fun y => Real.sqrt (s1_gM e y).det) e.target := fun y hy =>
  (s1_detSm (s1_gMSm he) y hy).sqrt (s1_gMPos he hy).ne'
variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
theorem s1_mP {α β : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] {f : α → β} {u t}
    (hu : IsOpen u) (hf : ContinuousOn f u) (ht : MeasurableSet t) : MeasurableSet (u ∩ f ⁻¹' t) :=
  (show u ∩ f ⁻¹' t = (↑) '' ((fun z : u => f z.1) ⁻¹' t) by ext; simp [and_comm]) ▸
    hu.measurableSet.subtype_image (hf.domRestrict.measurable ht)
theorem s1_volCore : (∃ μ : Measure M, IsRiemannianVolume n M μ) ∧
    (∀ {μ : Measure M}, IsRiemannianVolume n M μ → ∀ {e}, s1_sc n e →
      Measure.map e (μ.restrict e.source) =
        (volume.restrict e.target).withDensity (riemannianChartDensity n M e)) ∧
    ∀ {μ₁ μ₂ : Measure M}, IsRiemannianVolume n M μ₁ → IsRiemannianVolume n M μ₂ → μ₁ = μ₂ := by
  classical
  let wd (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) :=
    (volume.restrict e.target).withDensity (riemannianChartDensity n M e)
  have wdI : ∀ e (u : Set _), wd e u = wd e (e.target ∩ u) := fun e u => le_antisymm
    ((measure_mono (t := e.target ∩ u ∪ e.targetᶜ) fun _ h => (em _).imp (⟨·, h⟩) id).trans
      ((measure_union_le ..).trans
      (by simp [wd, withDensity_apply _ e.open_target.measurableSet.compl,
        Measure.restrict_restrict e.open_target.measurableSet.compl])))
    (measure_mono inter_subset_right)
  have aeS : ∀ e, AEMeasurable e.symm (wd e) := fun e =>
    (e.symm.continuousOn.aemeasurable e.open_target.measurableSet).mono_ac
      (withDensity_absolutelyContinuous ..)
  let lM (e) : Measure M := .map e.symm (wd e)
  have mdS : ∀ {e : OpenPartialHomeomorph M _}, s1_sc n e → ∀ {y}, y ∈ e.target →
      MDifferentiableAt (𝓡 n) (𝓡 n) e.symm y :=
    fun {e} he {_} hy =>
      ((he.2 _ hy).contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hEq : ∀ {e₁ e₂}, s1_sc n e₁ → s1_sc n e₂ → ∀ {s}, MeasurableSet s → s ⊆ e₁.source →
      s ⊆ e₂.source → lM e₁ s = lM e₂ s := fun {e₁ e₂} he₁ he₂ {s} hs hs₁ hs₂ => by
    have ha : ∀ (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))), s ⊆ e.source →
        MeasurableSet (e '' s) ∧ lM e s = ∫⁻ y in e '' s, riemannianChartDensity n M e y :=
      fun e hse => by
        have hq : e.target ∩ e.symm ⁻¹' s = e '' s := Set.ext fun y =>
          ⟨fun ⟨ht, h⟩ => ⟨e.symm y, h, e.right_inv ht⟩,
            fun ⟨z, h, hz⟩ => hz ▸ ⟨e.map_source (hse h), by simpa [e.left_inv (hse h)]⟩⟩
        have hm := hq ▸ s1_mP e.open_target e.symm.continuousOn hs
        exact ⟨hm, by
          rw [Measure.map_apply_of_aemeasurable (aeS e) hs, wdI e, hq,
          withDensity_apply _ hm, Measure.restrict_restrict hm,
          inter_eq_left.mpr (image_subset_iff.mpr fun _ h => e.map_source (hse h))]⟩
    rw [(ha e₁ hs₁).2, (ha e₂ hs₂).2]; let φ := e₂ ∘ e₁.symm
    have hφ : ∀ {x}, x ∈ s → MDifferentiableAt (𝓡 n) (𝓡 n) φ (e₁ x) := fun h =>
      ((e₁.left_inv (hs₁ h)).symm ▸ ((he₂.1 _ (hs₂ h)).contMDiffAt
        (e₂.open_source.mem_nhds (hs₂ h))).mdifferentiableAt (by simp)).comp _
        (mdS he₁ (e₁.map_source (hs₁ h)))
    rw [show e₂ '' s = φ '' (e₁ '' s) from (Set.image_congr fun _ h =>
        congrArg e₂ (e₁.left_inv (hs₁ h)).symm).trans (Set.image_image φ e₁ s).symm,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (ha e₁ hs₁).1
        (fun _ ⟨_, h, e⟩ => e ▸ (mdifferentiableAt_iff_differentiableAt.mp
          (hφ h)).hasFDerivAt.hasFDerivWithinAt)
        (fun _ ⟨_, h₁, a⟩ _ ⟨_, h₂, b⟩ h => a ▸ b ▸ congrArg e₁ (e₂.injOn (hs₂ h₁) (hs₂ h₂)
          (by simpa [φ, ← a, ← b, e₁.left_inv (hs₁ h₁), e₁.left_inv (hs₁ h₂)] using h)))]
    refine setLIntegral_congr_fun (ha e₁ hs₁).1 fun _ ⟨x, hx, ex⟩ => ex ▸ ?_
    let y := e₁ x; have hy₂ : e₁.symm y ∈ e₂.source := (e₁.left_inv (hs₁ hx)).symm ▸ hs₂ hx
    have hev : e₁.symm =ᶠ[nhds y] e₂.symm ∘ φ := eventually_of_mem
      ((e₁.symm.continuousOn.isOpen_inter_preimage e₁.open_target e₂.open_source).mem_nhds
        ⟨e₁.map_source (hs₁ hx), hy₂⟩) fun _ hz =>
      (e₂.left_inv hz.2).symm
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let J := LinearMap.toMatrix b b (fderiv ℝ φ y).toLinearMap
    have hv : ∀ k, mfderiv (𝓡 n) (𝓡 n) e₁.symm y (.single k 1) =
        ∑ r, J r k • mfderiv (𝓡 n) (𝓡 n) e₂.symm (φ y) (.single r 1) := fun k => by
      refine (congrArg (· (.single k 1)) (hev.mfderiv_eq.trans
        (mfderiv_comp y (mdS he₂ (e₂.map_source hy₂)) (hφ hx)))).trans ?_
      change mfderiv (𝓡 n) (𝓡 n) e₂.symm (φ y) (mfderiv (𝓡 n) (𝓡 n) φ y (.single k 1)) = _
      rw [mfderiv_eq_fderiv]
      exact (congrArg (mfderiv (𝓡 n) (𝓡 n) e₂.symm (φ y)) (show fderiv ℝ φ y (.single k 1) =
        ∑ r, J r k • .single r 1 by simpa [b, J, LinearMap.toMatrix_apply,
          EuclideanSpace.basisFun_apply] using (b.sum_repr (fderiv ℝ φ y (b k))).symm)).trans
        ((map_sum ..).trans (Finset.sum_congr rfl fun _ _ => map_smul ..))
    have hm : s1_gM e₁ y = J.transpose * s1_gM e₂ (φ y) * J := Matrix.ext fun i j => by
      have hi : ∀ u v : EuclideanSpace ℝ (Fin n),
          @inner ℝ (TangentSpace (𝓡 n) (e₁.symm y)) _ u v =
          @inner ℝ (TangentSpace (𝓡 n) (e₂.symm (φ y))) _ u v :=
        (e₂.left_inv hy₂).symm ▸ fun _ _ => rfl
      simp only [s1_gM, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      refine (hi ..).trans ?_; rw [hv i, hv j]
      simp only [sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    refine (congrArg ENNReal.ofReal ?_).trans (ENNReal.ofReal_mul (abs_nonneg _))
    change Real.sqrt (s1_gM e₁ y).det = |(fderiv ℝ φ y).det| * Real.sqrt (s1_gM e₂ (φ y)).det
    rw [hm, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix b,
      mul_right_comm (fderiv ℝ φ y).det, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  obtain ⟨pts, hc⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (fun x => (chartAt _ x).open_source) fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source _ x⟩
  let q := pts.equivFin.symm; let ch (i) := chartAt (EuclideanSpace ℝ (Fin n)) (q i).1
  let S (k : ℕ) : Set M := if h : k < pts.card then (ch ⟨k, h⟩).source else ∅
  let A (i : Fin pts.card) := disjointed S i
  have hAm : ∀ i, MeasurableSet (A i) := fun i => MeasurableSet.disjointed (fun k => by
    dsimp only [S]; split_ifs with h; exacts [(ch ⟨k, h⟩).open_source.measurableSet, .empty]) i
  have hAs : ∀ i, A i ⊆ (ch i).source := fun i => (disjointed_subset S i).trans (by simp [S])
  have hAd : Pairwise (onFun Disjoint A) := fun _ _ h => disjoint_disjointed S (Fin.val_ne_of_ne h)
  have hU : ∀ (μ : Measure M) s, MeasurableSet s → μ s = ∑' i, μ (s ∩ A i) := fun μ s hs => by
    refine (congrArg μ (Set.Subset.antisymm (fun x hx => ?_)
      (iUnion_subset fun _ => inter_subset_left))).trans (measure_iUnion
      (fun _ _ h => (hAd h).mono inter_subset_right inter_subset_right) fun i => hs.inter (hAm i))
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hc (Set.mem_univ x))
    obtain ⟨k, hk⟩ := mem_iUnion.mp ((iUnion_disjointed (f := S)).symm ▸ (show x ∈ ⋃ k, S k from
      mem_iUnion.mpr ⟨(q.symm ⟨p, hp⟩).1, by simp [S, (q.symm ⟨p, hp⟩).2, ch, hxp]⟩))
    exact mem_iUnion.mpr ⟨⟨k, by_contra fun h => by simpa [S, h] using disjointed_subset S k hk⟩,
      hx, hk⟩
  have hmk : ∀ {μ : Measure M}, (∀ i s, MeasurableSet s → s ⊆ A i → μ s = lM (ch i) s) →
      ∀ {e}, s1_sc n e → Measure.map e (μ.restrict e.source) = wd e := fun {μ} hμ {e} he => by
    rw [show μ.restrict e.source = (lM e).restrict e.source from Measure.ext fun s hs => by
      have hse := hs.inter e.open_source.measurableSet
      rw [Measure.restrict_apply hs, Measure.restrict_apply hs, hU μ _ hse, hU (lM e) _ hse]
      exact tsum_congr fun i => (hμ i _ (hse.inter (hAm i)) inter_subset_right).trans
        (hEq (s1_scAt (chart_mem_atlas _ _)) he (hse.inter (hAm i))
          (inter_subset_right.trans (hAs i)) (inter_subset_left.trans inter_subset_right))]
    ext t ht
    rw [Measure.map_apply_of_aemeasurable (e.continuousOn.aemeasurable
        e.open_source.measurableSet) ht, Measure.restrict_apply' e.open_source.measurableSet,
      Measure.map_apply_of_aemeasurable (aeS e)
        (inter_comm e.source _ ▸ s1_mP e.open_source e.continuousOn ht), wdI, wdI e t]
    exact congrArg _ (Set.ext fun y => ⟨fun ⟨h, a, _⟩ => ⟨h, by simpa [e.right_inv h] using a⟩,
      fun ⟨h, a⟩ => ⟨h, by simpa [e.right_inv h] using a, e.map_target h⟩⟩)
  have hOf : ∀ {μ : Measure M}, IsRiemannianVolume n M μ → ∀ i s, MeasurableSet s → s ⊆ A i →
      μ s = lM (ch i) s := fun {μ} hV i s hs hsi => by
    have h := hV (ch i) (chart_mem_atlas _ _)
    have hr : μ.restrict (ch i).source = lM (ch i) := by
      dsimp only [lM]; rw [show wd (ch i) = _ from h.symm, AEMeasurable.map_map_of_aemeasurable
        (h ▸ ((ch i).symm.continuousOn.aemeasurable (ch i).open_target.measurableSet).mono_ac
          (withDensity_absolutelyContinuous ..))
        ((ch i).continuousOn.aemeasurable (ch i).open_source.measurableSet)]
      exact ((Measure.map_congr (g := id) ((ae_restrict_mem
        (ch i).open_source.measurableSet).mono fun _ => (ch i).left_inv)).trans Measure.map_id).symm
    rw [← hr, Measure.restrict_apply hs, inter_eq_left.mpr (hsi.trans (hAs i))]
  exact ⟨⟨.sum fun i => (lM (ch i)).restrict (A i), fun e he => hmk (fun i s hs hsi =>
    (Measure.sum_apply _ hs).trans ((tsum_eq_single i fun j hj => by
      rw [Measure.restrict_apply hs, ((hAd hj.symm).mono_left hsi).inter_eq, measure_empty]).trans
      (by rw [Measure.restrict_apply hs, inter_eq_left.mpr hsi]))) (s1_scAt he)⟩,
    fun hV _ he => hmk (hOf hV) he, fun {μ₁ μ₂} h₁ h₂ => Measure.ext fun s hs =>
      (hU μ₁ s hs).trans ((tsum_congr fun i => (hOf h₁ i _ (hs.inter (hAm i))
        inter_subset_right).trans (hOf h₂ i _ (hs.inter (hAm i)) inter_subset_right).symm).trans
        (hU μ₂ s hs).symm)⟩
variable [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
  (TangentSpace (𝓡 n) : M → Type _)]
omit [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [IsContMDiffRiemannianBundle (𝓡 n) ∞
  (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _)] in
theorem s1_volAp {μ : Measure M} (hV : IsRiemannianVolume n M μ) (x : M) {W}
    (hWm : MeasurableSet W) (hWt : W ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x).target) :
    μ (chartAt (EuclideanSpace ℝ (Fin n)) x ⁻¹' W ∩
      (chartAt (EuclideanSpace ℝ (Fin n)) x).source) =
      ∫⁻ y in W, riemannianChartDensity n M (chartAt _ x) y := by
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x
  simpa [Measure.map_apply_of_aemeasurable (e.continuousOn.aemeasurable
    e.open_source.measurableSet) hWm, Measure.restrict_apply' e.open_source.measurableSet,
    withDensity_apply _ hWm, Measure.restrict_restrict hWm, inter_eq_left.mpr
      (show W ⊆ e.target from hWt)] using
    congrArg (· W) (hV e (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x))
theorem s1_volFin {μ : Measure M} (hV : IsRiemannianVolume n M μ) : IsFiniteMeasure μ := by
  have hb : ∀ x : M, ∃ U, IsOpen U ∧ x ∈ U ∧ μ U < ⊤ := fun x => by
    let e := chartAt (EuclideanSpace ℝ (Fin n)) x
    have hx := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
    obtain ⟨r, hr, hcb⟩ := isOpen_iff.mp e.open_target (e x) (e.map_source hx)
    have hsub := (closedBall_subset_ball (half_lt_self hr)).trans hcb
    obtain ⟨C, hC⟩ := (isCompact_closedBall (e x) (r / 2)).exists_bound_of_continuousOn
      ((s1_gDSm (n := n) (s1_scAt (chart_mem_atlas _ x))).continuousOn.mono hsub)
    exact ⟨e ⁻¹' ball (e x) (r / 2) ∩ e.source,
      inter_comm e.source _ ▸ e.continuousOn.isOpen_inter_preimage e.open_source
      isOpen_ball, ⟨mem_ball_self (half_pos hr), hx⟩, (s1_volAp (n := n) hV x
      isOpen_ball.measurableSet
      (ball_subset_closedBall.trans hsub)).trans_lt ((setLIntegral_mono (g := fun _ =>
        .ofReal (max C 0)) measurable_const fun y hy => ENNReal.ofReal_le_ofReal (((le_abs_self
        _).trans (hC y (ball_subset_closedBall hy))).trans (le_max_left ..))).trans_lt
        (setLIntegral_const _ _ ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top))⟩
  choose U hUo hxU hUf using hb
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩
  exact ⟨((measure_mono hs).trans (measure_biUnion_finset_le s U)).trans_lt
    (ENNReal.sum_lt_top.mpr fun x _ => hUf x)⟩
theorem s1_volZ {μ : Measure M} (hV : IsRiemannianVolume n M μ) {f : M → ℝ}
    (hf : Continuous f) (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x ∂μ = 0) (x : M) : f x = 0 := by
  have hfn : ∀ [IsFiniteMeasure μ], f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae
    (.of_forall hnn) (hf.integrable_of_hasCompactSupport (.of_compactSpace f))).mp hi
  have hop : Measure.IsOpenPosMeasure μ := ⟨fun U hUo ⟨z, hzU⟩ h0 => by
    let e := chartAt (EuclideanSpace ℝ (Fin n)) z
    have hz := mem_chart_source (EuclideanSpace ℝ (Fin n)) z
    have hWo := e.symm.continuousOn.isOpen_inter_preimage e.open_target hUo
    have hhe := s1_scAt (n := n) (chart_mem_atlas _ z)
    have h0a := (lintegral_eq_zero_iff' ((ENNReal.continuous_ofReal.comp_continuousOn
      ((s1_gDSm hhe).continuousOn.mono inter_subset_left)).aemeasurable hWo.measurableSet)).mp
      (nonpos_iff_eq_zero.mp ((s1_volAp (n := n) hV z
        hWo.measurableSet inter_subset_left).symm.le.trans
        ((measure_mono fun _ h => e.left_inv h.2 ▸ h.1.2).trans h0.le)))
    have : (ae (volume.restrict (e.target ∩ e.symm ⁻¹' U))).NeBot := ae_neBot.mpr fun h =>
      hWo.measure_ne_zero volume ⟨e z, e.map_source hz, by simpa [e.left_inv hz]⟩
        (by simpa using congrArg (· Set.univ) h)
    obtain ⟨y, hρ, hy⟩ := (h0a.and (ae_restrict_mem hWo.measurableSet)).exists
    exact (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (s1_gMPos hhe hy.1))).ne' hρ⟩
  have hq : ∀ [Measure.IsOpenPosMeasure μ], f = 0 :=
    (hf.ae_eq_iff_eq μ continuous_const).mp (@hfn (s1_volFin hV))
  exact congrFun (@hq hop) x
end S1A
theorem exists_unique_riemannianVolume (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)] :
    ∃! μ : MeasureTheory.Measure M, IsRiemannianVolume n M μ :=
  let ⟨⟨μ, hμ⟩, _, hu⟩ := s1_volCore (n := n) (M := M); ⟨μ, hμ, fun _ h => hu h hμ⟩
theorem s1_hilbertCompletion_extend {S₁ S₂ : Type*}
    [AddCommGroup S₁] [Module ℝ S₁] [AddCommGroup S₂] [Module ℝ S₂]
    {ip₁ : S₁ → S₁ → ℝ} {ip₂ : S₂ → S₂ → ℝ}
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] {ι₁ : S₁ →ₗ[ℝ] H₁}
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] {ι₂ : S₂ →ₗ[ℝ] H₂}
    (h₁ : IsHilbertCompletion ip₁ ι₁) (h₂ : IsHilbertCompletion ip₂ ι₂)
    (T : S₁ →ₗ[ℝ] S₂) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ u : S₁, ip₂ (T u) (T u) ≤ C ^ 2 * ip₁ u u) :
    ∃! L : H₁ →L[ℝ] H₂, ∀ u : S₁, L (ι₁ u) = ι₂ (T u) := by
  have nb : ∀ u, ‖ι₂ (T u)‖ ≤ C * ‖ι₁ u‖ := fun u => le_of_sq_le_sq
    (by rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h₂.2.2, h₁.2.2]
        exact hbound u)
    (mul_nonneg hC (norm_nonneg _))
  have hk : ∀ u v, ι₁ u = ι₁ v → ι₂ (T u) = ι₂ (T v) := fun u v h =>
    sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa [map_sub, h] using nb (u - v)))
  let R := LinearMap.range ι₁
  let f₀ : R →ₗ[ℝ] H₂ := ⟨⟨fun y => ι₂ (T y.2.choose), fun y z =>
      (hk _ _ ((y + z).2.choose_spec.trans (by
        change (y : H₁) + z = _; rw [← y.2.choose_spec, ← z.2.choose_spec, ← map_add]))).trans
        (by simp)⟩, fun c y => (hk _ _ ((c • y).2.choose_spec.trans (by
        change c • (y : H₁) = _; rw [← y.2.choose_spec, ← map_smul]))).trans (by simp)⟩
  have hf : ∀ u, f₀ ⟨ι₁ u, u, rfl⟩ = ι₂ (T u) := fun u => hk _ _ (⟨ι₁ u, u, rfl⟩ : R).2.choose_spec
  let g₀ := f₀.mkContinuous C fun ⟨_, u, rfl⟩ => (hf u).symm ▸ nb u
  have hd : DenseRange (R.subtypeL : R → H₁) := by
    rw [denseRange_iff_closure_range]; exact Subtype.range_coe (s := (R : Set H₁)) ▸
      h₁.2.1.closure_range
  have go : ∀ [CompleteSpace H₂], ∃! L : H₁ →L[ℝ] H₂, ∀ u, L (ι₁ u) = ι₂ (T u) := fun {_} =>
    let he : ∀ u, g₀.extend R.subtypeL (ι₁ u) = ι₂ (T u) := fun u =>
      (g₀.extend_eq hd (Isometry.isUniformInducing fun _ _ => rfl) ⟨_, u, rfl⟩).trans (hf u)
    ⟨_, he, fun L' hL' => ContinuousLinearMap.ext (congrFun (h₁.2.1.equalizer L'.continuous
      (g₀.extend R.subtypeL).continuous (funext fun u => (hL' u).trans (he u).symm)))⟩
  exact @go h₂.1
theorem s1_hilbertCompletion_unique {S : Type*} [AddCommGroup S] [Module ℝ S]
    {ip : S → S → ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : S →ₗ[ℝ] H}
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] {ι' : S →ₗ[ℝ] H'}
    (h : IsHilbertCompletion ip ι) (h' : IsHilbertCompletion ip ι') :
    ∃ Φ : H ≃ₗᵢ[ℝ] H', ∀ u : S, Φ (ι u) = ι' u := by
  obtain ⟨L, hL, _⟩ := s1_hilbertCompletion_extend h h' .id zero_le_one fun _ => by simp
  obtain ⟨K, hK, _⟩ := s1_hilbertCompletion_extend h' h .id zero_le_one fun _ => by simp
  exact ⟨⟨⟨L.toLinearMap, K,
    congrFun (h.2.1.equalizer (K.comp L).continuous continuous_id
      (funext fun u => by simp [hL u, hK u])),
    congrFun (h'.2.1.equalizer (L.comp K).continuous continuous_id
      (funext fun u => by simp [hK u, hL u]))⟩,
    congrFun (h.2.1.equalizer L.continuous.norm continuous_norm (funext fun u =>
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
            exact (congrArg₂ (inner ℝ) (hL u) (hL u)).trans
              ((h'.2.2 ..).trans (h.2.2 ..).symm))))⟩, hL⟩
section S1HC
open UniformSpace
theorem s1_hcEx {S : Type} [AddCommGroup S] [Module ℝ S] {ip : S → S → ℝ}
    (hs : ∀ u v, ip u v = ip v u) (hnn : ∀ u, 0 ≤ ip u u) (ha : ∀ u v w, ip (u + v) w =
      ip u w + ip v w) (hm : ∀ (c : ℝ) u v, ip (c • u) v = c * ip u v) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (ι : S →ₗ[ℝ] H),
      IsHilbertCompletion ip ι := by
  let c : PreInnerProductSpace.Core ℝ S :=
    ⟨⟨ip⟩, fun x y => by simpa using hs y x, hnn, ha, fun x y r => by simpa using hm r x y⟩
  let sn := @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ S _ _ _ c
  let ip0 := @InnerProductSpace.ofCore ℝ S _ _ _ c; let u := sn.toUniformSpace
  exact ⟨@Completion S u, @Completion.instNormedAddCommGroup S sn,
    @Completion.innerProductSpace ℝ S _ sn ip0,
    ⟨⟨@Completion.coe' S u, @Completion.coe_add S u _ _⟩, @Completion.coe_smul ℝ S u _ _⟩,
    @Completion.completeSpace S u, @Completion.denseRange_coe S u,
    @Completion.inner_coe ℝ S _ sn ip0⟩
end S1HC
end VolAndCompletion

abbrev RoundSphere (n : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 : ℝ)
private abbrev s4_Amb (n : ℕ) : Type := EuclideanSpace ℝ (Fin (n + 1))
private abbrev s4_Mod (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)
private abbrev s4_Sph (n : ℕ) : Type := Metric.sphere (0 : s4_Amb n) 1
private theorem s4_hasMFDerivAt_bilin {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (s4_Mod n) M]
    {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {B : E₁ × E₂ → E₃} (hB : IsBoundedBilinearMap ℝ B) {x : M} {f : M → E₁} {g : M → E₂}
    {df : TangentSpace (𝓡 n) x →L[ℝ] E₁} {dg : TangentSpace (𝓡 n) x →L[ℝ] E₂}
    (hf : HasMFDerivAt (𝓡 n) 𝓘(ℝ, E₁) f x df) (hg : HasMFDerivAt (𝓡 n) 𝓘(ℝ, E₂) g x dg) :
    HasMFDerivAt (𝓡 n) 𝓘(ℝ, E₃) (fun z => B (f z, g z)) x
      ((hB.deriv (f x, g x)).comp (df.prod dg)) :=
  have hfg : HasMFDerivAt (𝓡 n) 𝓘(ℝ, E₁ × E₂) (fun z => (f z, g z)) x (df.prod dg) :=
    ⟨hf.1.prodMk hg.1, hf.2.prodMk hg.2⟩
  (hB.hasFDerivAt (f x, g x)).hasMFDerivAt.comp x hfg
private theorem s4_hasMFDerivAt_smul {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (s4_Mod n) M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : M} {f : M → ℝ} {g : M → F}
    {df : TangentSpace (𝓡 n) x →L[ℝ] ℝ} {dg : TangentSpace (𝓡 n) x →L[ℝ] F}
    (hf : HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ) f x df) (hg : HasMFDerivAt (𝓡 n) 𝓘(ℝ, F) g x dg) :
    HasMFDerivAt (𝓡 n) 𝓘(ℝ, F) (fun z => f z • g z) x (f x • dg + df.smulRight (g x)) := by
  have h := s4_hasMFDerivAt_bilin (isBoundedBilinearMap_smul (𝕜 := ℝ) (E := F)) hf hg
  have heq : f x • dg + df.smulRight (g x) =
      ((isBoundedBilinearMap_smul (𝕜 := ℝ) (E := F)).deriv (f x, g x)).comp (df.prod dg) :=
    ContinuousLinearMap.ext fun u => by
      have hl : (f x • dg + df.smulRight (g x)) u = f x • dg u + df u • g x := rfl
      have hr : (((isBoundedBilinearMap_smul (𝕜 := ℝ) (E := F)).deriv (f x, g x)).comp
          (df.prod dg)) u = f x • dg u + df u • g x := rfl
      exact hl.trans hr.symm
  rwa [heq]
private theorem s4_contMDiffAt_mvfderiv_triv {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (s4_Mod n) M] [IsManifold (𝓡 n) ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : M → F} (hG : ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ G) (x₀ : M) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, s4_Mod n →L[ℝ] F) ∞
      (fun x => (mvfderiv (𝓡 n) G x).comp
        ((trivializationAt (s4_Mod n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x)) x₀ := by
  set e := trivializationAt (s4_Mod n) (TangentSpace (𝓡 n)) x₀
  have hmem : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have htf : ContMDiff (𝓡 n).tangent (𝓘(ℝ, F)).tangent ∞ (tangentMap (𝓡 n) 𝓘(ℝ, F) G) :=
    hG.contMDiff_tangentMap (by simp)
  have hd : ∀ v : s4_Mod n, ContMDiffAt (𝓡 n) 𝓘(ℝ, F) ∞
      (fun x => mvfderiv (𝓡 n) G x (e.symmL ℝ x v)) x₀ := fun v => by
    have hs : ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
        (fun x => Bundle.TotalSpace.mk' (s4_Mod n) x (e.symmL ℝ x v)) x₀ := by
      rw [Bundle.contMDiffAt_section]
      refine (contMDiffAt_const (c := v)).congr_of_eventuallyEq ?_
      filter_upwards [e.open_baseSet.mem_nhds hmem] with x hx
      have h1 := e.continuousLinearMapAt_symmL (R := ℝ) hx v
      rwa [e.continuousLinearMapAt_apply ℝ, e.coe_linearMapAt_of_mem hx] at h1
    exact (contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F)).contMDiffAt.comp x₀
      (htf.contMDiffAt.comp x₀ hs)
  have hsum : (fun x => (mvfderiv (𝓡 n) G x).comp (e.symmL ℝ x)) =
      fun x => ∑ i : Fin n, (EuclideanSpace.proj i).smulRight
        (mvfderiv (𝓡 n) G x (e.symmL ℝ x (EuclideanSpace.single i 1))) := by
    funext x; ext v
    have hv : v = ∑ i : Fin n, EuclideanSpace.proj i v • EuclideanSpace.single i 1 := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    simp only [ContinuousLinearMap.comp_apply, map_sum, map_smul, sum_apply,
      ContinuousLinearMap.smulRight_apply]
  rw [hsum]
  exact ContMDiffAt.sum fun i _ =>
    ((ContinuousLinearMap.smulRightL ℝ (s4_Mod n) F
      (EuclideanSpace.proj i)).contDiff.contMDiff.contMDiffAt).comp x₀
      (hd (EuclideanSpace.single i 1))
private theorem s4_second_deriv_comm {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (s4_Mod n) M] [IsManifold (𝓡 n) ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : M}
    {X Y : ∀ z : M, TangentSpace (𝓡 n) z}
    (hX : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun z => Bundle.TotalSpace.mk' (s4_Mod n) z (X z)) x)
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun z => Bundle.TotalSpace.mk' (s4_Mod n) z (Y z)) x)
    {G : M → F} (hG : ContMDiffAt (𝓡 n) 𝓘(ℝ, F) ∞ G x) :
    mvfderiv (𝓡 n) (fun z => mvfderiv (𝓡 n) G z (Y z)) x (X x) -
      mvfderiv (𝓡 n) (fun z => mvfderiv (𝓡 n) G z (X z)) x (Y x) =
    mvfderiv (𝓡 n) G x (VectorField.mlieBracket (𝓡 n) X Y x) := by
  set c := extChartAt (𝓡 n) x
  have hx : x ∈ c.source := mem_extChartAt_source x
  have hy : c x ∈ c.target := mem_extChartAt_target x
  have hopenT : IsOpen c.target := isOpen_extChartAt_target x
  have hopenS : IsOpen c.source := isOpen_extChartAt_source x
  have htop : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hcsymm : ∀ y ∈ c.target, ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.symm y := fun y hy' =>
    (contMDiffOn_extChartAt_symm x y hy').contMDiffAt (hopenT.mem_nhds hy')
  have hcat : ∀ z ∈ c.source, ContMDiffAt (𝓡 n) (𝓡 n) ∞ c z := fun z hz => by
    rw [extChartAt_source] at hz; exact contMDiffAt_extChartAt' hz
  have hleft : ∀ y ∈ c.target,
      (mfderiv (𝓡 n) (𝓡 n) c (c.symm y)).comp (mfderiv (𝓡 n) (𝓡 n) c.symm y) =
        ContinuousLinearMap.id ℝ _ := fun y hy' => by
    rw [← mfderiv_comp y ((hcat _ (c.map_target hy')).mdifferentiableAt htop)
      ((hcsymm y hy').mdifferentiableAt htop)]
    have hev : c ∘ c.symm =ᶠ[nhds y] id :=
      Filter.eventually_of_mem (hopenT.mem_nhds hy') fun z hz => c.right_inv hz
    exact hev.mfderiv_eq.trans mfderiv_id
  have hright : ∀ y ∈ c.target,
      (mfderiv (𝓡 n) (𝓡 n) c.symm y).comp (mfderiv (𝓡 n) (𝓡 n) c (c.symm y)) =
        ContinuousLinearMap.id ℝ _ := fun y hy' => by
    have h1 : MDifferentiableAt (𝓡 n) (𝓡 n) c.symm (c (c.symm y)) := by
      rw [c.right_inv hy']; exact (hcsymm y hy').mdifferentiableAt htop
    have h2 : MDifferentiableAt (𝓡 n) (𝓡 n) c (c.symm y) :=
      (hcat _ (c.map_target hy')).mdifferentiableAt htop
    have hc := mfderiv_comp (c.symm y) h1 h2
    rw [c.right_inv hy'] at hc
    rw [← hc]
    have hev : c.symm ∘ c =ᶠ[nhds (c.symm y)] id :=
      Filter.eventually_of_mem (hopenS.mem_nhds (c.map_target hy')) fun z hz => c.left_inv hz
    exact hev.mfderiv_eq.trans mfderiv_id
  have heqv : ∀ y ∈ c.target,
      ∃ e : TangentSpace (𝓡 n) y ≃L[ℝ] TangentSpace (𝓡 n) (c.symm y),
        (e : TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) (c.symm y)) =
          mfderiv (𝓡 n) (𝓡 n) c.symm y ∧
        (e.symm : TangentSpace (𝓡 n) (c.symm y) →L[ℝ] TangentSpace (𝓡 n) y) =
          mfderiv (𝓡 n) (𝓡 n) c (c.symm y) := fun y hy' =>
    let e : TangentSpace (𝓡 n) y ≃L[ℝ] TangentSpace (𝓡 n) (c.symm y) :=
      ContinuousLinearEquiv.equivOfInverse (mfderiv (𝓡 n) (𝓡 n) c.symm y)
        (mfderiv (𝓡 n) (𝓡 n) c (c.symm y))
        (fun u => congrFun (congrArg DFunLike.coe (hleft y hy')) u)
        (fun u => congrFun (congrArg DFunLike.coe (hright y hy')) u)
    ⟨e, rfl, rfl⟩
  have hcs_inv : ∀ y ∈ c.target, ∀ v : TangentSpace (𝓡 n) (c.symm y),
      mfderiv (𝓡 n) (𝓡 n) c.symm y ((mfderiv (𝓡 n) (𝓡 n) c.symm y).inverse v) = v := by
    intro y hy' v
    obtain ⟨e, he1, _⟩ := heqv y hy'
    rw [← he1, ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply v
  let g : s4_Mod n → F := G ∘ c.symm
  have hg : ContDiffAt ℝ ∞ g (c x) :=
    ((c.left_inv hx ▸ hG).comp (c x) (hcsymm (c x) hy)).contDiffAt
  let Xc : s4_Mod n → s4_Mod n :=
    VectorField.mpullbackWithin 𝓘(ℝ, s4_Mod n) (𝓡 n) c.symm X (Set.range (𝓡 n))
  let Yc : s4_Mod n → s4_Mod n :=
    VectorField.mpullbackWithin 𝓘(ℝ, s4_Mod n) (𝓡 n) c.symm Y (Set.range (𝓡 n))
  have hdiffPull : ∀ {Z : ∀ z : M, TangentSpace (𝓡 n) z},
      MDifferentiableAt (𝓡 n) (𝓡 n).tangent
        (fun z => Bundle.TotalSpace.mk' (s4_Mod n) z (Z z)) x →
      DifferentiableAt ℝ
        (VectorField.mpullbackWithin 𝓘(ℝ, s4_Mod n) (𝓡 n) c.symm Z (Set.range (𝓡 n)))
        (c x) := fun {Z} hZ => by
    obtain ⟨e, he1, _⟩ := heqv (c x) hy
    have hinv : (mfderivWithin 𝓘(ℝ, s4_Mod n) (𝓡 n) c.symm Set.univ (c x)).IsInvertible := by
      rw [mfderivWithin_univ]
      change (mfderiv (𝓡 n) (𝓡 n) c.symm (c x)).IsInvertible
      rw [← he1]; exact ⟨e, rfl⟩
    have hZ' : MDifferentiableWithinAt (𝓡 n) (𝓡 n).tangent
        (fun z => Bundle.TotalSpace.mk' (s4_Mod n) z (Z z)) Set.univ (c.symm (c x)) := by
      rw [c.left_inv hx]; exact hZ.mdifferentiableWithinAt
    have hcs' : ContMDiffWithinAt 𝓘(ℝ, s4_Mod n) (𝓡 n) ∞ c.symm Set.univ (c x) :=
      (hcsymm (c x) hy).contMDiffWithinAt
    have hm : MDifferentiableAt 𝓘(ℝ, s4_Mod n) (𝓘(ℝ, s4_Mod n)).tangent
        (fun y => Bundle.TotalSpace.mk' (s4_Mod n) y
          (VectorField.mpullbackWithin 𝓘(ℝ, s4_Mod n) (𝓡 n) c.symm Z (Set.range (𝓡 n)) y))
        (c x) := by
      simp only [modelWithCornersSelf_coe, Set.range_id]
      have h0 := hZ'.mpullbackWithin_vectorField_inter hcs' hinv (Set.mem_univ _)
        uniqueMDiffOn_univ (WithTop.coe_le_coe.mpr le_top)
      simp only [Set.preimage_univ, Set.inter_univ, mdifferentiableWithinAt_univ] at h0
      exact h0
    exact (((contMDiff_snd_tangentBundle_modelSpace (s4_Mod n)
      𝓘(ℝ, s4_Mod n)).contMDiffAt.mdifferentiableAt htop).comp (c x) hm).differentiableAt
  have hXc : DifferentiableAt ℝ Xc (c x) := hdiffPull hX
  have hYc : DifferentiableAt ℝ Yc (c x) := hdiffPull hY
  have hg1 : ContDiffAt ℝ 1 g (c x) := hg.of_le (WithTop.coe_le_coe.mpr le_top)
  have hgev : ∀ᶠ y in nhds (c x), DifferentiableAt ℝ g y :=
    (hg1.eventually (by simp)).mono fun _ hy' => hy'.differentiableAt one_ne_zero
  have hstep : ∀ {U V : ∀ z : M, TangentSpace (𝓡 n) z},
      let Uc : s4_Mod n → s4_Mod n :=
        VectorField.mpullbackWithin 𝓘(ℝ, s4_Mod n) (𝓡 n) c.symm U (Set.range (𝓡 n))
      let Vc : s4_Mod n → s4_Mod n :=
        VectorField.mpullbackWithin 𝓘(ℝ, s4_Mod n) (𝓡 n) c.symm V (Set.range (𝓡 n))
      DifferentiableAt ℝ Vc (c x) →
      mvfderiv (𝓡 n) (fun z => mvfderiv (𝓡 n) G z (V z)) x (U x) =
        fderiv ℝ (fderiv ℝ g) (c x) (Uc (c x)) (Vc (c x)) +
          fderiv ℝ g (c x) (fderiv ℝ Vc (c x) (Uc (c x))) := by
    intro U V Uc Vc hVc
    have hfg : DifferentiableAt ℝ (fderiv ℝ g) (c x) :=
      ((hg.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiffAt ℝ 2 g (c x)).fderiv_right
        (by norm_num)).differentiableAt one_ne_zero
    let H : M → F := fun z => mvfderiv (𝓡 n) G z (V z)
    have hev : (fun y => fderiv ℝ g y (Vc y)) =ᶠ[nhds (c x)] H ∘ c.symm := by
      filter_upwards [hopenT.mem_nhds hy, hgev] with y hy' hgy
      have hGy : MDifferentiableAt (𝓡 n) 𝓘(ℝ, F) G (c.symm y) := by
        have hgc : G =ᶠ[nhds (c.symm y)] g ∘ c :=
          Filter.eventually_of_mem (hopenS.mem_nhds (c.map_target hy')) fun z hz => by
            change G z = G (c.symm (c z)); rw [c.left_inv hz]
        have hgy' : MDifferentiableAt (𝓡 n) 𝓘(ℝ, F) g (c (c.symm y)) := by
          rw [c.right_inv hy']; exact hgy.mdifferentiableAt
        exact (hgy'.comp (c.symm y)
          ((hcat _ (c.map_target hy')).mdifferentiableAt htop)).congr_of_eventuallyEq hgc
      change fderiv ℝ (G ∘ c.symm) y (Vc y) = mfderiv (𝓡 n) 𝓘(ℝ, F) G (c.symm y) (V (c.symm y))
      rw [← mfderiv_eq_fderiv, mfderiv_comp y hGy ((hcsymm y hy').mdifferentiableAt htop)]
      refine congrArg (mfderiv (𝓡 n) 𝓘(ℝ, F) G (c.symm y)) ?_
      simp only [Vc, VectorField.mpullbackWithin_apply, modelWithCornersSelf_coe, Set.range_id,
        mfderivWithin_univ]
      exact hcs_inv y hy' (V (c.symm y))
    have hdiff_comp : DifferentiableAt ℝ (H ∘ c.symm) (c x) :=
      (hfg.clm_apply hVc).congr_of_eventuallyEq hev.symm
    have hmd_fn : MDifferentiableAt (𝓡 n) 𝓘(ℝ, F) H x := by
      have hcongr : H =ᶠ[nhds x] (H ∘ c.symm) ∘ c :=
        Filter.eventually_of_mem (hopenS.mem_nhds hx) fun z hz => by simp [c.left_inv hz]
      exact (hdiff_comp.mdifferentiableAt.comp x
        ((hcat x hx).mdifferentiableAt htop)).congr_of_eventuallyEq hcongr
    have hch : fderiv ℝ (fun y => fderiv ℝ g y (Vc y)) (c x) (Uc (c x)) =
        fderiv ℝ (fderiv ℝ g) (c x) (Uc (c x)) (Vc (c x)) +
          fderiv ℝ g (c x) (fderiv ℝ Vc (c x) (Uc (c x))) := by
      rw [(hfg.hasFDerivAt.clm_apply hVc.hasFDerivAt).fderiv]
      exact add_comm _ _
    have hU : mfderiv (𝓡 n) (𝓡 n) c.symm (c x) (Uc (c x)) = U (c.symm (c x)) := by
      simp only [Uc, VectorField.mpullbackWithin_apply, modelWithCornersSelf_coe, Set.range_id,
        mfderivWithin_univ]
      have h0 := hcs_inv (c x) hy (U (c.symm (c x)))
      exact h0
    have hcompH : fderiv ℝ (H ∘ c.symm) (c x) (Uc (c x)) = mvfderiv (𝓡 n) H x (U x) := by
      rw [← mfderiv_eq_fderiv]
      have hmd' : MDifferentiableAt (𝓡 n) 𝓘(ℝ, F) H (c.symm (c x)) := by
        rw [c.left_inv hx]; exact hmd_fn
      refine (congrFun (congrArg DFunLike.coe
        (mfderiv_comp (c x) hmd' ((hcsymm (c x) hy).mdifferentiableAt htop))) (Uc (c x))).trans ?_
      change mfderiv (𝓡 n) 𝓘(ℝ, F) H (c.symm (c x))
        (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) (Uc (c x))) = mvfderiv (𝓡 n) H x (U x)
      rw [hU]
      generalize c.symm (c x) = z, c.left_inv hx = hzx
      subst hzx; rfl
    rw [← hcompH, ← hev.fderiv_eq, hch]
  rw [hstep hYc, hstep hXc]
  have hg2 : ContDiffAt ℝ 2 g (c x) := hg.of_le (WithTop.coe_le_coe.mpr le_top)
  have hsymm : fderiv ℝ (fderiv ℝ g) (c x) (Xc (c x)) (Yc (c x)) =
      fderiv ℝ (fderiv ℝ g) (c x) (Yc (c x)) (Xc (c x)) :=
    hg2.isSymmSndFDerivAt (by simp) (Xc (c x)) (Yc (c x))
  rw [hsymm, add_sub_add_left_eq_sub, ← map_sub]
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_apply]
  change fderiv ℝ g (c x) _ = mfderiv (𝓡 n) 𝓘(ℝ, F) G x _
  have hlb : VectorField.lieBracketWithin ℝ Xc Yc
      (c.symm ⁻¹' Set.univ ∩ Set.range (𝓡 n)) (c x) =
      fderiv ℝ Yc (c x) (Xc (c x)) - fderiv ℝ Xc (c x) (Yc (c x)) := by
    have hset : c.symm ⁻¹' (Set.univ : Set M) ∩ Set.range (𝓡 n) = Set.univ := by simp
    rw [hset, VectorField.lieBracketWithin_univ]
    rfl
  rw [← hlb]
  have hG' : MDifferentiableAt (𝓡 n) 𝓘(ℝ, F) G (c.symm (c x)) := by
    rw [c.left_inv hx]; exact hG.mdifferentiableAt htop
  set w := VectorField.lieBracketWithin ℝ Xc Yc (c.symm ⁻¹' Set.univ ∩ Set.range (𝓡 n)) (c x)
  have hc := congrFun (congrArg DFunLike.coe
    (mfderiv_comp (c x) hG' ((hcsymm (c x) hy).mdifferentiableAt htop))) w
  refine ((congrFun (congrArg DFunLike.coe mfderiv_eq_fderiv) w).symm.trans hc).trans ?_
  obtain ⟨e, he1, he2⟩ := heqv (c x) hy
  have hinv_c : (mfderiv (𝓡 n) (𝓡 n) c (c.symm (c x))).inverse w =
      mfderiv (𝓡 n) (𝓡 n) c.symm (c x) w := by
    rw [← he2, ← he1]
    exact congrFun (congrArg DFunLike.coe (ContinuousLinearMap.inverse_equiv e.symm)) w
  refine (congrArg (mfderiv (𝓡 n) 𝓘(ℝ, F) G (c.symm (c x))) hinv_c.symm).trans ?_
  generalize c.symm (c x) = z, c.left_inv hx = hzx
  subst hzx; rfl
private noncomputable def s4_dCoe {n : ℕ} (x : s4_Sph n) :
    TangentSpace (𝓡 n) x →L[ℝ] s4_Amb n :=
  mvfderiv (𝓡 n) (Subtype.val : s4_Sph n → s4_Amb n) x
private theorem s4_dCoe_injective {n : ℕ} (x : s4_Sph n) :
    Function.Injective (s4_dCoe x) := by
  have _inst : Fact (Module.finrank ℝ (s4_Amb n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact injective_mvfderiv_subtypeVal_sphere (n := n) (E := s4_Amb n) x
private theorem s4_dCoe_range {n : ℕ} (x : s4_Sph n) :
    LinearMap.range (s4_dCoe x).toLinearMap = (Submodule.span ℝ {(x : s4_Amb n)})ᗮ := by
  have _inst : Fact (Module.finrank ℝ (s4_Amb n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact range_mvfderiv_subtypeVal (n := n) (E := s4_Amb n) x
private theorem s4_inner_dCoe_self {n : ℕ} (x : s4_Sph n) (u : TangentSpace (𝓡 n) x) :
    inner ℝ (s4_dCoe x u) (x : s4_Amb n) = 0 := by
  have hmem : s4_dCoe x u ∈ (Submodule.span ℝ {(x : s4_Amb n)})ᗮ := by
    rw [← s4_dCoe_range x]; exact ⟨u, rfl⟩
  rwa [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
private noncomputable def s4_orthProjCLM {n : ℕ} (x : s4_Sph n) :
    s4_Amb n →L[ℝ] s4_Amb n :=
  ContinuousLinearMap.id ℝ (s4_Amb n) - (innerSL ℝ (x : s4_Amb n)).smulRight (x : s4_Amb n)
private theorem s4_orthProj_apply {n : ℕ} (x : s4_Sph n) (w : s4_Amb n) :
    s4_orthProjCLM x w = w - inner ℝ w (x : s4_Amb n) • (x : s4_Amb n) := by
  simp [s4_orthProjCLM, real_inner_comm]
private theorem s4_orthProj_mem {n : ℕ} (x : s4_Sph n) (w : s4_Amb n) :
    s4_orthProjCLM x w ∈ LinearMap.range (s4_dCoe x).toLinearMap := by
  rw [s4_dCoe_range x, Submodule.mem_orthogonal_singleton_iff_inner_left, s4_orthProj_apply]
  simp [inner_sub_left, inner_smul_left]
private theorem s4_sphereProj_add {n : ℕ} (x : s4_Sph n) (w₁ w₂ : s4_Amb n) :
    (LinearEquiv.ofInjective (s4_dCoe x).toLinearMap (s4_dCoe_injective x)).symm
        ⟨s4_orthProjCLM x (w₁ + w₂), s4_orthProj_mem x (w₁ + w₂)⟩ =
      (LinearEquiv.ofInjective (s4_dCoe x).toLinearMap (s4_dCoe_injective x)).symm
        ⟨s4_orthProjCLM x w₁, s4_orthProj_mem x w₁⟩ +
      (LinearEquiv.ofInjective (s4_dCoe x).toLinearMap (s4_dCoe_injective x)).symm
        ⟨s4_orthProjCLM x w₂, s4_orthProj_mem x w₂⟩ := by
  set eqv := LinearEquiv.ofInjective (s4_dCoe x).toLinearMap (s4_dCoe_injective x)
  rw [← map_add eqv.symm]; exact congrArg eqv.symm (Subtype.ext (map_add _ w₁ w₂))
private theorem s4_sphereProj_smul {n : ℕ} (x : s4_Sph n) (c : ℝ) (w : s4_Amb n) :
    (LinearEquiv.ofInjective (s4_dCoe x).toLinearMap (s4_dCoe_injective x)).symm
        ⟨s4_orthProjCLM x (c • w), s4_orthProj_mem x (c • w)⟩ =
      c • (LinearEquiv.ofInjective (s4_dCoe x).toLinearMap (s4_dCoe_injective x)).symm
        ⟨s4_orthProjCLM x w, s4_orthProj_mem x w⟩ := by
  set eqv := LinearEquiv.ofInjective (s4_dCoe x).toLinearMap (s4_dCoe_injective x)
  rw [← map_smul eqv.symm]; exact congrArg eqv.symm (Subtype.ext (map_smul _ c w))
private noncomputable def s4_sphereProjLM {n : ℕ} (x : s4_Sph n) :
    s4_Amb n →ₗ[ℝ] TangentSpace (𝓡 n) x where
  toFun w := (LinearEquiv.ofInjective (s4_dCoe x).toLinearMap (s4_dCoe_injective x)).symm
    ⟨s4_orthProjCLM x w, s4_orthProj_mem x w⟩
  map_add' := s4_sphereProj_add x
  map_smul' := s4_sphereProj_smul x
private noncomputable def s4_sphereProj {n : ℕ} (x : s4_Sph n) :
    s4_Amb n →L[ℝ] TangentSpace (𝓡 n) x :=
  let _inst : NormedAddCommGroup (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (NormedAddCommGroup (s4_Mod n))
  let _inst : NormedSpace ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (NormedSpace ℝ (s4_Mod n))
  { s4_sphereProjLM x with cont := LinearMap.continuous_of_finiteDimensional (s4_sphereProjLM x) }
private theorem s4_dCoe_sphereProj {n : ℕ} (x : s4_Sph n) (w : s4_Amb n) :
    s4_dCoe x (s4_sphereProj x w) = w - inner ℝ w (x : s4_Amb n) • (x : s4_Amb n) :=
  (congrArg Subtype.val (LinearEquiv.apply_symm_apply
    (LinearEquiv.ofInjective (s4_dCoe x).toLinearMap (s4_dCoe_injective x))
    ⟨s4_orthProjCLM x w, s4_orthProj_mem x w⟩)).trans (s4_orthProj_apply x w)
private theorem s4_sphereProj_dCoe {n : ℕ} (x : s4_Sph n) (u : TangentSpace (𝓡 n) x) :
    s4_sphereProj x (s4_dCoe x u) = u :=
  s4_dCoe_injective x ((s4_dCoe_sphereProj x _).trans (by
    rw [s4_inner_dCoe_self, zero_smul, sub_zero]))
private theorem s4_sphereProj_self {n : ℕ} (x : s4_Sph n) :
    s4_sphereProj x (x : s4_Amb n) = 0 :=
  s4_dCoe_injective x ((s4_dCoe_sphereProj x _).trans (by
    rw [map_zero, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow, one_smul,
      sub_self]))
private theorem s4_inner_sphereProj {n : ℕ} (x : s4_Sph n) (w : s4_Amb n)
    (u : TangentSpace (𝓡 n) x) :
    inner ℝ (s4_dCoe x (s4_sphereProj x w)) (s4_dCoe x u) = inner ℝ w (s4_dCoe x u) := by
  rw [s4_dCoe_sphereProj, inner_sub_left, inner_smul_left,
    real_inner_comm (s4_dCoe x u) (x : s4_Amb n), s4_inner_dCoe_self, mul_zero, sub_zero]
private noncomputable def s4_sphereInnerCLM {n : ℕ} (x : s4_Sph n) :
    TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ :=
  let _ng : NormedAddCommGroup (s4_Mod n) := inferInstance
  let f : s4_Mod n →L[ℝ] s4_Mod n →L[ℝ] ℝ :=
    ((innerSL ℝ (E := s4_Amb n)).comp (s4_dCoe x : s4_Mod n →L[ℝ] s4_Amb n)).flip.comp
      (s4_dCoe x : s4_Mod n →L[ℝ] s4_Amb n)
  f
private theorem s4_sphereInnerCLM_apply {n : ℕ} (x : s4_Sph n) (u v : TangentSpace (𝓡 n) x) :
    s4_sphereInnerCLM x u v = inner ℝ (s4_dCoe x u) (s4_dCoe x v) := by
  change inner ℝ (s4_dCoe x v) (s4_dCoe x u) = inner ℝ (s4_dCoe x u) (s4_dCoe x v)
  exact real_inner_comm (s4_dCoe x u) (s4_dCoe x v)
private theorem s4_contMDiff_sphereInner (n : ℕ) :
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, s4_Mod n →L[ℝ] s4_Mod n →L[ℝ] ℝ)) ∞
      (fun x : s4_Sph n => Bundle.TotalSpace.mk' (s4_Mod n →L[ℝ] s4_Mod n →L[ℝ] ℝ)
        (E := fun y : s4_Sph n => TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y →L[ℝ] ℝ)
        x (s4_sphereInnerCLM x)) := by
  have _inst : Fact (Module.finrank ℝ (s4_Amb n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  let _ng1 : NormedAddCommGroup (s4_Mod n →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ns1 : NormedSpace ℝ (s4_Mod n →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  let _ng2 : NormedAddCommGroup (s4_Mod n →L[ℝ] s4_Mod n →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ns2 : NormedSpace ℝ (s4_Mod n →L[ℝ] s4_Mod n →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  set e := trivializationAt (s4_Mod n) (TangentSpace (𝓡 n)) x₀
  have hmem : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let L : s4_Sph n → s4_Mod n →L[ℝ] s4_Amb n := fun x => (s4_dCoe x).comp (e.symmL ℝ x)
  have hL : ContMDiffAt (𝓡 n) 𝓘(ℝ, s4_Mod n →L[ℝ] s4_Amb n) ∞ L x₀ :=
    s4_contMDiffAt_mvfderiv_triv (contMDiff_coe_sphere (m := ∞) (n := n) (E := s4_Amb n)) x₀
  have hadj : ContDiff ℝ ∞
      (ContinuousLinearMap.adjoint : (s4_Mod n →L[ℝ] s4_Amb n) → s4_Amb n →L[ℝ] s4_Mod n) :=
    (ContinuousLinearMap.adjoint : (s4_Mod n →L[ℝ] s4_Amb n) ≃ₗᵢ⋆[ℝ]
      (s4_Amb n →L[ℝ] s4_Mod n)).toContinuousLinearEquiv.contDiff
  have hLadj : ContMDiffAt (𝓡 n) 𝓘(ℝ, s4_Amb n →L[ℝ] s4_Mod n) ∞
      (fun x => ContinuousLinearMap.adjoint (L x)) x₀ :=
    hadj.contMDiff.contMDiffAt.comp x₀ hL
  have hgram : ContMDiffAt (𝓡 n) 𝓘(ℝ, s4_Mod n →L[ℝ] s4_Mod n) ∞
      (fun x => (ContinuousLinearMap.adjoint (L x)).comp (L x)) x₀ :=
    hLadj.clm_comp hL
  let isl : s4_Mod n →L[ℝ] s4_Mod n →L[ℝ] ℝ := innerSL ℝ (E := s4_Mod n)
  have hbil : ContMDiffAt (𝓡 n) 𝓘(ℝ, s4_Mod n →L[ℝ] s4_Mod n →L[ℝ] ℝ) ∞
      (fun x => isl.comp ((ContinuousLinearMap.adjoint (L x)).comp (L x))) x₀ :=
    (contMDiffAt_const (c := isl)).clm_comp hgram
  refine hbil.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hmem] with x hx
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [inCoordinates_apply_eq₂ hx hx (Set.mem_univ x),
    Bundle.Trivialization.coe_linearMapAt_of_mem _ (Set.mem_univ x),
    ← e.symmL_apply (R := ℝ) hx, ← e.symmL_apply (R := ℝ) hx]
  exact (s4_sphereInnerCLM_apply x (e.symmL ℝ x u) (e.symmL ℝ x v)).trans
    (ContinuousLinearMap.adjoint_inner_left (L x) v (L x u)).symm
private theorem s4_sphereInner_symm (n : ℕ) (x : s4_Sph n) (u v : TangentSpace (𝓡 n) x) :
    s4_sphereInnerCLM x u v = s4_sphereInnerCLM x v u := by
  rw [s4_sphereInnerCLM_apply, s4_sphereInnerCLM_apply, real_inner_comm]
private theorem s4_sphereInner_pos (n : ℕ) (x : s4_Sph n) (u : TangentSpace (𝓡 n) x)
    (hu : u ≠ 0) : 0 < s4_sphereInnerCLM x u u := by
  rw [s4_sphereInnerCLM_apply]
  exact real_inner_self_pos.mpr fun h => hu (s4_dCoe_injective x (h.trans (map_zero _).symm))
private theorem s4_sphereInner_vonN (n : ℕ) (x : s4_Sph n) :
    Bornology.IsVonNBounded ℝ {u : TangentSpace (𝓡 n) x | s4_sphereInnerCLM x u u < 1} := by
  let eqv := LinearEquiv.ofInjective (s4_dCoe x : s4_Mod n →L[ℝ] s4_Amb n).toLinearMap
    (s4_dCoe_injective x)
  let invCLM : ↥(LinearMap.range (s4_dCoe x : s4_Mod n →L[ℝ] s4_Amb n).toLinearMap) →L[ℝ]
      s4_Mod n :=
    { eqv.symm.toLinearMap with cont := eqv.symm.toLinearMap.continuous_of_finiteDimensional }
  change Bornology.IsVonNBounded ℝ {u : s4_Mod n | s4_sphereInnerCLM x u u < 1}
  rw [NormedSpace.isVonNBounded_iff, isBounded_iff_forall_norm_le]
  refine ⟨‖invCLM‖, fun u hu => ?_⟩
  have hn : ‖s4_dCoe x u‖ ≤ 1 := by
    have h2 : ‖s4_dCoe x u‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq]
      exact (s4_sphereInnerCLM_apply x u u).symm.trans_le (le_of_lt hu)
    nlinarith [norm_nonneg (s4_dCoe x u)]
  calc ‖u‖ = ‖invCLM ⟨s4_dCoe x u, u, rfl⟩‖ := congrArg norm (eqv.symm_apply_apply u).symm
    _ ≤ ‖invCLM‖ * ‖s4_dCoe x u‖ := invCLM.le_opNorm _
    _ ≤ ‖invCLM‖ * 1 := mul_le_mul_of_nonneg_left hn (norm_nonneg invCLM)
    _ = ‖invCLM‖ := mul_one _
private structure s4_Box (α : Type*) where val : α
private noncomputable def s4_sphereRB (n : ℕ) :
    s4_Box (Bundle.RiemannianBundle (TangentSpace (𝓡 n) : s4_Sph n → Type _)) :=
  ⟨⟨(Bundle.ContMDiffRiemannianMetric.mk (IB := 𝓡 n) (n := ∞) (F := s4_Mod n)
    (E := (TangentSpace (𝓡 n) : s4_Sph n → Type _))
    s4_sphereInnerCLM (s4_sphereInner_symm n) (s4_sphereInner_pos n)
    (s4_sphereInner_vonN n) (s4_contMDiff_sphereInner n)).toRiemannianMetric⟩⟩
private theorem s4_sphereIsSmoothRB (n : ℕ)
    [rb : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : s4_Sph n → Type _)]
    (hrb : rb = (s4_sphereRB n).val) :
    IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : s4_Sph n
      → Type _) :=
  ⟨s4_sphereInnerCLM, s4_contMDiff_sphereInner n, fun _ _ _ => by cases hrb; rfl⟩
private theorem s4_sphereIsC1RB (n : ℕ)
    [rb : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : s4_Sph n → Type _)]
    (hrb : rb = (s4_sphereRB n).val) :
    IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : s4_Sph n
      → Type _) :=
  IsContMDiffRiemannianBundle.of_le (h := s4_sphereIsSmoothRB n hrb)
    (WithTop.coe_le_coe.mpr le_top)
private theorem s4_contMDiffAt_sphereProj_triv {n : ℕ} (x₀ : s4_Sph n) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, s4_Amb n →L[ℝ] s4_Mod n) ∞
      (fun x => ((trivializationAt (s4_Mod n)
        (TangentSpace (𝓡 n)) x₀).continuousLinearMapAt ℝ x).comp (s4_sphereProj x)) x₀ := by
  have _inst : Fact (Module.finrank ℝ (s4_Amb n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  set e := trivializationAt (s4_Mod n) (TangentSpace (𝓡 n)) x₀
  have hmem : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let L : s4_Sph n → s4_Mod n →L[ℝ] s4_Amb n := fun x => (s4_dCoe x).comp (e.symmL ℝ x)
  have hL : ContMDiffAt (𝓡 n) 𝓘(ℝ, s4_Mod n →L[ℝ] s4_Amb n) ∞ L x₀ :=
    s4_contMDiffAt_mvfderiv_triv (contMDiff_coe_sphere (m := ∞) (n := n) (E := s4_Amb n)) x₀
  have hadj : ContDiff ℝ ∞
      (ContinuousLinearMap.adjoint : (s4_Mod n →L[ℝ] s4_Amb n) → s4_Amb n →L[ℝ] s4_Mod n) :=
    (ContinuousLinearMap.adjoint : (s4_Mod n →L[ℝ] s4_Amb n) ≃ₗᵢ⋆[ℝ]
      (s4_Amb n →L[ℝ] s4_Mod n)).toContinuousLinearEquiv.contDiff
  have hLadj : ContMDiffAt (𝓡 n) 𝓘(ℝ, s4_Amb n →L[ℝ] s4_Mod n) ∞
      (fun x => ContinuousLinearMap.adjoint (L x)) x₀ :=
    hadj.contMDiff.contMDiffAt.comp x₀ hL
  let gram : s4_Sph n → s4_Mod n →L[ℝ] s4_Mod n :=
    fun x => (ContinuousLinearMap.adjoint (L x)).comp (L x)
  have hgram : ContMDiffAt (𝓡 n) 𝓘(ℝ, s4_Mod n →L[ℝ] s4_Mod n) ∞ gram x₀ :=
    hLadj.clm_comp hL
  have hinj : Function.Injective (gram x₀) := fun u v huv => by
    have h0 : gram x₀ (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hip : inner ℝ (L x₀ (u - v)) (L x₀ (u - v)) = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      change inner ℝ (gram x₀ (u - v)) (u - v) = 0; rw [h0, inner_zero_left]
    have hsu : e.symmL ℝ x₀ (u - v) = 0 :=
      s4_dCoe_injective x₀ ((inner_self_eq_zero.mp hip).trans (map_zero _).symm)
    have h1 := congrArg (e.continuousLinearMapAt ℝ x₀) hsu
    rw [e.continuousLinearMapAt_symmL hmem, map_zero] at h1
    exact sub_eq_zero.mp h1
  let g0 : s4_Mod n ≃L[ℝ] s4_Mod n :=
    (LinearEquiv.ofBijective (gram x₀).toLinearMap
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  have hinv0 : (gram x₀).IsInvertible := ⟨g0, rfl⟩
  have hu0 : IsUnit (gram x₀) := ⟨g0.toUnit, rfl⟩
  have hinvAt : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (gram x₀) :=
    hinv0.contDiffAt_map_inverse
  have hginv : ContMDiffAt (𝓡 n) 𝓘(ℝ, s4_Mod n →L[ℝ] s4_Mod n) ∞
      (fun x => (gram x).inverse) x₀ :=
    hinvAt.contMDiffAt.comp x₀ hgram
  have hprod : ContMDiffAt (𝓡 n) 𝓘(ℝ, s4_Amb n →L[ℝ] s4_Mod n) ∞
      (fun x => (gram x).inverse.comp (ContinuousLinearMap.adjoint (L x))) x₀ :=
    hginv.clm_comp hLadj
  refine hprod.congr_of_eventuallyEq ?_
  have hevUnit : ∀ᶠ x in nhds x₀, IsUnit (gram x) :=
    hgram.continuousAt.tendsto.eventually (IsOpen.mem_nhds Units.isOpen hu0)
  filter_upwards [e.open_baseSet.mem_nhds hmem, hevUnit] with x hx hux
  refine ContinuousLinearMap.ext fun w => ?_
  have hkey : gram x (e.continuousLinearMapAt ℝ x (s4_sphereProj x w)) =
      (ContinuousLinearMap.adjoint (L x)) w := by
    apply ext_inner_right ℝ; intro z
    change inner ℝ ((ContinuousLinearMap.adjoint (L x))
        (L x (e.continuousLinearMapAt ℝ x (s4_sphereProj x w)))) z =
      inner ℝ ((ContinuousLinearMap.adjoint (L x)) w) z
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    simp only [L, ContinuousLinearMap.comp_apply, e.symmL_continuousLinearMapAt hx]
    exact s4_inner_sphereProj x w (e.symmL ℝ x z)
  obtain ⟨u, hu⟩ := hux
  let eqvx : s4_Mod n ≃L[ℝ] s4_Mod n := ContinuousLinearEquiv.ofUnit u
  have heqvx : (eqvx : s4_Mod n →L[ℝ] s4_Mod n) = gram x := hu
  change e.continuousLinearMapAt ℝ x (s4_sphereProj x w) =
    (gram x).inverse ((ContinuousLinearMap.adjoint (L x)) w)
  rw [← hkey, ← heqvx, ContinuousLinearMap.inverse_equiv]
  exact (eqvx.symm_apply_apply _).symm
private noncomputable def s4_sphereCovRaw (n : ℕ)
    (Y : ∀ x : s4_Sph n, TangentSpace (𝓡 n) x) (x : s4_Sph n) :
    TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x :=
  (s4_sphereProj x).comp (mvfderiv (𝓡 n) (fun z : s4_Sph n => s4_dCoe z (Y z)) x)
private theorem s4_mdiffAt_dCoe_apply {n : ℕ} {Y : ∀ x : s4_Sph n, TangentSpace (𝓡 n) x}
    {x : s4_Sph n}
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun z => Bundle.TotalSpace.mk' (s4_Mod n) z (Y z)) x) :
    MDifferentiableAt (𝓡 n) 𝓘(ℝ, s4_Amb n) (fun z => s4_dCoe z (Y z)) x := by
  have _inst : Fact (Module.finrank ℝ (s4_Amb n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have htf : ContMDiff (𝓡 n).tangent (𝓘(ℝ, s4_Amb n)).tangent ∞
      (tangentMap (𝓡 n) 𝓘(ℝ, s4_Amb n) (Subtype.val : s4_Sph n → s4_Amb n)) :=
    (contMDiff_coe_sphere (m := ∞) (n := n) (E := s4_Amb n)).contMDiff_tangentMap (by simp)
  have htop : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hmap : ContMDiff (𝓡 n).tangent 𝓘(ℝ, s4_Amb n) ∞
      ((fun p : TangentBundle 𝓘(ℝ, s4_Amb n) (s4_Amb n) => p.2) ∘
        tangentMap (𝓡 n) 𝓘(ℝ, s4_Amb n) (Subtype.val : s4_Sph n → s4_Amb n)) :=
    (contMDiff_snd_tangentBundle_modelSpace (s4_Amb n) 𝓘(ℝ, s4_Amb n)).comp htf
  exact ((hmap.contMDiffAt (x := ⟨x, Y x⟩)).mdifferentiableAt htop).comp x hY
private theorem s4_sphereCov_isCov (n : ℕ) :
    IsCovariantDerivativeOn (s4_Mod n) (s4_sphereCovRaw n) Set.univ where
  add {Y Z x} hY hZ _ := by
    ext u
    have hadd := ((s4_mdiffAt_dCoe_apply hY).hasMFDerivAt.add
      (s4_mdiffAt_dCoe_apply hZ).hasMFDerivAt).mfderiv
    have hfun : (fun z : s4_Sph n => s4_dCoe z ((Y + Z) z)) =
        (fun z => s4_dCoe z (Y z)) + fun z => s4_dCoe z (Z z) :=
      funext fun z => map_add (s4_dCoe z) (Y z) (Z z)
    change s4_sphereProj x (mfderiv (𝓡 n) 𝓘(ℝ, s4_Amb n) _ x u) = _
    rw [hfun, hadd]
    exact map_add (s4_sphereProj x) _ _
  leibniz {Y g x} hY hg _ := by
    ext u
    have hsmul := (s4_hasMFDerivAt_smul hg.hasMFDerivAt
      (s4_mdiffAt_dCoe_apply hY).hasMFDerivAt).mfderiv
    have hfun : (fun z : s4_Sph n => s4_dCoe z ((g • Y) z)) =
        fun z => g z • s4_dCoe z (Y z) := funext fun z => map_smul (s4_dCoe z) (g z) (Y z)
    change s4_sphereProj x (mfderiv (𝓡 n) 𝓘(ℝ, s4_Amb n) _ x u) = _
    rw [hfun, hsmul]
    change s4_sphereProj x (g x • mvfderiv (𝓡 n) (fun z => s4_dCoe z (Y z)) x u +
      (mvfderiv (𝓡 n) g x u : ℝ) • s4_dCoe x (Y x)) =
      g x • s4_sphereCovRaw n Y x u + (mvfderiv (𝓡 n) g x u : ℝ) • Y x
    rw [map_add, map_smul, map_smul, s4_sphereProj_dCoe]
    rfl
private noncomputable def s4_sphereCov (n : ℕ) :
    CovariantDerivative (𝓡 n) (s4_Mod n) (TangentSpace (𝓡 n) : s4_Sph n → Type _) where
  toFun := s4_sphereCovRaw n
  isCovariantDerivativeOnUniv := s4_sphereCov_isCov n
private theorem s4_sphereCov_smooth (n : ℕ)
    [Bundle.RiemannianBundle (TangentSpace (𝓡 n) : s4_Sph n → Type _)] :
    (s4_sphereCov n).ContMDiffCovariantDerivative ∞ := by
  have _inst : Fact (Module.finrank ℝ (s4_Amb n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨⟨fun {Y} hY => contMDiffOn_univ.mpr fun x₀ => ?_⟩⟩
  have hY' : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      (fun z => Bundle.TotalSpace.mk' (s4_Mod n) z (Y z)) := contMDiffOn_univ.mp hY
  have htf : ContMDiff (𝓡 n).tangent (𝓘(ℝ, s4_Amb n)).tangent ∞
      (tangentMap (𝓡 n) 𝓘(ℝ, s4_Amb n) (Subtype.val : s4_Sph n → s4_Amb n)) :=
    (contMDiff_coe_sphere (m := ∞) (n := n) (E := s4_Amb n)).contMDiff_tangentMap (by simp)
  have hYamb : ContMDiff (𝓡 n) 𝓘(ℝ, s4_Amb n) ∞ (fun z => s4_dCoe z (Y z)) :=
    (contMDiff_snd_tangentBundle_modelSpace (s4_Amb n) 𝓘(ℝ, s4_Amb n)).comp (htf.comp hY')
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  set e := trivializationAt (s4_Mod n) (TangentSpace (𝓡 n)) x₀
  have hmem : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hdY := s4_contMDiffAt_mvfderiv_triv hYamb x₀
  have hP := s4_contMDiffAt_sphereProj_triv x₀
  refine (hP.clm_comp hdY).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hmem] with x hx
  ext v; simp [ContinuousLinearMap.inCoordinates, s4_sphereCov, s4_sphereCovRaw]
private theorem s4_sphereCov_metric (n : ℕ)
    [rb : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : s4_Sph n → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : s4_Sph
      n → Type _)]
    (hrb : rb = (s4_sphereRB n).val) :
    (s4_sphereCov n).IsMetricCompatible := by
  have hin : ∀ z (u v : TangentSpace (𝓡 n) z),
      inner ℝ u v = s4_sphereInnerCLM z u v := fun _ _ _ => by cases hrb; rfl
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro x X Y Z _ hY hZ
  have heq : (fun z : s4_Sph n => inner ℝ (Y z) (Z z)) =
      fun z => inner ℝ (s4_dCoe z (Y z)) (s4_dCoe z (Z z)) :=
    funext fun z => (hin z _ _).trans (s4_sphereInnerCLM_apply z (Y z) (Z z))
  have hcomp := (s4_hasMFDerivAt_bilin (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := s4_Amb n))
    (s4_mdiffAt_dCoe_apply hY).hasMFDerivAt (s4_mdiffAt_dCoe_apply hZ).hasMFDerivAt).mfderiv
  rw [heq]
  have hcomp' := congrFun (congrArg DFunLike.coe hcomp) (X x)
  change (mvfderiv (𝓡 n) (fun z : s4_Sph n => inner ℝ (s4_dCoe z (Y z)) (s4_dCoe z (Z z))) x (X x) :
      ℝ) = inner ℝ (s4_dCoe x (Y x)) (mvfderiv (𝓡 n) (fun z => s4_dCoe z (Z z)) x (X x)) +
        inner ℝ (mvfderiv (𝓡 n) (fun z => s4_dCoe z (Y z)) x (X x)) (s4_dCoe x (Z x)) at hcomp'
  change (mvfderiv (𝓡 n) (fun z : s4_Sph n => inner ℝ (s4_dCoe z (Y z)) (s4_dCoe z (Z z))) x (X x) :
      ℝ) = _
  rw [hcomp']
  have h1 : inner ℝ (s4_sphereCov n Y x (X x)) (Z x) =
      inner ℝ (mvfderiv (𝓡 n) (fun z => s4_dCoe z (Y z)) x (X x)) (s4_dCoe x (Z x)) :=
    (hin x _ _).trans ((s4_sphereInnerCLM_apply x _ (Z x)).trans (s4_inner_sphereProj x _ (Z x)))
  have h2 : inner ℝ (Y x) (s4_sphereCov n Z x (X x)) =
      inner ℝ (s4_dCoe x (Y x)) (mvfderiv (𝓡 n) (fun z => s4_dCoe z (Z z)) x (X x)) :=
    (hin x _ _).trans ((s4_sphereInnerCLM_apply x (Y x) _).trans
      ((real_inner_comm _ _).trans ((s4_inner_sphereProj x _ (Y x)).trans (real_inner_comm _ _))))
  exact (add_comm _ _).trans (congrArg₂ (· + ·) h1.symm h2.symm)
private theorem s4_sphereCov_torsion (n : ℕ) : (s4_sphereCov n).torsion = 0 := by
  have _inst : Fact (Module.finrank ℝ (s4_Amb n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  ext x u v
  change (s4_sphereCov n).torsion x u v = 0
  rw [CovariantDerivative.torsion_apply_eq_extend]
  set U := FiberBundle.extend (s4_Mod n) u
  set V := FiberBundle.extend (s4_Mod n) v
  have hU : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun z => Bundle.TotalSpace.mk' (s4_Mod n) z (U z)) x :=
    FiberBundle.mdifferentiableAt_extend (𝓡 n) (s4_Mod n) u
  have hV : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun z => Bundle.TotalSpace.mk' (s4_Mod n) z (V z)) x :=
    FiberBundle.mdifferentiableAt_extend (𝓡 n) (s4_Mod n) v
  have h := s4_second_deriv_comm hU hV
    (contMDiff_coe_sphere (m := ∞) (n := n) (E := s4_Amb n)).contMDiffAt
  change s4_sphereProj x _ - s4_sphereProj x _ - _ = 0
  rw [← map_sub]
  exact sub_eq_zero.mpr ((congrArg (s4_sphereProj x) h).trans (s4_sphereProj_dCoe x _))

section QuatS3

open MeasureTheory

private abbrev QAmb : Type := s4_Amb 3
private abbrev QMod : Type := s4_Mod 3
private abbrev QSph : Type := RoundSphere 3

private noncomputable def qARaw (p : Fin 3) (x : QAmb) : QAmb :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm <|
    if p = 0 then ![-x 1, x 0, -x 3, x 2]
    else if p = 1 then ![-x 2, x 3, x 0, -x 1]
    else ![-x 3, -x 2, x 1, x 0]

private noncomputable def qA (p : Fin 3) : QAmb →L[ℝ] QAmb :=
  LinearMap.toContinuousLinearMap
    { toFun := qARaw p
      map_add' := fun x y => by
        ext i; fin_cases p <;> fin_cases i <;> simp [qARaw] <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases p <;> fin_cases i <;> simp [qARaw] }

private def qEps (p q r : Fin 3) : ℝ :=
  if (p = 0 ∧ q = 1 ∧ r = 2) ∨ (p = 1 ∧ q = 2 ∧ r = 0) ∨ (p = 2 ∧ q = 0 ∧ r = 1) then 1
  else if (p = 1 ∧ q = 0 ∧ r = 2) ∨ (p = 2 ∧ q = 1 ∧ r = 0) ∨ (p = 0 ∧ q = 2 ∧ r = 1) then -1
  else 0

private theorem qA_apply (p : Fin 3) (x : QAmb) : qA p x = qARaw p x := rfl

private theorem qA_skew (p : Fin 3) (x y : QAmb) :
    inner ℝ (qA p x) y = -inner ℝ x (qA p y) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases p <;> simp [qA_apply, qARaw] <;> ring

private theorem qA_self (p : Fin 3) (x : QAmb) : inner ℝ (qA p x) x = 0 := by
  have h1 := qA_skew p x x
  have h2 : inner ℝ x (qA p x) = inner ℝ (qA p x) x := real_inner_comm _ _
  linarith

private theorem qA_sq (p : Fin 3) (x : QAmb) : qA p (qA p x) = -x := by
  ext i; fin_cases p <;> fin_cases i <;> simp [qA_apply, qARaw]

private theorem qA_inner (p q : Fin 3) (x : QAmb) :
    inner ℝ (qA p x) (qA q x) = if p = q then inner ℝ x x else 0 := by
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos rfl, qA_skew, qA_sq, inner_neg_right, neg_neg]
  · rw [if_neg hpq, PiLp.inner_apply, Fin.sum_univ_four]
    fin_cases p <;> fin_cases q <;> first | contradiction | (simp [qA_apply, qARaw]; ring)

private theorem qA_comp (p q : Fin 3) (x : QAmb) :
    qA q (qA p x) = (if p = q then (-1 : ℝ) else 0) • x - ∑ r : Fin 3, qEps p q r • qA r x := by
  ext i
  simp only [Fin.sum_univ_three, qA_apply]
  fin_cases p <;> fin_cases q <;> fin_cases i <;> simp [qARaw, qEps] <;> try ring

private theorem qEps_swap (p q r : Fin 3) : qEps q p r = -qEps p q r := by
  fin_cases p <;> fin_cases q <;> fin_cases r <;> simp [qEps]

private theorem qSph_norm (x : QSph) : ‖(x : QAmb)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.2

private theorem qSph_inner_self (x : QSph) : inner ℝ (x : QAmb) (x : QAmb) = 1 := by
  rw [real_inner_self_eq_norm_sq, qSph_norm, one_pow]

private theorem qInt {μ : Measure QSph} [IsFiniteMeasure μ] {f : QSph → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem qSum_onb_eq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ W) (b₂ : OrthonormalBasis ι₂ ℝ W)
    (L₁ L₂ : W →ₗ[ℝ] ℝ) :
    ∑ a : ι₁, L₁ (b₁ a) * L₂ (b₁ a) = ∑ p : ι₂, L₁ (b₂ p) * L₂ (b₂ p) := by
  let u₁ : W := (InnerProductSpace.toDual ℝ W).symm L₁.toContinuousLinearMap
  let u₂ : W := (InnerProductSpace.toDual ℝ W).symm L₂.toContinuousLinearMap
  have h1 : ∀ w, L₁ w = inner ℝ u₁ w := fun w =>
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := W) (x := w)
      (y := L₁.toContinuousLinearMap)).symm
  have h2 : ∀ w, L₂ w = inner ℝ w u₂ := fun w =>
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := W) (x := w)
      (y := L₂.toContinuousLinearMap)).symm.trans (real_inner_comm w u₂)
  simp_rw [h1, h2]
  exact (b₁.sum_inner_mul_inner u₁ u₂).trans (b₂.sum_inner_mul_inner u₁ u₂).symm

section WithS3Metric

variable [Fact (Module.finrank ℝ QAmb = 3 + 1)]

private noncomputable def qE (p : Fin 3) (x : QSph) : TangentSpace (𝓡 3) x :=
  s4_sphereProj x (qA p x.1)

private theorem qE_dCoe (p : Fin 3) (x : QSph) : s4_dCoe x (qE p x) = qA p x.1 := by
  change s4_dCoe x (s4_sphereProj x (qA p x.1)) = qA p x.1
  rw [s4_dCoe_sphereProj, qA_self, zero_smul, sub_zero]

private theorem qE_smooth (p : Fin 3) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x : QSph => Bundle.TotalSpace.mk' QMod x (qE p x)) := by
  intro x₀
  let e := trivializationAt QMod (TangentSpace (𝓡 3)) x₀
  rw [Bundle.contMDiffAt_section]
  have h := (s4_contMDiffAt_sphereProj_triv x₀).clm_apply
    (((qA p).contDiff.contMDiff.comp
      (contMDiff_coe_sphere (m := ∞) (n := 3) (E := QAmb))).contMDiffAt (x := x₀))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)] with x hx
  change (e ⟨x, qE p x⟩).2 = e.continuousLinearMapAt ℝ x (qE p x)
  rw [e.continuousLinearMapAt_apply ℝ, e.coe_linearMapAt_of_mem hx]

private theorem qCov_add {Y Z : ∀ y : QSph, TangentSpace (𝓡 3) y} {x : QSph}
    (hY : MDifferentiableAt (𝓡 3) 𝓘(ℝ, QAmb) (fun y => s4_dCoe y (Y y)) x)
    (hZ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, QAmb) (fun y => s4_dCoe y (Z y)) x)
    (u : TangentSpace (𝓡 3) x) :
    s4_sphereCov 3 (fun y => Y y + Z y) x u =
      s4_sphereCov 3 Y x u + s4_sphereCov 3 Z x u := by
  have hadd := (hY.hasMFDerivAt.add hZ.hasMFDerivAt).mfderiv
  have hfun : (fun z : QSph => s4_dCoe z (Y z + Z z)) =
      (fun z => s4_dCoe z (Y z)) + fun z => s4_dCoe z (Z z) :=
    funext fun z => map_add (s4_dCoe z) (Y z) (Z z)
  change s4_sphereProj x (mfderiv (𝓡 3) 𝓘(ℝ, QAmb) _ x u) = _
  rw [hfun, hadd]
  exact map_add (s4_sphereProj x) _ _

private theorem qCov_sub {Y Z : ∀ y : QSph, TangentSpace (𝓡 3) y} {x : QSph}
    (hY : MDifferentiableAt (𝓡 3) 𝓘(ℝ, QAmb) (fun y => s4_dCoe y (Y y)) x)
    (hZ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, QAmb) (fun y => s4_dCoe y (Z y)) x)
    (u : TangentSpace (𝓡 3) x) :
    s4_sphereCov 3 (fun y => Y y - Z y) x u =
      s4_sphereCov 3 Y x u - s4_sphereCov 3 Z x u := by
  have hsub := (hY.hasMFDerivAt.sub hZ.hasMFDerivAt).mfderiv
  have hfun : (fun z : QSph => s4_dCoe z (Y z - Z z)) =
      (fun z => s4_dCoe z (Y z)) - fun z => s4_dCoe z (Z z) :=
    funext fun z => map_sub (s4_dCoe z) (Y z) (Z z)
  change s4_sphereProj x (mfderiv (𝓡 3) 𝓘(ℝ, QAmb) _ x u) = _
  rw [hfun, hsub]
  exact map_sub (s4_sphereProj x) _ _

private noncomputable def qMv (g : QSph → ℝ) (x : QSph) (u : TangentSpace (𝓡 3) x) : ℝ :=
  mvfderiv (𝓡 3) g x u

private theorem qCov_smul {g : QSph → ℝ} {Y : ∀ y : QSph, TangentSpace (𝓡 3) y} {x : QSph}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x)
    (hY : MDifferentiableAt (𝓡 3) 𝓘(ℝ, QAmb) (fun y => s4_dCoe y (Y y)) x)
    (u : TangentSpace (𝓡 3) x) :
    s4_sphereCov 3 (fun y => g y • Y y) x u =
      g x • s4_sphereCov 3 Y x u + qMv g x u • Y x := by
  have hsm := congrFun (congrArg DFunLike.coe
    (s4_hasMFDerivAt_smul hg.hasMFDerivAt hY.hasMFDerivAt).mfderiv) u
  have hfun : (fun z : QSph => s4_dCoe z (g z • Y z)) = fun z => g z • s4_dCoe z (Y z) :=
    funext fun z => map_smul (s4_dCoe z) (g z) (Y z)
  have h1 : mfderiv (𝓡 3) 𝓘(ℝ, QAmb) (fun z => s4_dCoe z (g z • Y z)) x u =
      g x • mvfderiv (𝓡 3) (fun z => s4_dCoe z (Y z)) x u + qMv g x u • s4_dCoe x (Y x) := by
    rw [hfun]; exact hsm
  change s4_sphereProj x (mfderiv (𝓡 3) 𝓘(ℝ, QAmb) (fun z => s4_dCoe z (g z • Y z)) x u) = _
  rw [h1, map_add, map_smul, map_smul, s4_sphereProj_dCoe]
  rfl

private theorem qCov_sum3 {Y : Fin 3 → ∀ y : QSph, TangentSpace (𝓡 3) y} {x : QSph}
    (hY : ∀ k, MDifferentiableAt (𝓡 3) 𝓘(ℝ, QAmb) (fun y => s4_dCoe y (Y k y)) x)
    (u : TangentSpace (𝓡 3) x) :
    s4_sphereCov 3 (fun y => ∑ k : Fin 3, Y k y) x u =
      ∑ k : Fin 3, s4_sphereCov 3 (Y k) x u := by
  have h01 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, QAmb) (fun y => s4_dCoe y (Y 0 y + Y 1 y)) x := by
    have hf : (fun y => s4_dCoe y (Y 0 y + Y 1 y)) =
        (fun y => s4_dCoe y (Y 0 y)) + fun y => s4_dCoe y (Y 1 y) :=
      funext fun y => map_add (s4_dCoe y) _ _
    rw [hf]; exact ((hY 0).hasMFDerivAt.add (hY 1).hasMFDerivAt).mdifferentiableAt
  simp only [Fin.sum_univ_three]
  rw [qCov_add h01 (hY 2) u, qCov_add (hY 0) (hY 1) u]

private theorem qCov_qE (p q : Fin 3) (x : QSph) :
    s4_sphereCov 3 (qE q) x (qE p x) = -∑ r : Fin 3, qEps p q r • qE r x := by
  have hfn : (fun z : QSph => s4_dCoe z (qE q z)) =
      (qA q) ∘ (Subtype.val : QSph → QAmb) := funext fun z => qE_dCoe q z
  have hcoe : MDifferentiableAt (𝓡 3) 𝓘(ℝ, QAmb) (Subtype.val : QSph → QAmb) x :=
    (contMDiff_coe_sphere (m := ∞) (n := 3) (E := QAmb)).contMDiffAt.mdifferentiableAt (by simp)
  have hq : MDifferentiableAt 𝓘(ℝ, QAmb) 𝓘(ℝ, QAmb) (qA q) (x : QAmb) :=
    (qA q).differentiableAt.mdifferentiableAt
  have hqa : mfderiv 𝓘(ℝ, QAmb) 𝓘(ℝ, QAmb) (qA q) (x : QAmb) = qA q := by
    rw [mfderiv_eq_fderiv]; exact (qA q).fderiv
  have hd : mfderiv (𝓡 3) 𝓘(ℝ, QAmb) (fun z : QSph => s4_dCoe z (qE q z)) x (qE p x) =
      qA q (qA p x.1) := by
    rw [hfn]
    have hc := congrFun (congrArg DFunLike.coe (mfderiv_comp x hq hcoe)) (qE p x)
    refine hc.trans ?_
    exact (congrFun (congrArg DFunLike.coe hqa) (s4_dCoe x (qE p x))).trans
      (congrArg (qA q) (qE_dCoe p x))
  change s4_sphereProj x (mfderiv (𝓡 3) 𝓘(ℝ, QAmb)
    (fun z : QSph => s4_dCoe z (qE q z)) x (qE p x)) = _
  rw [hd, qA_comp, map_sub, map_smul, s4_sphereProj_self, smul_zero, zero_sub, map_sum]
  simp only [map_smul]; rfl

private noncomputable def qD (p : Fin 3) (h : QSph → ℝ) (x : QSph) : ℝ :=
  mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (qE p x)

private theorem qD_smooth (p : Fin 3) {h : QSph → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (qD p h) :=
  (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp
    ((hh.contMDiff_tangentMap (by simp)).comp (qE_smooth p))

private theorem qD_add (p : Fin 3) {f g : QSph → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (x : QSph) :
    qD p (fun y => f y + g y) x = qD p f x + qD p g x :=
  congrFun (congrArg DFunLike.coe
    (((hf.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.add
      (hg.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv)) (qE p x)

private theorem qD_sub (p : Fin 3) {f g : QSph → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (x : QSph) :
    qD p (fun y => f y - g y) x = qD p f x - qD p g x :=
  congrFun (congrArg DFunLike.coe
    (((hf.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.sub
      (hg.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv)) (qE p x)

private theorem qD_mul (p : Fin 3) {f g : QSph → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (x : QSph) :
    qD p (fun y => f y * g y) x = f x * qD p g x + qD p f x * g x := by
  have h := congrFun (congrArg DFunLike.coe
    ((s4_hasMFDerivAt_bilin (isBoundedBilinearMap_mul (𝕜 := ℝ))
      (hf.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
      (hg.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv)) (qE p x)
  exact h

private theorem qD_const (p : Fin 3) (c : ℝ) (x : QSph) : qD p (fun _ => c) x = 0 := by
  unfold qD; rw [mfderiv_const]; rfl

private theorem qD_comm (p q : Fin 3) {g : QSph → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (x : QSph) :
    qD p (qD q g) x - qD q (qD p g) x = -2 * ∑ r : Fin 3, qEps p q r * qD r g x := by
  have htop : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hEp := ((qE_smooth p).contMDiffAt (x := x)).mdifferentiableAt htop
  have hEq := ((qE_smooth q).contMDiffAt (x := x)).mdifferentiableAt htop
  have hc := s4_second_deriv_comm (x := x) (F := ℝ) hEp hEq (hg.contMDiffAt (x := x))
  have hbr : VectorField.mlieBracket (𝓡 3) (qE p) (qE q) x =
      s4_sphereCov 3 (qE q) x (qE p x) - s4_sphereCov 3 (qE p) x (qE q x) := by
    have h := s4_second_deriv_comm (x := x) hEp hEq
      ((contMDiff_coe_sphere (m := ∞) (n := 3) (E := QAmb)).contMDiffAt (x := x))
    exact (s4_sphereProj_dCoe x _).symm.trans ((congrArg (s4_sphereProj x) h.symm).trans
      (map_sub (s4_sphereProj x) _ _))
  have hc' : qD p (qD q g) x - qD q (qD p g) x =
      qMv g x (VectorField.mlieBracket (𝓡 3) (qE p) (qE q) x) := hc
  have hm_sub : ∀ u v, qMv g x (u - v) = qMv g x u - qMv g x v :=
    fun u v => map_sub (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x) u v
  have hm_neg : ∀ u, qMv g x (-u) = -qMv g x u :=
    fun u => map_neg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x) u
  have hm_sum : ∀ f : Fin 3 → TangentSpace (𝓡 3) x,
      qMv g x (∑ r, f r) = ∑ r, qMv g x (f r) :=
    fun f => map_sum (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x) f Finset.univ
  have hm_smul : ∀ (c : ℝ) (r : Fin 3), qMv g x (c • qE r x) = c * qD r g x := fun c r =>
    (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x) c (qE r x)).trans (smul_eq_mul c (qD r g x))
  rw [hc', hbr, qCov_qE, qCov_qE, hm_sub, hm_neg, hm_neg, hm_sum, hm_sum]
  simp only [hm_smul]
  have hs2 : (∑ r : Fin 3, qEps q p r * qD r g x) = ∑ r : Fin 3, (-qEps p q r) * qD r g x :=
    Finset.sum_congr rfl fun r _ => by rw [qEps_swap p q r]
  rw [hs2]; simp only [Fin.sum_univ_three]; ring

private noncomputable def qRotAmb (p : Fin 3) (t : ℝ) : QAmb →L[ℝ] QAmb :=
  Real.cos t • ContinuousLinearMap.id ℝ QAmb + Real.sin t • qA p

private theorem qRotAmb_apply (p : Fin 3) (t : ℝ) (u : QAmb) :
    qRotAmb p t u = Real.cos t • u + Real.sin t • qA p u := rfl

private theorem qRotAmb_inner (p : Fin 3) (t : ℝ) (u v : QAmb) :
    inner ℝ (qRotAmb p t u) (qRotAmb p t v) = inner ℝ u v := by
  have hAA : inner ℝ (qA p u) (qA p v) = inner ℝ u v := by
    rw [qA_skew, qA_sq, inner_neg_right, neg_neg]
  rw [qRotAmb_apply, qRotAmb_apply]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    qA_skew p u v, hAA]
  have h1 : (Real.cos t ^ 2 + Real.sin t ^ 2) * inner ℝ u v = inner ℝ u v := by
    rw [Real.cos_sq_add_sin_sq, one_mul]
  linarith [h1]

private theorem qRotAmb_norm (p : Fin 3) (t : ℝ) (u : QAmb) : ‖qRotAmb p t u‖ = ‖u‖ := by
  have h : ‖qRotAmb p t u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, qRotAmb_inner]
  nlinarith [norm_nonneg (qRotAmb p t u), norm_nonneg u]

private theorem qRotAmb_add (p : Fin 3) (s t : ℝ) (u : QAmb) :
    qRotAmb p s (qRotAmb p t u) = qRotAmb p (s + t) u := by
  simp only [qRotAmb_apply, map_add, map_smul, qA_sq, smul_add, smul_neg, smul_smul,
    Real.cos_add, Real.sin_add]
  ext i; simp; ring

private noncomputable def qRot (p : Fin 3) (t : ℝ) (x : QSph) : QSph :=
  ⟨qRotAmb p t x.1, mem_sphere_zero_iff_norm.mpr ((qRotAmb_norm p t x.1).trans (qSph_norm x))⟩

private theorem qRot_smooth (p : Fin 3) (t : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (qRot p t) :=
  ((qRotAmb p t).contDiff.contMDiff.comp
    (contMDiff_coe_sphere (m := ∞) (n := 3) (E := QAmb))).codRestrict_sphere _

private theorem qRot_add (p : Fin 3) (s t : ℝ) (x : QSph) :
    qRot p s (qRot p t x) = qRot p (s + t) x :=
  Subtype.ext (qRotAmb_add p s t x.1)

private theorem qRot_zero (p : Fin 3) (x : QSph) : qRot p 0 x = x :=
  Subtype.ext (by simp [qRot, qRotAmb])

private noncomputable def qRotHomeo (p : Fin 3) (t : ℝ) : QSph ≃ₜ QSph where
  toFun := qRot p t
  invFun := qRot p (-t)
  left_inv x := by rw [qRot_add, neg_add_cancel, qRot_zero]
  right_inv x := by rw [qRot_add, add_neg_cancel, qRot_zero]
  continuous_toFun := (qRot_smooth p t).continuous
  continuous_invFun := (qRot_smooth p (-t)).continuous

private theorem qRot_hasDerivAt (p : Fin 3) {h : QSph → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (x : QSph) (t : ℝ) :
    HasDerivAt (fun s : ℝ => h (qRot p s x)) (qD p h (qRot p t x)) t := by
  let z := qRot p t x
  have hcurv : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun s : ℝ => qRot p s z) := by
    have hamb : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, QAmb) ∞ (fun s : ℝ => qRotAmb p s z.1) :=
      (Real.contDiff_cos.contMDiff.smul contMDiff_const).add
        (Real.contDiff_sin.contMDiff.smul contMDiff_const)
    exact hamb.codRestrict_sphere _
  have htop : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hc0 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => qRot p s z) 0 :=
    (hcurv.contMDiffAt (x := 0)).mdifferentiableAt htop
  have hdCoe : s4_dCoe (qRot p 0 z) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => qRot p s z) 0 (1 : ℝ)) =
      qA p z.1 := by
    have h1 := congrFun (congrArg DFunLike.coe (mfderiv_comp (0 : ℝ)
      (((contMDiff_coe_sphere (m := ∞) (n := 3) (E := QAmb)).contMDiffAt
        (x := qRot p 0 z)).mdifferentiableAt htop) hc0)) (1 : ℝ)
    have hd0 : HasDerivAt (fun s : ℝ => Real.cos s • z.1 + Real.sin s • qA p z.1)
        (qA p z.1) 0 := by
      have ha := ((Real.hasDerivAt_cos 0).smul_const z.1).add
        ((Real.hasDerivAt_sin 0).smul_const (qA p z.1))
      rwa [Real.cos_zero, Real.sin_zero, neg_zero, zero_smul, zero_add, one_smul] at ha
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, QAmb) ((Subtype.val : QSph → QAmb) ∘ fun s => qRot p s z)
        0 (1 : ℝ) = qA p z.1 := by
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, QAmb) (fun s : ℝ => Real.cos s • z.1 + Real.sin s • qA p z.1)
        0 (1 : ℝ) = qA p z.1
      rw [mfderiv_eq_fderiv, hd0.hasFDerivAt.fderiv]
      change (1 : ℝ) • qA p z.1 = qA p z.1
      exact one_smul ℝ _
    exact h1.symm.trans h2
  have hcomp0 : HasDerivAt (fun s : ℝ => h (qRot p s z)) (qD p h z) 0 := by
    have hh0 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (qRot p 0 z) :=
      (hh.contMDiffAt (x := qRot p 0 z)).mdifferentiableAt htop
    have hdiff : DifferentiableAt ℝ (fun s : ℝ => h (qRot p s z)) 0 :=
      ((contMDiff_iff_contDiff.mp (hh.comp hcurv)).differentiable htop).differentiableAt
    have hda : HasDerivAt (fun s : ℝ => h (qRot p s z))
        (fderiv ℝ (fun s : ℝ => h (qRot p s z)) 0 1) 0 := hdiff.hasFDerivAt.hasDerivAt
    have hmc := congrFun (congrArg DFunLike.coe (mfderiv_comp (0 : ℝ) hh0 hc0)) (1 : ℝ)
    have hval : ∀ (w : QSph), w = z → ∀ (v : TangentSpace (𝓡 3) w), s4_dCoe w v = qA p z.1 →
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h w v : ℝ) = qD p h z := by
      rintro _ rfl v hv
      rw [show v = qE p z from s4_dCoe_injective z (hv.trans (qE_dCoe p z).symm)]; rfl
    have hfeq : fderiv ℝ (fun s : ℝ => h (qRot p s z)) 0 1 = qD p h z := by
      rw [← mfderiv_eq_fderiv]
      exact hmc.trans (hval (qRot p 0 z) (qRot_zero p z) _ hdCoe)
    rwa [hfeq] at hda
  have hshift : HasDerivAt (fun s : ℝ => h (qRot p (s - t) z)) (qD p h z) t := by
    have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t
    simpa only [mul_one, Function.comp_def] using
      HasDerivAt.comp_of_eq t hcomp0 hsub (sub_self t).symm
  refine hshift.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  dsimp only [z]; rw [qRot_add, sub_add_cancel]

section WithBundle

variable [rb : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : QSph → Type _)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (TangentSpace (𝓡 3) : QSph → Type _)]

private theorem qEnd_apply_smooth (E : smoothEndSubmodule 3 QSph)
    {V : ∀ x : QSph, TangentSpace (𝓡 3) x}
    (hV : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => Bundle.TotalSpace.mk' QMod x (V x))) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => Bundle.TotalSpace.mk' QMod x (E.1 x (V x))) := by
  intro x₀
  let e := trivializationAt QMod (TangentSpace (𝓡 3)) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  rw [Bundle.contMDiffAt_section]
  have hE0 := E.2 x₀; rw [contMDiffAt_hom_bundle] at hE0
  have hV0 := (Bundle.contMDiffAt_section x₀).mp (hV.contMDiffAt (x := x₀))
  refine (hE0.2.clm_apply hV0).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
  have hv1 : (e.continuousLinearEquivAt ℝ x hx).symm (e ⟨x, V x⟩).2 = V x :=
    e.symm_apply_apply_mk hx (V x)
  change (e ⟨x, E.1 x (V x)⟩).2 =
    ContinuousLinearMap.inCoordinates QMod (TangentSpace (𝓡 3)) QMod (TangentSpace (𝓡 3))
      x₀ x x₀ x (E.1 x) (e ⟨x, V x⟩).2
  rw [ContinuousLinearMap.inCoordinates_eq hx hx]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [hv1]; rfl

private theorem qTwo_apply_smooth (F : smoothTwoFormSubmodule 3 QSph)
    {U V : ∀ x : QSph, TangentSpace (𝓡 3) x}
    (hU : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => Bundle.TotalSpace.mk' QMod x (U x)))
    (hV : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => Bundle.TotalSpace.mk' QMod x (V x))) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => Bundle.TotalSpace.mk' QMod x (F.1 x (U x) (V x))) := by
  let _ng : NormedAddCommGroup (BilinModel 3) := ContinuousLinearMap.toNormedAddCommGroup
  let _ns : NormedSpace ℝ (BilinModel 3) := ContinuousLinearMap.toNormedSpace
  intro x₀
  let e := trivializationAt QMod (TangentSpace (𝓡 3)) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  rw [Bundle.contMDiffAt_section]
  have hF0 := F.2.1 x₀; rw [contMDiffAt_hom_bundle] at hF0
  have hU0 := (Bundle.contMDiffAt_section x₀).mp (hU.contMDiffAt (x := x₀))
  have hV0 := (Bundle.contMDiffAt_section x₀).mp (hV.contMDiffAt (x := x₀))
  refine ((hF0.2.clm_apply hU0).clm_apply hV0).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
  have h1 : e.symm x (e ⟨x, U x⟩).2 = U x := e.symm_apply_apply_mk hx (U x)
  have h2 : e.symm x (e ⟨x, V x⟩).2 = V x := e.symm_apply_apply_mk hx (V x)
  change (e ⟨x, F.1 x (U x) (V x)⟩).2 =
    (ContinuousLinearMap.inCoordinates QMod (TangentSpace (𝓡 3)) (EndModel 3) (EndBundle 3 QSph)
      x₀ x x₀ x (F.1 x) (e ⟨x, U x⟩).2) (e ⟨x, V x⟩).2
  rw [inCoordinates_apply_eq₂ hx hx hx, h1, h2]
  exact (congrFun (e.coe_linearMapAt_of_mem hx : ⇑(e.linearMapAt ℝ x) = _)
    (F.1 x (U x) (V x))).symm

private theorem qEnd_apply_mdiff (E : smoothEndSubmodule 3 QSph)
    {W : ∀ x : QSph, TangentSpace (𝓡 3) x} {x₀ : QSph}
    (hW : MDifferentiableAt (𝓡 3) (𝓡 3).tangent (fun x => Bundle.TotalSpace.mk' QMod x (W x)) x₀) :
    MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun x => Bundle.TotalSpace.mk' QMod x (E.1 x (W x))) x₀ := by
  have htop : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := trivializationAt QMod (TangentSpace (𝓡 3)) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  rw [mdifferentiableAt_section]
  have hE0 := E.2 x₀; rw [contMDiffAt_hom_bundle] at hE0
  have hW0 := hW; rw [mdifferentiableAt_section] at hW0
  refine ((hE0.2.mdifferentiableAt htop).clm_apply hW0).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
  have hw1 : (e.continuousLinearEquivAt ℝ x hx).symm (e ⟨x, W x⟩).2 = W x :=
    e.symm_apply_apply_mk hx (W x)
  change (e ⟨x, E.1 x (W x)⟩).2 =
    ContinuousLinearMap.inCoordinates QMod (TangentSpace (𝓡 3)) QMod (TangentSpace (𝓡 3))
      x₀ x x₀ x (E.1 x) (e ⟨x, W x⟩).2
  rw [ContinuousLinearMap.inCoordinates_eq hx hx]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [hw1]; rfl

private theorem qRank1_mem (q i : Fin 3) :
    (fun x : QSph => (s4_sphereInnerCLM x (qE q x)).smulRight (qE i x)) ∈
      smoothEndSubmodule 3 QSph := by
  let _ng : NormedAddCommGroup (QMod →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ns : NormedSpace ℝ (QMod →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let e := trivializationAt QMod (TangentSpace (𝓡 3)) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, QMod →L[ℝ] ℝ) ∞
      (fun x : QSph => (s4_sphereInnerCLM x (qE q x)).comp (e.symmL ℝ x)) x₀ := by
    let isl : QAmb →L[ℝ] QAmb →L[ℝ] ℝ := innerSL ℝ
    have hL : ContMDiffAt (𝓡 3) 𝓘(ℝ, QMod →L[ℝ] QAmb) ∞
        (fun x : QSph => (s4_dCoe x).comp (e.symmL ℝ x)) x₀ :=
      s4_contMDiffAt_mvfderiv_triv (contMDiff_coe_sphere (m := ∞) (n := 3) (E := QAmb)) x₀
    have hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, QAmb →L[ℝ] ℝ) ∞
        (fun x : QSph => isl (qA q x.1)) x₀ :=
      (contMDiffAt_const (c := isl)).clm_apply
        (((qA q).contDiff.contMDiff.comp
          (contMDiff_coe_sphere (m := ∞) (n := 3) (E := QAmb))).contMDiffAt (x := x₀))
    refine (hf.clm_comp hL).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    ext v; simp [isl, s4_sphereInnerCLM_apply, qE_dCoe]; rfl
  have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, QMod) ∞
      (fun x : QSph => e.continuousLinearMapAt ℝ x (qE i x)) x₀ := by
    have hs := (Bundle.contMDiffAt_section x₀).mp ((qE_smooth i).contMDiffAt (x := x₀))
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
    rw [e.continuousLinearMapAt_apply ℝ, e.coe_linearMapAt_of_mem hx]
  let _ng2 : NormedAddCommGroup (QMod →L[ℝ] (QMod →L[ℝ] QMod)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ns2 : NormedSpace ℝ (QMod →L[ℝ] (QMod →L[ℝ] QMod)) :=
    ContinuousLinearMap.toNormedSpace
  let _ng3 : NormedAddCommGroup ((QMod →L[ℝ] ℝ) →L[ℝ] QMod →L[ℝ] (QMod →L[ℝ] QMod)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ns3 : NormedSpace ℝ ((QMod →L[ℝ] ℝ) →L[ℝ] QMod →L[ℝ] (QMod →L[ℝ] QMod)) :=
    ContinuousLinearMap.toNormedSpace
  let sr : (QMod →L[ℝ] ℝ) →L[ℝ] QMod →L[ℝ] (QMod →L[ℝ] QMod) :=
    ContinuousLinearMap.smulRightL ℝ QMod QMod
  have h12 : ContMDiffAt (𝓡 3) 𝓘(ℝ, QMod →L[ℝ] QMod) ∞
      (fun x : QSph => sr ((s4_sphereInnerCLM x (qE q x)).comp (e.symmL ℝ x))
        (e.continuousLinearMapAt ℝ x (qE i x))) x₀ :=
    ((contMDiffAt_const (c := sr)).clm_apply h1).clm_apply h2
  refine h12.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.inCoordinates_eq hx hx]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.smulRight_apply, map_smul]
  have hs : (e.continuousLinearEquivAt ℝ x hx).symm v = e.symmL ℝ x v :=
    (e.symmL_apply (R := ℝ) hx v).symm
  have hc : e.continuousLinearEquivAt ℝ x hx (qE i x) = e.continuousLinearMapAt ℝ x (qE i x) :=
    congrFun (e.coe_continuousLinearEquivAt_eq (R := ℝ) hx) (qE i x)
  rw [hs, hc]; rfl

private noncomputable def qWedgeCLM (p q i : Fin 3) (x : QSph) : BilinBundle 3 QSph x :=
  let φp := s4_sphereInnerCLM x (qE p x)
  let φq := s4_sphereInnerCLM x (qE q x)
  ContinuousLinearMap.smulRightL ℝ (TangentSpace (𝓡 3) x) (EndBundle 3 QSph x)
      φp (φq.smulRight (qE i x)) -
    ContinuousLinearMap.smulRightL ℝ (TangentSpace (𝓡 3) x) (EndBundle 3 QSph x)
      φq (φp.smulRight (qE i x))

private theorem qWedge_apply (p q i : Fin 3) (x : QSph) (u v : TangentSpace (𝓡 3) x) :
    qWedgeCLM p q i x u v =
      (s4_sphereInnerCLM x (qE p x) u * s4_sphereInnerCLM x (qE q x) v -
        s4_sphereInnerCLM x (qE q x) u * s4_sphereInnerCLM x (qE p x) v) • qE i x := by
  change (s4_sphereInnerCLM x (qE p x) u •
      (s4_sphereInnerCLM x (qE q x) v • qE i x)) -
    (s4_sphereInnerCLM x (qE q x) u •
      (s4_sphereInnerCLM x (qE p x) v • qE i x)) = _
  rw [smul_smul, smul_smul, sub_smul]

private theorem qWedge_mem (p q i : Fin 3) :
    qWedgeCLM p q i ∈ smoothTwoFormSubmodule 3 QSph := by
  let _ng1 : NormedAddCommGroup (QMod →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ns1 : NormedSpace ℝ (QMod →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let _ng2 : NormedAddCommGroup (BilinModel 3) := ContinuousLinearMap.toNormedAddCommGroup
  let _ns2 : NormedSpace ℝ (BilinModel 3) := ContinuousLinearMap.toNormedSpace
  refine ⟨fun x₀ => ?_, fun x u v => by
    rw [qWedge_apply, qWedge_apply, ← add_smul]
    have : s4_sphereInnerCLM x (qE p x) u * s4_sphereInnerCLM x (qE q x) v -
        s4_sphereInnerCLM x (qE q x) u * s4_sphereInnerCLM x (qE p x) v +
        (s4_sphereInnerCLM x (qE p x) v * s4_sphereInnerCLM x (qE q x) u -
          s4_sphereInnerCLM x (qE q x) v * s4_sphereInnerCLM x (qE p x) u) = 0 := by ring
    rw [this, zero_smul]⟩
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let e := trivializationAt QMod (TangentSpace (𝓡 3)) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hφ : ∀ r : Fin 3, ContMDiffAt (𝓡 3) 𝓘(ℝ, QMod →L[ℝ] ℝ) ∞
      (fun x : QSph => (s4_sphereInnerCLM x (qE r x)).comp (e.symmL ℝ x)) x₀ := fun r => by
    let isl : QAmb →L[ℝ] QAmb →L[ℝ] ℝ := innerSL ℝ
    have hL := s4_contMDiffAt_mvfderiv_triv
      (contMDiff_coe_sphere (m := ∞) (n := 3) (E := QAmb)) x₀
    have hf := (contMDiffAt_const (c := isl)).clm_apply
      (((qA r).contDiff.contMDiff.comp
        (contMDiff_coe_sphere (m := ∞) (n := 3) (E := QAmb))).contMDiffAt (x := x₀))
    refine (hf.clm_comp hL).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    ext w; simp [isl, s4_sphereInnerCLM_apply, qE_dCoe]; rfl
  have hR : ∀ r : Fin 3, ContMDiffAt (𝓡 3) 𝓘(ℝ, EndModel 3) ∞
      (fun x : QSph => ContinuousLinearMap.inCoordinates QMod (TangentSpace (𝓡 3)) QMod
        (TangentSpace (𝓡 3)) x₀ x x₀ x
        ((s4_sphereInnerCLM x (qE r x)).smulRight (qE i x))) x₀ := fun r => by
    have hr := qRank1_mem r i x₀; rw [contMDiffAt_hom_bundle] at hr; exact hr.2
  let _ng3 : NormedAddCommGroup (EndModel 3 →L[ℝ] BilinModel 3) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ns3 : NormedSpace ℝ (EndModel 3 →L[ℝ] BilinModel 3) :=
    ContinuousLinearMap.toNormedSpace
  let _ng4 : NormedAddCommGroup ((QMod →L[ℝ] ℝ) →L[ℝ] EndModel 3 →L[ℝ] BilinModel 3) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ns4 : NormedSpace ℝ ((QMod →L[ℝ] ℝ) →L[ℝ] EndModel 3 →L[ℝ] BilinModel 3) :=
    ContinuousLinearMap.toNormedSpace
  let sr : (QMod →L[ℝ] ℝ) →L[ℝ] EndModel 3 →L[ℝ] BilinModel 3 :=
    ContinuousLinearMap.smulRightL ℝ QMod (EndModel 3)
  have hterm : ∀ a b : Fin 3, ContMDiffAt (𝓡 3) 𝓘(ℝ, BilinModel 3) ∞
      (fun x : QSph => sr ((s4_sphereInnerCLM x (qE a x)).comp (e.symmL ℝ x))
        (ContinuousLinearMap.inCoordinates QMod (TangentSpace (𝓡 3)) QMod (TangentSpace (𝓡 3))
          x₀ x x₀ x ((s4_sphereInnerCLM x (qE b x)).smulRight (qE i x)))) x₀ :=
    fun a b => ((contMDiffAt_const (c := sr)).clm_apply (hφ a)).clm_apply (hR b)
  refine ((hterm p q).sub (hterm q p)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
  have hrc : ∀ (r : Fin 3) (v : QMod),
      ContinuousLinearMap.inCoordinates QMod (TangentSpace (𝓡 3)) QMod (TangentSpace (𝓡 3))
        x₀ x x₀ x ((s4_sphereInnerCLM x (qE r x)).smulRight (qE i x)) v =
      s4_sphereInnerCLM x (qE r x) (e.symm x v) • (e ⟨x, qE i x⟩).2 := fun r v => by
    rw [ContinuousLinearMap.inCoordinates_eq hx hx]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.smulRight_apply, map_smul]
    rfl
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  have hL : (ContinuousLinearMap.inCoordinates QMod (TangentSpace (𝓡 3)) (EndModel 3)
      (EndBundle 3 QSph) x₀ x x₀ x (qWedgeCLM p q i x) u) v =
      (s4_sphereInnerCLM x (qE p x) (e.symm x u) * s4_sphereInnerCLM x (qE q x) (e.symm x v) -
        s4_sphereInnerCLM x (qE q x) (e.symm x u) * s4_sphereInnerCLM x (qE p x) (e.symm x v)) •
        (e ⟨x, qE i x⟩).2 := by
    have hlin : e.linearMapAt ℝ x (qE i x) = (e ⟨x, qE i x⟩).2 :=
      congrFun (e.coe_linearMapAt_of_mem hx) (qE i x)
    rw [inCoordinates_apply_eq₂ hx hx hx, qWedge_apply, map_smul, hlin]
  have hR' : ((sr ((s4_sphereInnerCLM x (qE p x)).comp (e.symmL ℝ x))
        (ContinuousLinearMap.inCoordinates QMod (TangentSpace (𝓡 3)) QMod (TangentSpace (𝓡 3))
          x₀ x x₀ x ((s4_sphereInnerCLM x (qE q x)).smulRight (qE i x))) -
      sr ((s4_sphereInnerCLM x (qE q x)).comp (e.symmL ℝ x))
        (ContinuousLinearMap.inCoordinates QMod (TangentSpace (𝓡 3)) QMod (TangentSpace (𝓡 3))
          x₀ x x₀ x ((s4_sphereInnerCLM x (qE p x)).smulRight (qE i x)))) u) v =
      (s4_sphereInnerCLM x (qE p x) (e.symm x u) * s4_sphereInnerCLM x (qE q x) (e.symm x v) -
        s4_sphereInnerCLM x (qE q x) (e.symm x u) * s4_sphereInnerCLM x (qE p x) (e.symm x v)) •
        (e ⟨x, qE i x⟩).2 := by
    change s4_sphereInnerCLM x (qE p x) (e.symmL ℝ x u) •
        (ContinuousLinearMap.inCoordinates QMod (TangentSpace (𝓡 3)) QMod (TangentSpace (𝓡 3))
          x₀ x x₀ x ((s4_sphereInnerCLM x (qE q x)).smulRight (qE i x)) v) -
      s4_sphereInnerCLM x (qE q x) (e.symmL ℝ x u) •
        (ContinuousLinearMap.inCoordinates QMod (TangentSpace (𝓡 3)) QMod (TangentSpace (𝓡 3))
          x₀ x x₀ x ((s4_sphereInnerCLM x (qE p x)).smulRight (qE i x)) v) = _
    rw [e.symmL_apply (R := ℝ) hx, hrc q v, hrc p v,
      smul_smul, smul_smul, sub_smul]
  exact hL.trans hR'.symm

private theorem qScalar_smul_end {f : QSph → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {S : ∀ x : QSph, EndBundle 3 QSph x} (hS : S ∈ smoothEndSubmodule 3 QSph) :
    (fun x => f x • S x) ∈ smoothEndSubmodule 3 QSph := by
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have hS0 := hS x₀; rw [contMDiffAt_hom_bundle] at hS0
  have h1 := (hf.contMDiffAt (x := x₀)).smul hS0.2
  refine h1.congr_of_eventuallyEq ?_
  let e := trivializationAt QMod (TangentSpace (𝓡 3)) x₀
  filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)] with x hx
  ext v
  simp [ContinuousLinearMap.inCoordinates_eq hx hx]

private theorem qScalar_smul_two {f : QSph → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {S : ∀ x : QSph, BilinBundle 3 QSph x} (hS : S ∈ smoothTwoFormSubmodule 3 QSph) :
    (fun x => f x • S x) ∈ smoothTwoFormSubmodule 3 QSph := by
  let _ng : NormedAddCommGroup (BilinModel 3) := ContinuousLinearMap.toNormedAddCommGroup
  let _ns : NormedSpace ℝ (BilinModel 3) := ContinuousLinearMap.toNormedSpace
  refine ⟨fun x₀ => ?_, fun x u v => by
    simp only [smul_apply, ← smul_add, hS.2 x u v, smul_zero]⟩
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have hS0 := hS.1 x₀; rw [contMDiffAt_hom_bundle] at hS0
  have h1 := (hf.contMDiffAt (x := x₀)).smul hS0.2
  refine h1.congr_of_eventuallyEq ?_
  let e := trivializationAt QMod (TangentSpace (𝓡 3)) x₀
  filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)] with x hx
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  change (ContinuousLinearMap.inCoordinates QMod (TangentSpace (𝓡 3)) (EndModel 3)
      (EndBundle 3 QSph) x₀ x x₀ x (f x • S x) u) v =
    f x • (ContinuousLinearMap.inCoordinates QMod (TangentSpace (𝓡 3)) (EndModel 3)
      (EndBundle 3 QSph) x₀ x x₀ x (S x) u) v
  rw [inCoordinates_apply_eq₂ hx hx hx, inCoordinates_apply_eq₂ hx hx hx]
  exact map_smul (e.linearMapAt ℝ x) (f x) _

private noncomputable def qMkEnd (a : Fin 3 → Fin 3 → QSph → ℝ)
    (ha : ∀ i q, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (a i q)) : smoothEndSubmodule 3 QSph :=
  ⟨∑ i : Fin 3, ∑ q : Fin 3, fun x : QSph =>
      a i q x • (s4_sphereInnerCLM x (qE q x)).smulRight (qE i x),
    Submodule.sum_mem (smoothEndSubmodule 3 QSph) fun i _ =>
      Submodule.sum_mem (smoothEndSubmodule 3 QSph) fun q _ =>
        qScalar_smul_end (ha i q) (qRank1_mem q i)⟩

private noncomputable def qMkTwo (b : Fin 3 → Fin 3 → QSph → ℝ)
    (hb : ∀ i r, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (b i r)) : smoothTwoFormSubmodule 3 QSph :=
  ⟨∑ i : Fin 3,
      ((fun x => b i 2 x • qWedgeCLM 0 1 i x) + (fun x => b i 0 x • qWedgeCLM 1 2 i x) +
        (fun x => b i 1 x • qWedgeCLM 2 0 i x)),
    Submodule.sum_mem (smoothTwoFormSubmodule 3 QSph) fun i _ =>
      Submodule.add_mem _
        (Submodule.add_mem _
          (qScalar_smul_two (hb i 2) (qWedge_mem 0 1 i))
          (qScalar_smul_two (hb i 0) (qWedge_mem 1 2 i)))
        (qScalar_smul_two (hb i 1) (qWedge_mem 2 0 i))⟩

private theorem qInner_eq (hrb : rb = (s4_sphereRB 3).val) (x : QSph)
    (u v : TangentSpace (𝓡 3) x) :
    inner ℝ u v = inner ℝ (s4_dCoe x u) (s4_dCoe x v) :=
  (show inner ℝ u v = s4_sphereInnerCLM x u v by cases hrb; rfl).trans
    (s4_sphereInnerCLM_apply x u v)

private theorem qInner_clm (hrb : rb = (s4_sphereRB 3).val) (x : QSph)
    (u v : TangentSpace (𝓡 3) x) :
    s4_sphereInnerCLM x u v = inner ℝ u v := by cases hrb; rfl

private theorem qE_inner (hrb : rb = (s4_sphereRB 3).val) (p q : Fin 3) (x : QSph) :
    inner ℝ (qE p x) (qE q x) = if p = q then 1 else 0 := by
  rw [qInner_eq hrb, qE_dCoe, qE_dCoe, qA_inner, qSph_inner_self]

private theorem qE_orthonormal (hrb : rb = (s4_sphereRB 3).val) (x : QSph) :
    Orthonormal ℝ (fun p : Fin 3 => qE p x) :=
  orthonormal_iff_ite.mpr fun p q => qE_inner hrb p q x

private noncomputable def qONB (hrb : rb = (s4_sphereRB 3).val) (x : QSph) :
    OrthonormalBasis (Fin 3) ℝ (TangentSpace (𝓡 3) x) :=
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) := s1_tanFD x
  (basisOfOrthonormalOfCardEqFinrank (qE_orthonormal hrb x)
    (by rw [Fintype.card_fin, s1_tanFR])).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact qE_orthonormal hrb x)

private theorem qONB_apply (hrb : rb = (s4_sphereRB 3).val) (x : QSph) (p : Fin 3) :
    qONB hrb x p = qE p x := by
  simp [qONB]

private theorem qVec_expand (hrb : rb = (s4_sphereRB 3).val) (x : QSph)
    (v : TangentSpace (𝓡 3) x) :
    v = ∑ p : Fin 3, inner ℝ (qE p x) v • qE p x := by
  have h := ((qONB hrb x).sum_repr' v).symm
  simp_rw [qONB_apply hrb] at h
  exact h

private theorem qVec_expand_right (hrb : rb = (s4_sphereRB 3).val) (x : QSph)
    (v : TangentSpace (𝓡 3) x) :
    v = ∑ p : Fin 3, inner ℝ v (qE p x) • qE p x :=
  (qVec_expand hrb x v).trans (Finset.sum_congr rfl fun p _ => by rw [real_inner_comm])

private theorem qTrace_lin (hrb : rb = (s4_sphereRB 3).val) (x : QSph)
    (T₁ T₂ : TangentSpace (𝓡 3) x →ₗ[ℝ] TangentSpace (𝓡 3) x) :
    (∑ a, inner ℝ (T₁ (tangentONB x a)) (T₂ (tangentONB x a))) =
      ∑ p : Fin 3, ∑ i : Fin 3,
        inner ℝ (T₁ (qE p x)) (qE i x) * inner ℝ (T₂ (qE p x)) (qE i x) := by
  have _fd : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) := s1_tanFD x
  have hexp : ∀ u v : TangentSpace (𝓡 3) x,
      inner ℝ u v = ∑ i : Fin 3, inner ℝ u (qE i x) * inner ℝ v (qE i x) := fun u v => by
    refine ((qONB hrb x).sum_inner_mul_inner u v).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [qONB_apply hrb, real_inner_comm (qE i x) v]
  have hlhs : (∑ a, inner ℝ (T₁ (tangentONB x a)) (T₂ (tangentONB x a))) =
      ∑ a, ∑ i : Fin 3,
        inner ℝ (T₁ (tangentONB x a)) (qE i x) * inner ℝ (T₂ (tangentONB x a)) (qE i x) :=
    Finset.sum_congr rfl fun a _ => hexp _ _
  rw [hlhs, Finset.sum_comm]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans Finset.sum_comm
  let f₁ : TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ := (innerₛₗ ℝ (qE i x)).comp T₁
  let f₂ : TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ := (innerₛₗ ℝ (qE i x)).comp T₂
  refine (Finset.sum_congr rfl fun a _ => ?_).trans
    ((qSum_onb_eq (tangentONB x) (qONB hrb x) f₁ f₂).trans (Finset.sum_congr rfl fun p _ => ?_))
  · exact congrArg₂ (· * ·) (real_inner_comm (qE i x) _) (real_inner_comm (qE i x) _)
  · change inner ℝ (qE i x) (T₁ (qONB hrb x p)) * inner ℝ (qE i x) (T₂ (qONB hrb x p)) = _
    rw [qONB_apply hrb]
    exact congrArg₂ (· * ·) (real_inner_comm _ (qE i x)) (real_inner_comm _ (qE i x))

private theorem qTrace_bilin (hrb : rb = (s4_sphereRB 3).val) (x : QSph)
    (F₁ F₂ : BilinBundle 3 QSph x) :
    (∑ a, ∑ b, inner ℝ (F₁ (tangentONB x a) (tangentONB x b))
        (F₂ (tangentONB x a) (tangentONB x b))) =
      ∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3,
        inner ℝ (F₁ (qE p x) (qE q x)) (qE i x) *
          inner ℝ (F₂ (qE p x) (qE q x)) (qE i x) := by
  have _fd : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) := s1_tanFD x
  have step1 : ∀ a, (∑ b, inner ℝ (F₁ (tangentONB x a) (tangentONB x b))
        (F₂ (tangentONB x a) (tangentONB x b))) =
      ∑ q : Fin 3, ∑ i : Fin 3,
        inner ℝ (F₁ (tangentONB x a) (qE q x)) (qE i x) *
          inner ℝ (F₂ (tangentONB x a) (qE q x)) (qE i x) :=
    fun a => qTrace_lin hrb x (F₁ (tangentONB x a)).toLinearMap (F₂ (tangentONB x a)).toLinearMap
  simp_rw [step1]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun q _ => ?_).trans Finset.sum_comm
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans Finset.sum_comm
  let g₁ : TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ :=
    (innerₛₗ ℝ (qE i x)).comp (F₁.flip (qE q x)).toLinearMap
  let g₂ : TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ :=
    (innerₛₗ ℝ (qE i x)).comp (F₂.flip (qE q x)).toLinearMap
  refine (Finset.sum_congr rfl fun a _ => ?_).trans
    ((qSum_onb_eq (tangentONB x) (qONB hrb x) g₁ g₂).trans (Finset.sum_congr rfl fun p _ => ?_))
  · exact congrArg₂ (· * ·) (real_inner_comm (qE i x) _) (real_inner_comm (qE i x) _)
  · change inner ℝ (qE i x) (F₁ (qONB hrb x p) (qE q x)) *
      inner ℝ (qE i x) (F₂ (qONB hrb x p) (qE q x)) = _
    rw [qONB_apply hrb]
    exact congrArg₂ (· * ·) (real_inner_comm _ (qE i x)) (real_inner_comm _ (qE i x))

private theorem qRot_isometry (hrb : rb = (s4_sphereRB 3).val) (p : Fin 3) (t : ℝ) (x : QSph)
    (u v : TangentSpace (𝓡 3) x) :
    inner ℝ (mfderiv (𝓡 3) (𝓡 3) (qRot p t) x u) (mfderiv (𝓡 3) (𝓡 3) (qRot p t) x v) =
      inner ℝ u v := by
  have htop : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hd : ∀ w, s4_dCoe (qRot p t x) (mfderiv (𝓡 3) (𝓡 3) (qRot p t) x w) =
      qRotAmb p t (s4_dCoe x w) := fun w => by
    have hc1 := congrFun (congrArg DFunLike.coe (mfderiv_comp x
      (((contMDiff_coe_sphere (m := ∞) (n := 3) (E := QAmb)).contMDiffAt
        (x := qRot p t x)).mdifferentiableAt htop)
      (((qRot_smooth p t).contMDiffAt (x := x)).mdifferentiableAt htop))) w
    have hc2 := congrFun (congrArg DFunLike.coe (mfderiv_comp x
      (qRotAmb p t).differentiableAt.mdifferentiableAt
      (((contMDiff_coe_sphere (m := ∞) (n := 3) (E := QAmb)).contMDiffAt
        (x := x)).mdifferentiableAt htop))) w
    have hrot : mfderiv 𝓘(ℝ, QAmb) 𝓘(ℝ, QAmb) (qRotAmb p t) x.1 = qRotAmb p t := by
      rw [mfderiv_eq_fderiv]; exact (qRotAmb p t).fderiv
    have h12 : mfderiv (𝓡 3) 𝓘(ℝ, QAmb) ((Subtype.val : QSph → QAmb) ∘ qRot p t) x w =
        mfderiv (𝓡 3) 𝓘(ℝ, QAmb) ((qRotAmb p t) ∘ (Subtype.val : QSph → QAmb)) x w := rfl
    have hrhs : ((mfderiv 𝓘(ℝ, QAmb) 𝓘(ℝ, QAmb) (qRotAmb p t) x.1).comp (s4_dCoe x)) w =
        qRotAmb p t (s4_dCoe x w) :=
      congrFun (congrArg DFunLike.coe hrot) (s4_dCoe x w)
    exact hc1.symm.trans ((h12.trans hc2).trans hrhs)
  rw [qInner_eq hrb, qInner_eq hrb, hd, hd, qRotAmb_inner]

private theorem qRot_preserves_vol (hrb : rb = (s4_sphereRB 3).val)
    {μ : Measure QSph} (hVol : IsRiemannianVolume 3 QSph μ) (p : Fin 3) (t : ℝ) :
    Measure.map (qRot p t) μ = μ := by
  refine (exists_unique_riemannianVolume 3 QSph).unique (fun e he => ?_) hVol
  let φ := (qRotHomeo p t).toOpenPartialHomeomorph
  let e' := φ.trans e
  have hsrc : e'.source = qRot p t ⁻¹' e.source := by ext x; simp [e', φ, qRotHomeo]
  have htgt : e'.target = e.target := by ext y; simp [e', φ, qRotHomeo]
  have hsc : s1_sc 3 e' := by
    refine ⟨?_, ?_⟩
    · change ContMDiffOn (𝓡 3) (𝓡 3) ∞ (e ∘ qRot p t) e'.source
      rw [hsrc]
      exact (s1_scAt he).1.comp (qRot_smooth p t).contMDiffOn (fun _ hx => hx)
    · change ContMDiffOn (𝓡 3) (𝓡 3) ∞ (qRot p (-t) ∘ e.symm) e'.target
      rw [htgt]
      exact (qRot_smooth p (-t)).comp_contMDiffOn (s1_scAt he).2
  have hm := (qRotHomeo p t).measurableEmbedding
  have hmap : Measure.map e ((Measure.map (qRot p t) μ).restrict e.source) =
      Measure.map e' (μ.restrict e'.source) := by
    have hr : (Measure.map (qRot p t) μ).restrict e.source =
        Measure.map (qRot p t) (μ.restrict e'.source) := by
      rw [hsrc]; exact hm.restrict_map μ e.source
    have hae : AEMeasurable e (Measure.map (qRot p t) (μ.restrict e'.source)) := by
      rw [← hr]
      exact e.continuousOn.aemeasurable e.open_source.measurableSet
    rw [hr, AEMeasurable.map_map_of_aemeasurable hae
      (qRot_smooth p t).continuous.measurable.aemeasurable]
    rfl
  rw [hmap, s1_volCore.2.1 hVol hsc, htgt]
  refine withDensity_congr_ae ((ae_restrict_mem e.open_target.measurableSet).mono fun y hy => ?_)
  unfold riemannianChartDensity
  have hmat : (Matrix.of fun i j : Fin 3 =>
        inner ℝ (mfderiv (𝓡 3) (𝓡 3) e'.symm y (EuclideanSpace.single i 1))
          (mfderiv (𝓡 3) (𝓡 3) e'.symm y (EuclideanSpace.single j 1))) =
      Matrix.of fun i j : Fin 3 =>
        inner ℝ (mfderiv (𝓡 3) (𝓡 3) e.symm y (EuclideanSpace.single i 1))
          (mfderiv (𝓡 3) (𝓡 3) e.symm y (EuclideanSpace.single j 1)) := by
      ext i j
      simp only [Matrix.of_apply]
      have hde : MDifferentiableAt (𝓡 3) (𝓡 3) e.symm y :=
        ((s1_scAt he).2.contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
      have hdr : MDifferentiableAt (𝓡 3) (𝓡 3) (qRot p (-t)) (e.symm y) :=
        ((qRot_smooth p (-t)).contMDiffAt (x := e.symm y)).mdifferentiableAt (by simp)
      have hci : mfderiv (𝓡 3) (𝓡 3) (e'.symm : QMod → QSph) y (EuclideanSpace.single i 1) =
          mfderiv (𝓡 3) (𝓡 3) (qRot p (-t)) (e.symm y)
            (mfderiv (𝓡 3) (𝓡 3) e.symm y (EuclideanSpace.single i 1)) :=
        congrFun (congrArg DFunLike.coe (mfderiv_comp y hdr hde)) (EuclideanSpace.single i 1)
      have hcj : mfderiv (𝓡 3) (𝓡 3) (e'.symm : QMod → QSph) y (EuclideanSpace.single j 1) =
          mfderiv (𝓡 3) (𝓡 3) (qRot p (-t)) (e.symm y)
            (mfderiv (𝓡 3) (𝓡 3) e.symm y (EuclideanSpace.single j 1)) :=
        congrFun (congrArg DFunLike.coe (mfderiv_comp y hdr hde)) (EuclideanSpace.single j 1)
      exact (congrArg₂ (inner ℝ) hci hcj).trans (qRot_isometry hrb p (-t) (e.symm y) _ _)
  rw [hmat]

private theorem qInt_qD (hrb : rb = (s4_sphereRB 3).val)
    {μ : Measure QSph} (hVol : IsRiemannianVolume 3 QSph μ) (p : Fin 3)
    {h : QSph → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) :
    ∫ x, qD p h x ∂μ = 0 := by
  have _fin : IsFiniteMeasure μ := s1_volFin hVol
  obtain ⟨B, hB⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (qD_smooth p hh).continuous.continuousOn
  have hd : HasDerivAt (fun t : ℝ => ∫ x, h (qRot p t x) ∂μ) (∫ x, qD p h x ∂μ) 0 := by
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t x => h (qRot p t x))
      (F' := fun t x => qD p h (qRot p t x))
      (bound := fun _ => B) (x₀ := 0) (s := Metric.ball (0 : ℝ) 1)
      (Metric.ball_mem_nhds 0 zero_lt_one)
      (Filter.Eventually.of_forall fun t =>
        (hh.continuous.comp (qRot_smooth p t).continuous).aestronglyMeasurable)
      (qInt (μ := μ) (hh.continuous.comp (qRot_smooth p 0).continuous))
      ((qD_smooth p hh).continuous.comp (qRot_smooth p 0).continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x t _ => hB (qRot p t x) (Set.mem_univ _))
      (integrable_const B)
      (Filter.Eventually.of_forall fun x t _ => qRot_hasDerivAt p hh x t)
    simpa only [qRot_zero] using hmain.2
  have hconst : (fun t : ℝ => ∫ x, h (qRot p t x) ∂μ) = fun _ => ∫ x, h x ∂μ := funext fun t => by
    have hi := integral_map (qRot_smooth p t).continuous.measurable.aemeasurable
      hh.continuous.aestronglyMeasurable (μ := μ)
    rw [qRot_preserves_vol hrb hVol p t] at hi
    exact hi.symm
  rw [hconst] at hd
  exact hd.unique (hasDerivAt_const (0 : ℝ) (∫ x, h x ∂μ))

private noncomputable def qCoord (E : ∀ x : QSph, EndBundle 3 QSph x) (i q : Fin 3) (x : QSph) :
    ℝ := inner ℝ (E x (qE q x)) (qE i x)

private theorem qCoord_smooth (hrb : rb = (s4_sphereRB 3).val) (E : smoothEndSubmodule 3 QSph)
    (i q : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (qCoord E.1 i q) := by
  have happ := qEnd_apply_smooth E (qE_smooth q)
  have heq : qCoord E.1 i q = fun x : QSph =>
      inner ℝ (s4_dCoe x (E.1 x (qE q x))) (qA i x.1) :=
    funext fun x => (qInner_eq hrb x _ _).trans (by rw [qE_dCoe])
  rw [heq]
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, QAmb) ∞ (fun x : QSph => s4_dCoe x (E.1 x (qE q x))) :=
    (contMDiff_snd_tangentBundle_modelSpace QAmb 𝓘(ℝ, QAmb)).comp
      (((contMDiff_coe_sphere (m := ∞) (n := 3) (E := QAmb)).contMDiff_tangentMap
        (by simp)).comp happ)
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, QAmb) ∞ (fun x : QSph => qA i x.1) :=
    (qA i).contDiff.contMDiff.comp (contMDiff_coe_sphere (m := ∞) (n := 3) (E := QAmb))
  exact (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := QAmb)).contDiff.contMDiff.comp
    (h1.prodMk_space h2)

private theorem qMkEnd_apply (a : Fin 3 → Fin 3 → QSph → ℝ)
    (ha : ∀ i q, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (a i q)) (x : QSph) (u : TangentSpace (𝓡 3) x) :
    (qMkEnd a ha).1 x u =
      ∑ i : Fin 3, ∑ q : Fin 3, (a i q x * s4_sphereInnerCLM x (qE q x) u) • qE i x := by
  change ((∑ i : Fin 3, ∑ q : Fin 3, fun y : QSph =>
    a i q y • (s4_sphereInnerCLM y (qE q y)).smulRight (qE i y)) x) u = _
  simp only [Finset.sum_apply, ContinuousLinearMap.sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_smul, mul_comm (a _ _ x)]

private theorem qMkEnd_coord (hrb : rb = (s4_sphereRB 3).val) (a : Fin 3 → Fin 3 → QSph → ℝ)
    (ha : ∀ i q, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (a i q)) (i q : Fin 3) (x : QSph) :
    qCoord (qMkEnd a ha).1 i q x = a i q x := by
  unfold qCoord
  rw [qMkEnd_apply]
  simp [qInner_clm hrb, qE_inner hrb, sum_inner, real_inner_smul_left]

private theorem qMkTwo_apply (b : Fin 3 → Fin 3 → QSph → ℝ)
    (hb : ∀ i r, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (b i r))
    (x : QSph) (u v : TangentSpace (𝓡 3) x) :
    (qMkTwo b hb).1 x u v = ∑ i : Fin 3,
      (b i 2 x • qWedgeCLM 0 1 i x u v + b i 0 x • qWedgeCLM 1 2 i x u v +
        b i 1 x • qWedgeCLM 2 0 i x u v) := by
  change (((∑ i : Fin 3,
    ((fun y => b i 2 y • qWedgeCLM 0 1 i y) + (fun y => b i 0 y • qWedgeCLM 1 2 i y) +
      (fun y => b i 1 y • qWedgeCLM 2 0 i y))) x) u) v = _
  simp only [Finset.sum_apply, Pi.add_apply, ContinuousLinearMap.sum_apply, add_apply, smul_apply]

private theorem qMkTwo_eval (hrb : rb = (s4_sphereRB 3).val) (b : Fin 3 → Fin 3 → QSph → ℝ)
    (hb : ∀ i r, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (b i r)) (p q i : Fin 3) (x : QSph) :
    inner ℝ ((qMkTwo b hb).1 x (qE p x) (qE q x)) (qE i x) =
      ∑ r : Fin 3, qEps p q r * b i r x := by
  rw [qMkTwo_apply]
  simp only [qWedge_apply, qInner_clm hrb, qE_inner hrb, smul_smul, sum_inner, inner_add_left,
    real_inner_smul_left, Fin.sum_univ_three]
  fin_cases p <;> fin_cases q <;> fin_cases i <;> simp [qEps]

private theorem qTwoInner_mkTwo (hrb : rb = (s4_sphereRB 3).val) (μ : Measure QSph)
    (b c : Fin 3 → Fin 3 → QSph → ℝ)
    (hb : ∀ i r, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (b i r))
    (hc : ∀ i r, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (c i r)) :
    l2TwoFormInner μ (qMkTwo b hb) (qMkTwo c hc) =
      ∫ x, (∑ i : Fin 3, ∑ r : Fin 3, b i r x * c i r x) ∂μ := by
  unfold l2TwoFormInner
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [qTrace_bilin hrb x]
  simp only [qMkTwo_eval hrb, Fin.sum_univ_three, qEps]
  simp; ring

private theorem qEndCov_apply (hrb : rb = (s4_sphereRB 3).val) (E : smoothEndSubmodule 3 QSph)
    (V : ∀ x : QSph, TangentSpace (𝓡 3) x)
    (hV : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => Bundle.TotalSpace.mk' QMod x (V x)))
    (x : QSph) (u : TangentSpace (𝓡 3) x) :
    endCovDerivAt (s4_sphereCov 3) E.1 x u (V x) =
      s4_sphereCov 3 (fun y => E.1 y (V y)) x u - E.1 x (s4_sphereCov 3 V x u) := by
  unfold endCovDerivAt
  have htop : (∞ : ℕ∞ω) ≠ 0 := by simp
  let W := FiberBundle.extend (EuclideanSpace ℝ (Fin 3))
    (E := (TangentSpace (𝓡 3) : QSph → Type _)) (V x)
  have hW : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun y => Bundle.TotalSpace.mk' QMod y (W y)) x :=
    FiberBundle.mdifferentiableAt_extend (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (V x)
  have hdV := s4_mdiffAt_dCoe_apply ((hV.contMDiffAt (x := x)).mdifferentiableAt htop)
  have hdW := s4_mdiffAt_dCoe_apply hW
  have hdE : ∀ k : Fin 3,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, QAmb) (fun y => s4_dCoe y (qE k y)) x :=
    fun k => s4_mdiffAt_dCoe_apply (((qE_smooth k).contMDiffAt (x := x)).mdifferentiableAt htop)
  have hdEE : ∀ k : Fin 3,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, QAmb) (fun y => s4_dCoe y (E.1 y (qE k y))) x :=
    fun k => s4_mdiffAt_dCoe_apply
      (((qEnd_apply_smooth E (qE_smooth k)).contMDiffAt (x := x)).mdifferentiableAt htop)
  let f : Fin 3 → QSph → ℝ := fun k y => inner ℝ (qE k y) (V y - W y)
  have hfx : ∀ k, f k x = 0 := fun k => by simp [f, W]
  have hfm : ∀ k, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (f k) x := fun k => by
    have hf_eq : f k = fun y : QSph =>
        inner ℝ (qA k y.1) (s4_dCoe y (V y) - s4_dCoe y (W y)) :=
      funext fun y => (qInner_eq hrb y _ _).trans (by rw [qE_dCoe, map_sub])
    rw [hf_eq]
    have hAk : MDifferentiableAt (𝓡 3) 𝓘(ℝ, QAmb) (fun y : QSph => qA k y.1) x :=
      (((qA k).contDiff.contMDiff.comp
        (contMDiff_coe_sphere (m := ∞) (n := 3) (E := QAmb))).contMDiffAt
          (x := x)).mdifferentiableAt htop
    exact (s4_hasMFDerivAt_bilin (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := QAmb))
      hAk.hasMFDerivAt (hdV.hasMFDerivAt.sub hdW.hasMFDerivAt)).mdifferentiableAt
  have hmd_smul : ∀ (k : Fin 3) (Y : ∀ y : QSph, TangentSpace (𝓡 3) y),
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, QAmb) (fun y => s4_dCoe y (Y y)) x →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, QAmb) (fun y => s4_dCoe y (f k y • Y y)) x := fun k Y hY => by
    have heq : (fun y => s4_dCoe y (f k y • Y y)) = fun y => f k y • s4_dCoe y (Y y) :=
      funext fun y => map_smul (s4_dCoe y) _ _
    rw [heq]; exact (s4_hasMFDerivAt_smul (hfm k).hasMFDerivAt hY.hasMFDerivAt).mdifferentiableAt
  have hdec1 : (fun y => V y - W y) = fun y => ∑ k : Fin 3, f k y • qE k y :=
    funext fun y => qVec_expand hrb y (V y - W y)
  have hdec2 : (fun y => E.1 y (V y) - E.1 y (W y)) =
      fun y => ∑ k : Fin 3, f k y • E.1 y (qE k y) := funext fun y => by
    rw [← map_sub, qVec_expand hrb y (V y - W y), map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul (E.1 y) _ _
  have hc1 : s4_sphereCov 3 V x u - s4_sphereCov 3 W x u =
      ∑ k : Fin 3, qMv (f k) x u • qE k x := by
    rw [← qCov_sub hdV hdW u, hdec1, qCov_sum3 (fun k => hmd_smul k _ (hdE k)) u]
    exact Finset.sum_congr rfl fun k _ => by
      rw [qCov_smul (hfm k) (hdE k) u, hfx k, zero_smul, zero_add]
  have hdEV := s4_mdiffAt_dCoe_apply
    (((qEnd_apply_smooth E hV).contMDiffAt (x := x)).mdifferentiableAt htop)
  have hdEW := s4_mdiffAt_dCoe_apply (qEnd_apply_mdiff E hW)
  have hc2 : s4_sphereCov 3 (fun y => E.1 y (V y)) x u -
      s4_sphereCov 3 (fun y => E.1 y (W y)) x u =
      ∑ k : Fin 3, qMv (f k) x u • E.1 x (qE k x) := by
    rw [← qCov_sub hdEV hdEW u, hdec2, qCov_sum3 (fun k => hmd_smul k _ (hdEE k)) u]
    exact Finset.sum_congr rfl fun k _ => by
      rw [qCov_smul (hfm k) (hdEE k) u, hfx k, zero_smul, zero_add]
  have hlin : E.1 x (s4_sphereCov 3 V x u) - E.1 x (s4_sphereCov 3 W x u) =
      s4_sphereCov 3 (fun y => E.1 y (V y)) x u - s4_sphereCov 3 (fun y => E.1 y (W y)) x u := by
    rw [← map_sub, hc1, hc2, map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul (E.1 x) _ _
  change s4_sphereCov 3 (fun y => E.1 y (W y)) x u - E.1 x (s4_sphereCov 3 W x u) = _
  have h0 : (s4_sphereCov 3 (fun y => E.1 y (W y)) x u - E.1 x (s4_sphereCov 3 W x u)) -
      (s4_sphereCov 3 (fun y => E.1 y (V y)) x u - E.1 x (s4_sphereCov 3 V x u)) =
      (E.1 x (s4_sphereCov 3 V x u) - E.1 x (s4_sphereCov 3 W x u)) -
      (s4_sphereCov 3 (fun y => E.1 y (V y)) x u - s4_sphereCov 3 (fun y => E.1 y (W y)) x u) := by
    abel
  exact sub_eq_zero.mp (h0.trans (sub_eq_zero.mpr hlin))

private noncomputable def qNab (E : smoothEndSubmodule 3 QSph) (p q i : Fin 3) (x : QSph) : ℝ :=
  qD p (qCoord E.1 i q) x - ∑ j : Fin 3, qEps p j i * qCoord E.1 j q x +
    ∑ r : Fin 3, qEps p q r * qCoord E.1 i r x

private theorem qEndCov_frame (hrb : rb = (s4_sphereRB 3).val) (E : smoothEndSubmodule 3 QSph)
    (p q i : Fin 3) (x : QSph) :
    inner ℝ (endCovDerivAt (s4_sphereCov 3) E.1 x (qE p x) (qE q x)) (qE i x) =
      qNab E p q i x := by
  have htop : (∞ : ℕ∞ω) ≠ 0 := by simp
  rw [qEndCov_apply hrb E (qE q) (qE_smooth q) x (qE p x)]
  have hex : (fun y : QSph => E.1 y (qE q y)) =
      fun y => ∑ j : Fin 3, qCoord E.1 j q y • qE j y :=
    funext fun y => qVec_expand_right hrb y (E.1 y (qE q y))
  have hdE : ∀ j : Fin 3,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, QAmb) (fun y => s4_dCoe y (qE j y)) x :=
    fun j => s4_mdiffAt_dCoe_apply (((qE_smooth j).contMDiffAt (x := x)).mdifferentiableAt htop)
  have hcm : ∀ j : Fin 3, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (qCoord E.1 j q) x :=
    fun j => ((qCoord_smooth hrb E j q).contMDiffAt (x := x)).mdifferentiableAt htop
  have hmd : ∀ j : Fin 3, MDifferentiableAt (𝓡 3) 𝓘(ℝ, QAmb)
      (fun y => s4_dCoe y (qCoord E.1 j q y • qE j y)) x := fun j => by
    have heq : (fun y => s4_dCoe y (qCoord E.1 j q y • qE j y)) =
        fun y => qCoord E.1 j q y • s4_dCoe y (qE j y) :=
      funext fun y => map_smul (s4_dCoe y) _ _
    rw [heq]
    exact (s4_hasMFDerivAt_smul (hcm j).hasMFDerivAt (hdE j).hasMFDerivAt).mdifferentiableAt
  rw [hex, qCov_sum3 hmd (qE p x), qCov_qE p q x, map_neg, map_sum, inner_sub_left, sum_inner,
    inner_neg_left, sum_inner]
  have hs1 : (∑ j : Fin 3, inner ℝ (s4_sphereCov 3 (fun y => qCoord E.1 j q y • qE j y) x (qE p x))
        (qE i x)) =
      qD p (qCoord E.1 i q) x - ∑ j : Fin 3, qEps p j i * qCoord E.1 j q x := by
    have ht : ∀ j : Fin 3,
        inner ℝ (s4_sphereCov 3 (fun y => qCoord E.1 j q y • qE j y) x (qE p x)) (qE i x) =
          (if j = i then qD p (qCoord E.1 j q) x else 0) - qEps p j i * qCoord E.1 j q x :=
      fun j => by
        rw [qCov_smul (hcm j) (hdE j) (qE p x), qCov_qE p j x, smul_neg, inner_add_left,
          inner_neg_left, real_inner_smul_left, real_inner_smul_left, sum_inner]
        have hmv : qMv (qCoord E.1 j q) x (qE p x) = qD p (qCoord E.1 j q) x := rfl
        rw [hmv]
        simp only [real_inner_smul_left, qE_inner hrb, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        by_cases hji : j = i <;> simp [hji] <;> ring
    simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hs2 : (∑ r : Fin 3, inner ℝ (E.1 x (qEps p q r • qE r x)) (qE i x)) =
      ∑ r : Fin 3, qEps p q r * qCoord E.1 i r x :=
    Finset.sum_congr rfl fun r _ => by rw [map_smul, real_inner_smul_left]; rfl
  rw [hs1, hs2, sub_neg_eq_add]; rfl

private theorem qLinComb_smooth (c : Fin 3 → ℝ) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun y => Bundle.TotalSpace.mk' QMod y (∑ q : Fin 3, c q • qE q y)) := by
  intro y₀
  let e := trivializationAt QMod (TangentSpace (𝓡 3)) y₀
  rw [Bundle.contMDiffAt_section]
  have hs : ContMDiffAt (𝓡 3) 𝓘(ℝ, QMod) ∞
      (fun y => ∑ q : Fin 3, c q • (e ⟨y, qE q y⟩).2) y₀ :=
    ContMDiffAt.sum fun q _ =>
      (contMDiffAt_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (c := c q)).smul
        ((Bundle.contMDiffAt_section y₀).mp ((qE_smooth q).contMDiffAt (x := y₀)))
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' y₀)]
    with y hy
  have hlin : ∀ w, e.linearMapAt ℝ y w = (e ⟨y, w⟩).2 := congrFun (e.coe_linearMapAt_of_mem hy)
  change (e ⟨y, ∑ q : Fin 3, c q • qE q y⟩).2 = _
  rw [← hlin, map_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [map_smul, hlin]

private theorem qCov_linComb (c : Fin 3 → ℝ) (x : QSph) (p : Fin 3)
    (Y : Fin 3 → ∀ y : QSph, TangentSpace (𝓡 3) y)
    (hY : ∀ q, ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => Bundle.TotalSpace.mk' QMod y (Y q y))) :
    s4_sphereCov 3 (fun y => ∑ q : Fin 3, c q • Y q y) x (qE p x) =
      ∑ q : Fin 3, c q • s4_sphereCov 3 (Y q) x (qE p x) := by
  have htop : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hdY : ∀ q, MDifferentiableAt (𝓡 3) 𝓘(ℝ, QAmb) (fun y => s4_dCoe y (Y q y)) x :=
    fun q => s4_mdiffAt_dCoe_apply (((hY q).contMDiffAt (x := x)).mdifferentiableAt htop)
  have hmd : ∀ q, MDifferentiableAt (𝓡 3) 𝓘(ℝ, QAmb)
      (fun y => s4_dCoe y (c q • Y q y)) x := fun q => by
    have heq : (fun y => s4_dCoe y (c q • Y q y)) = fun y => c q • s4_dCoe y (Y q y) :=
      funext fun y => map_smul (s4_dCoe y) _ _
    rw [heq]; exact ((hdY q).hasMFDerivAt.const_smul (c q)).mdifferentiableAt
  rw [qCov_sum3 hmd (qE p x)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [qCov_smul (mdifferentiableAt_const (c := c q)) (hdY q) (qE p x)]
  have hm0 : qMv (fun _ => c q) x (qE p x) = 0 := by
    unfold qMv mvfderiv; rw [mfderiv_const]; rfl
  rw [hm0, zero_smul, add_zero]

private noncomputable def qEndCovMap (E : smoothEndSubmodule 3 QSph) (x : QSph) :
    TangentSpace (𝓡 3) x →ₗ[ℝ] TangentSpace (𝓡 3) x →ₗ[ℝ] TangentSpace (𝓡 3) x where
  toFun u :=
    { toFun := fun v => ∑ p : Fin 3, ∑ q : Fin 3,
        (inner ℝ u (qE p x) * inner ℝ v (qE q x)) •
          endCovDerivAt (s4_sphereCov 3) E.1 x (qE p x) (qE q x)
      map_add' := fun _ _ => by
        simp only [inner_add_left, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by
        simp only [real_inner_smul_left, RingHom.id_apply, Finset.smul_sum, smul_smul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          congrArg (· • _) (by ring) }
  map_add' _ _ := LinearMap.ext fun _ => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, inner_add_left, add_mul,
      add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := LinearMap.ext fun _ => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      real_inner_smul_left, Finset.smul_sum, smul_smul, mul_assoc]

private theorem qEndCov_bilin (hrb : rb = (s4_sphereRB 3).val) (E : smoothEndSubmodule 3 QSph)
    (x : QSph) :
    ∃ L : TangentSpace (𝓡 3) x →ₗ[ℝ] TangentSpace (𝓡 3) x →ₗ[ℝ] TangentSpace (𝓡 3) x,
      ∀ u v, L u v = endCovDerivAt (s4_sphereCov 3) E.1 x u v := by
  refine ⟨qEndCovMap E x, fun u v => ?_⟩
  let c : Fin 3 → ℝ := fun q => inner ℝ v (qE q x)
  have hV : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun y => Bundle.TotalSpace.mk' QMod y (∑ q : Fin 3, c q • qE q y)) := qLinComb_smooth c
  have hVx : (∑ q : Fin 3, c q • qE q x) = v := (qVec_expand_right hrb x v).symm
  have hu : u = ∑ p : Fin 3, inner ℝ u (qE p x) • qE p x := qVec_expand_right hrb x u
  have hlin_u : endCovDerivAt (s4_sphereCov 3) E.1 x u v =
      ∑ p : Fin 3, inner ℝ u (qE p x) • endCovDerivAt (s4_sphereCov 3) E.1 x (qE p x) v := by
    unfold endCovDerivAt; conv_lhs => rw [hu]
    simp only [map_sum, map_smul, Finset.sum_sub_distrib, smul_sub]
  have hlin_v : ∀ p : Fin 3, endCovDerivAt (s4_sphereCov 3) E.1 x (qE p x) v =
      ∑ q : Fin 3, c q • endCovDerivAt (s4_sphereCov 3) E.1 x (qE p x) (qE q x) := fun p => by
    have hVcov : endCovDerivAt (s4_sphereCov 3) E.1 x (qE p x) v =
        s4_sphereCov 3 (fun y => E.1 y (∑ q : Fin 3, c q • qE q y)) x (qE p x) -
          E.1 x (s4_sphereCov 3 (fun y => ∑ q : Fin 3, c q • qE q y) x (qE p x)) := by
      rw [← hVx]; exact qEndCov_apply hrb E _ hV x (qE p x)
    have hEV : (fun y => E.1 y (∑ q : Fin 3, c q • qE q y)) =
        fun y => ∑ q : Fin 3, c q • E.1 y (qE q y) :=
      funext fun y => by simp only [map_sum, map_smul]
    rw [hVcov, hEV,
      qCov_linComb c x p (fun q y => E.1 y (qE q y)) (fun q => qEnd_apply_smooth E (qE_smooth q)),
      qCov_linComb c x p qE qE_smooth, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [qEndCov_apply hrb E (qE q) (qE_smooth q) x (qE p x), map_smul, smul_sub]
  simp only [qEndCovMap, LinearMap.coe_mk, AddHom.coe_mk]
  refine (Finset.sum_congr rfl fun p _ => ?_).trans hlin_u.symm
  rw [hlin_v p, Finset.smul_sum]
  exact Finset.sum_congr rfl fun q _ => (smul_smul _ _ _).symm

private theorem qH1_eq (hrb : rb = (s4_sphereRB 3).val) (μ : Measure QSph)
    (E₁ E₂ : smoothEndSubmodule 3 QSph) :
    h1EndInner (s4_sphereCov 3) μ E₁ E₂ =
      (∫ x, (∑ q : Fin 3, ∑ i : Fin 3, qCoord E₁.1 i q x * qCoord E₂.1 i q x) ∂μ) +
      ∫ x, (∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3, qNab E₁ p q i x * qNab E₂ p q i x) ∂μ := by
  unfold h1EndInner l2EndInner
  congr 1
  · exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      qTrace_lin hrb x (E₁.1 x).toLinearMap (E₂.1 x).toLinearMap)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have _fd : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) := s1_tanFD x
    dsimp only
    obtain ⟨L₁, hL₁⟩ := qEndCov_bilin hrb E₁ x
    obtain ⟨L₂, hL₂⟩ := qEndCov_bilin hrb E₂ x
    simp_rw [← hL₁, ← hL₂]
    have hs : ∀ a, (∑ b, inner ℝ (L₁ (tangentONB x a) (tangentONB x b))
          (L₂ (tangentONB x a) (tangentONB x b))) =
        ∑ q : Fin 3, ∑ i : Fin 3,
          inner ℝ (L₁ (tangentONB x a) (qE q x)) (qE i x) *
            inner ℝ (L₂ (tangentONB x a) (qE q x)) (qE i x) :=
      fun a => qTrace_lin hrb x (L₁ (tangentONB x a)) (L₂ (tangentONB x a))
    simp_rw [hs]; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun q _ => ?_).trans Finset.sum_comm
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans Finset.sum_comm
    have h := qSum_onb_eq (tangentONB x) (qONB hrb x)
      ((innerₛₗ ℝ (qE i x)).comp (L₁.flip (qE q x)))
      ((innerₛₗ ℝ (qE i x)).comp (L₂.flip (qE q x)))
    refine (Finset.sum_congr rfl fun a _ => ?_).trans
      (h.trans (Finset.sum_congr rfl fun p _ => ?_))
    · exact congrArg₂ (· * ·) (real_inner_comm (qE i x) _) (real_inner_comm (qE i x) _)
    · change inner ℝ (qE i x) (L₁ (qONB hrb x p) (qE q x)) *
        inner ℝ (qE i x) (L₂ (qONB hrb x p) (qE q x)) = _
      rw [qONB_apply hrb, hL₁, hL₂, ← qEndCov_frame hrb, ← qEndCov_frame hrb]
      exact congrArg₂ (· * ·) (real_inner_comm _ (qE i x)) (real_inner_comm _ (qE i x))

private theorem qNab_smooth (hrb : rb = (s4_sphereRB 3).val) (E : smoothEndSubmodule 3 QSph)
    (p q i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (qNab E p q i) :=
  ((qD_smooth p (qCoord_smooth hrb E i q)).sub
    (ContMDiff.sum fun j _ => contMDiff_const.mul (qCoord_smooth hrb E j q))).add
    (ContMDiff.sum fun r _ => contMDiff_const.mul (qCoord_smooth hrb E i r))

private noncomputable def qExtCoeff (E : smoothEndSubmodule 3 QSph) (i r : Fin 3) (x : QSph) : ℝ :=
  if r = 0 then qNab E 1 2 i x - qNab E 2 1 i x
  else if r = 1 then qNab E 2 0 i x - qNab E 0 2 i x
  else qNab E 0 1 i x - qNab E 1 0 i x

private theorem qExtCoeff_smooth (hrb : rb = (s4_sphereRB 3).val) (E : smoothEndSubmodule 3 QSph)
    (i r : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (qExtCoeff E i r) := by
  fin_cases r
  · exact (qNab_smooth hrb E 1 2 i).sub (qNab_smooth hrb E 2 1 i)
  · exact (qNab_smooth hrb E 2 0 i).sub (qNab_smooth hrb E 0 2 i)
  · exact (qNab_smooth hrb E 0 1 i).sub (qNab_smooth hrb E 1 0 i)

private noncomputable def qExt (hrb : rb = (s4_sphereRB 3).val) (E : smoothEndSubmodule 3 QSph) :
    smoothTwoFormSubmodule 3 QSph :=
  qMkTwo (qExtCoeff E) (qExtCoeff_smooth hrb E)

private theorem qExt_spec (hrb : rb = (s4_sphereRB 3).val) (E : smoothEndSubmodule 3 QSph)
    (x : QSph) (u v : TangentSpace (𝓡 3) x) :
    (qExt hrb E).1 x u v = extCovDerivAt (s4_sphereCov 3) E.1 x u v := by
  obtain ⟨L, hL⟩ := qEndCov_bilin hrb E x
  have hfr : ∀ p q i : Fin 3,
      inner ℝ ((qExt hrb E).1 x (qE p x) (qE q x)) (qE i x) =
        inner ℝ (L (qE p x) (qE q x) - L (qE q x) (qE p x)) (qE i x) := fun p q i => by
    rw [qExt, qMkTwo_eval hrb, inner_sub_left, hL, hL, qEndCov_frame hrb, qEndCov_frame hrb]
    by_cases hpq : p = q
    · subst hpq; fin_cases p <;> simp [qEps]
    · fin_cases p <;> fin_cases q <;> simp_all [Fin.sum_univ_three, qEps, qExtCoeff]
  have hfrv : ∀ p q : Fin 3, (qExt hrb E).1 x (qE p x) (qE q x) =
      L (qE p x) (qE q x) - L (qE q x) (qE p x) := fun p q => by
    rw [qVec_expand_right hrb x ((qExt hrb E).1 x (qE p x) (qE q x)),
      qVec_expand_right hrb x (L (qE p x) (qE q x) - L (qE q x) (qE p x))]
    exact Finset.sum_congr rfl fun i _ => by rw [hfr p q i]
  unfold extCovDerivAt; rw [← hL, ← hL]
  conv_lhs => rw [qVec_expand hrb x u, qVec_expand hrb x v]
  conv_rhs => rw [qVec_expand hrb x u, qVec_expand hrb x v]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, smul_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, hfrv, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum, smul_smul]
  refine congrArg (_ - ·) ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [mul_comm]

private theorem qExt_bound (hrb : rb = (s4_sphereRB 3).val)
    {μ : Measure QSph} (hVol : IsRiemannianVolume 3 QSph μ) (E : smoothEndSubmodule 3 QSph) :
    l2TwoFormInner μ (qExt hrb E) (qExt hrb E) ≤
      (2 : ℝ) ^ 2 * h1EndInner (s4_sphereCov 3) μ E E := by
  have _fin : IsFiniteMeasure μ := s1_volFin hVol
  rw [qExt, qTwoInner_mkTwo hrb, qH1_eq hrb]
  have hi1 : Integrable (fun x => ∑ i : Fin 3, ∑ r : Fin 3, qExtCoeff E i r x * qExtCoeff E i r x)
      μ := qInt (continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ
        fun r _ => (qExtCoeff_smooth hrb E i r).continuous.mul
          (qExtCoeff_smooth hrb E i r).continuous)
  have hi2 : Integrable (fun x => ∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3,
      qNab E p q i x * qNab E p q i x) μ :=
    qInt (continuous_finsetSum Finset.univ fun p _ => continuous_finsetSum Finset.univ fun q _ =>
      continuous_finsetSum Finset.univ fun i _ =>
        (qNab_smooth hrb E p q i).continuous.mul (qNab_smooth hrb E p q i).continuous)
  have hnn0 : 0 ≤ ∫ x, (∑ q : Fin 3, ∑ i : Fin 3, qCoord E.1 i q x * qCoord E.1 i q x) ∂μ :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_self_nonneg _
  have hle : (∫ x, (∑ i : Fin 3, ∑ r : Fin 3, qExtCoeff E i r x * qExtCoeff E i r x) ∂μ) ≤
      ∫ x, 4 * (∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3, qNab E p q i x * qNab E p q i x) ∂μ :=
    integral_mono hi1 (hi2.const_mul 4) fun x => by
      simp only [Fin.sum_univ_three, qExtCoeff]
      have h2 : ∀ a b : ℝ, (a - b) * (a - b) ≤ 4 * (a * a + b * b) := fun a b => by
        have : 4 * (a * a + b * b) - (a - b) * (a - b) =
          (a + b) ^ 2 + 2 * a ^ 2 + 2 * b ^ 2 := by ring
        linarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
      have h0 : ∀ a : ℝ, 0 ≤ a * a := mul_self_nonneg
      simp only [Fin.isValue, ite_true,
        show ¬((1 : Fin 3) = 0) by omega, show ¬((2 : Fin 3) = 0) by omega,
        show ¬((2 : Fin 3) = 1) by omega, ite_false]
      linarith [h2 (qNab E 1 2 0 x) (qNab E 2 1 0 x), h2 (qNab E 2 0 0 x) (qNab E 0 2 0 x),
        h2 (qNab E 0 1 0 x) (qNab E 1 0 0 x), h2 (qNab E 1 2 1 x) (qNab E 2 1 1 x),
        h2 (qNab E 2 0 1 x) (qNab E 0 2 1 x), h2 (qNab E 0 1 1 x) (qNab E 1 0 1 x),
        h2 (qNab E 1 2 2 x) (qNab E 2 1 2 x), h2 (qNab E 2 0 2 x) (qNab E 0 2 2 x),
        h2 (qNab E 0 1 2 x) (qNab E 1 0 2 x),
        h0 (qNab E 0 0 0 x), h0 (qNab E 1 1 0 x), h0 (qNab E 2 2 0 x),
        h0 (qNab E 0 0 1 x), h0 (qNab E 1 1 1 x), h0 (qNab E 2 2 1 x),
        h0 (qNab E 0 0 2 x), h0 (qNab E 1 1 2 x), h0 (qNab E 2 2 2 x)]
  rw [integral_const_mul] at hle
  linarith

private noncomputable def qPsi (g : QSph → ℝ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) :
    smoothTwoFormSubmodule 3 QSph :=
  qMkTwo (fun i r x => if i = 0 then qD r g x else 0) fun i r => by
    by_cases hi : i = 0
    · simp only [hi, ite_true]; exact qD_smooth r hg
    · simp only [hi, ite_false]; exact contMDiff_const

private noncomputable def qB (E : smoothEndSubmodule 3 QSph) (x : QSph) : ℝ :=
  qNab E 2 0 2 x - qNab E 0 2 2 x - qNab E 0 1 1 x + qNab E 1 0 1 x -
    qCoord E.1 2 1 x + qCoord E.1 1 2 x

private theorem qBianchi_ibp (hrb : rb = (s4_sphereRB 3).val)
    {μ : Measure QSph} (hVol : IsRiemannianVolume 3 QSph μ)
    (E : smoothEndSubmodule 3 QSph) {g : QSph → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) :
    l2TwoFormInner μ (qExt hrb E) (qPsi g hg) = ∫ x, (-g x) * qB E x ∂μ := by
  have _fin : IsFiniteMeasure μ := s1_volFin hVol
  let a := qCoord E.1
  have ha : ∀ i q, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (a i q) := fun i q => qCoord_smooth hrb E i q
  have hDg : ∀ r, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (qD r g) := fun r => qD_smooth r hg
  let U0 : QSph → ℝ := fun x =>
    a 0 1 x * qD 2 g x - a 0 2 x * qD 1 g x - (a 2 2 x + a 1 1 x) * g x
  let U1 : QSph → ℝ := fun x => a 0 2 x * qD 0 g x - a 0 0 x * qD 2 g x + a 1 0 x * g x
  let U2 : QSph → ℝ := fun x => a 0 0 x * qD 1 g x - a 0 1 x * qD 0 g x + a 2 0 x * g x
  have hU0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U0 :=
    (((ha 0 1).mul (hDg 2)).sub ((ha 0 2).mul (hDg 1))).sub (((ha 2 2).add (ha 1 1)).mul hg)
  have hU1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U1 :=
    (((ha 0 2).mul (hDg 0)).sub ((ha 0 0).mul (hDg 2))).add ((ha 1 0).mul hg)
  have hU2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U2 :=
    (((ha 0 0).mul (hDg 1)).sub ((ha 0 1).mul (hDg 0))).add ((ha 2 0).mul hg)
  have hpt : ∀ x : QSph,
      (∑ i : Fin 3, ∑ r : Fin 3,
        qExtCoeff E i r x * (if i = 0 then qD r g x else 0)) =
      (-g x) * qB E x + (qD 0 U0 x + qD 1 U1 x + qD 2 U2 x) := fun x => by
    have d0 : qD 0 U0 x = (a 0 1 x * qD 0 (qD 2 g) x + qD 0 (a 0 1) x * qD 2 g x) -
        (a 0 2 x * qD 0 (qD 1 g) x + qD 0 (a 0 2) x * qD 1 g x) -
        ((a 2 2 x + a 1 1 x) * qD 0 g x + (qD 0 (a 2 2) x + qD 0 (a 1 1) x) * g x) := by
      have s1 := qD_sub 0 (f := fun y => a 0 1 y * qD 2 g y - a 0 2 y * qD 1 g y)
        (g := fun y => (a 2 2 y + a 1 1 y) * g y)
        (((ha 0 1).mul (hDg 2)).sub ((ha 0 2).mul (hDg 1))) (((ha 2 2).add (ha 1 1)).mul hg) x
      have s2 := qD_sub 0 (f := fun y => a 0 1 y * qD 2 g y) (g := fun y => a 0 2 y * qD 1 g y)
        ((ha 0 1).mul (hDg 2)) ((ha 0 2).mul (hDg 1)) x
      have s3 := qD_mul 0 (ha 0 1) (hDg 2) x
      have s4 := qD_mul 0 (ha 0 2) (hDg 1) x
      have s5 := qD_mul 0 (f := fun y => a 2 2 y + a 1 1 y) ((ha 2 2).add (ha 1 1)) hg x
      have s6 := qD_add 0 (ha 2 2) (ha 1 1) x
      exact s1.trans (by rw [s2, s3, s4, s5, s6])
    have d1 : qD 1 U1 x = (a 0 2 x * qD 1 (qD 0 g) x + qD 1 (a 0 2) x * qD 0 g x) -
        (a 0 0 x * qD 1 (qD 2 g) x + qD 1 (a 0 0) x * qD 2 g x) +
        (a 1 0 x * qD 1 g x + qD 1 (a 1 0) x * g x) := by
      have s1 := qD_add 1 (f := fun y => a 0 2 y * qD 0 g y - a 0 0 y * qD 2 g y)
        (g := fun y => a 1 0 y * g y)
        (((ha 0 2).mul (hDg 0)).sub ((ha 0 0).mul (hDg 2))) ((ha 1 0).mul hg) x
      have s2 := qD_sub 1 (f := fun y => a 0 2 y * qD 0 g y) (g := fun y => a 0 0 y * qD 2 g y)
        ((ha 0 2).mul (hDg 0)) ((ha 0 0).mul (hDg 2)) x
      exact s1.trans (by rw [s2, qD_mul 1 (ha 0 2) (hDg 0) x, qD_mul 1 (ha 0 0) (hDg 2) x,
        qD_mul 1 (ha 1 0) hg x])
    have d2 : qD 2 U2 x = (a 0 0 x * qD 2 (qD 1 g) x + qD 2 (a 0 0) x * qD 1 g x) -
        (a 0 1 x * qD 2 (qD 0 g) x + qD 2 (a 0 1) x * qD 0 g x) +
        (a 2 0 x * qD 2 g x + qD 2 (a 2 0) x * g x) := by
      have s1 := qD_add 2 (f := fun y => a 0 0 y * qD 1 g y - a 0 1 y * qD 0 g y)
        (g := fun y => a 2 0 y * g y)
        (((ha 0 0).mul (hDg 1)).sub ((ha 0 1).mul (hDg 0))) ((ha 2 0).mul hg) x
      have s2 := qD_sub 2 (f := fun y => a 0 0 y * qD 1 g y) (g := fun y => a 0 1 y * qD 0 g y)
        ((ha 0 0).mul (hDg 1)) ((ha 0 1).mul (hDg 0)) x
      exact s1.trans (by rw [s2, qD_mul 2 (ha 0 0) (hDg 1) x, qD_mul 2 (ha 0 1) (hDg 0) x,
        qD_mul 2 (ha 2 0) hg x])
    have c01 : qD 0 (qD 1 g) x - qD 1 (qD 0 g) x = -2 * qD 2 g x := by
      have h := qD_comm 0 1 hg x; simp [qEps] at h; linarith
    have c12 : qD 1 (qD 2 g) x - qD 2 (qD 1 g) x = -2 * qD 0 g x := by
      have h := qD_comm 1 2 hg x; simp [qEps] at h; linarith
    have c20 : qD 2 (qD 0 g) x - qD 0 (qD 2 g) x = -2 * qD 1 g x := by
      have h := qD_comm 2 0 hg x; simp [qEps] at h; linarith
    have e01 : qD 0 (qD 1 g) x = qD 1 (qD 0 g) x - 2 * qD 2 g x := by linarith
    have e12 : qD 1 (qD 2 g) x = qD 2 (qD 1 g) x - 2 * qD 0 g x := by linarith
    have e20 : qD 2 (qD 0 g) x = qD 0 (qD 2 g) x - 2 * qD 1 g x := by linarith
    rw [d0, d1, d2, e01, e12, e20]
    simp only [Fin.sum_univ_three, qExtCoeff, qB, qNab, qEps, a]
    simp; ring
  rw [qExt, qPsi, qTwoInner_mkTwo hrb]
  simp_rw [hpt]
  have hBcont : Continuous (fun x => (-g x) * qB E x) :=
    hg.continuous.neg.mul ((((((qNab_smooth hrb E 2 0 2).continuous.sub
      (qNab_smooth hrb E 0 2 2).continuous).sub (qNab_smooth hrb E 0 1 1).continuous).add
      (qNab_smooth hrb E 1 0 1).continuous).sub (ha 2 1).continuous).add (ha 1 2).continuous)
  have i0 := qInt (μ := μ) (qD_smooth 0 hU0).continuous
  have i1 := qInt (μ := μ) (qD_smooth 1 hU1).continuous
  have i2 := qInt (μ := μ) (qD_smooth 2 hU2).continuous
  have i01 : Integrable (fun x => qD 0 U0 x + qD 1 U1 x) μ := i0.add i1
  have i012 : Integrable (fun x => qD 0 U0 x + qD 1 U1 x + qD 2 U2 x) μ := i01.add i2
  rw [integral_add (f := fun x => (-g x) * qB E x)
      (g := fun x => qD 0 U0 x + qD 1 U1 x + qD 2 U2 x) (qInt hBcont) i012,
    integral_add (f := fun x => qD 0 U0 x + qD 1 U1 x) (g := qD 2 U2) i01 i2,
    integral_add (f := qD 0 U0) (g := qD 1 U1) i0 i1,
    qInt_qD hrb hVol 0 hU0, qInt_qD hrb hVol 1 hU1, qInt_qD hrb hVol 2 hU2]
  ring

private theorem qPairing_smooth_le (hrb : rb = (s4_sphereRB 3).val)
    {μ : Measure QSph} (hVol : IsRiemannianVolume 3 QSph μ)
    (E : smoothEndSubmodule 3 QSph) {g : QSph → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hg1 : ∀ x, |g x| ≤ 1) :
    |l2TwoFormInner μ (qExt hrb E) (qPsi g hg)| ≤
      Real.sqrt (6 * μ.real Set.univ) * Real.sqrt (h1EndInner (s4_sphereCov 3) μ E E) := by
  have _fin : IsFiniteMeasure μ := s1_volFin hVol
  rw [qBianchi_ibp hrb hVol E hg]
  have hBcont : Continuous (qB E) :=
    (((((qNab_smooth hrb E 2 0 2).continuous.sub (qNab_smooth hrb E 0 2 2).continuous).sub
      (qNab_smooth hrb E 0 1 1).continuous).add (qNab_smooth hrb E 1 0 1).continuous).sub
      (qCoord_smooth hrb E 2 1).continuous).add (qCoord_smooth hrb E 1 2).continuous
  have h1 : |∫ x, (-g x) * qB E x ∂μ| ≤ ∫ x, |qB E x| ∂μ :=
    abs_integral_le_integral_abs.trans (integral_mono
      (qInt (hg.continuous.neg.mul hBcont).abs) (qInt hBcont.abs) fun x => by
        rw [abs_mul, abs_neg]; exact mul_le_of_le_one_left (abs_nonneg _) (hg1 x))
  have hcs : (∫ x, |qB E x| ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, qB E x ^ 2 ∂μ := by
    have h2 : ∀ t : ℝ, 0 ≤ ∫ x, (|qB E x| - t) ^ 2 ∂μ :=
      fun _ => integral_nonneg fun _ => sq_nonneg _
    have hexp : ∀ t : ℝ, ∫ x, (|qB E x| - t) ^ 2 ∂μ =
        (∫ x, qB E x ^ 2 ∂μ) - 2 * t * (∫ x, |qB E x| ∂μ) + t ^ 2 * μ.real Set.univ := fun t => by
      have ia : Integrable (fun x => |qB E x|) μ := qInt hBcont.abs
      have isq : Integrable (fun x => qB E x ^ 2) μ := qInt (hBcont.pow 2)
      have heq : (fun x => (|qB E x| - t) ^ 2) =
          fun x => (qB E x ^ 2 - 2 * t * |qB E x|) + t ^ 2 := funext fun x => by
        rw [sub_sq, sq_abs]; ring
      rw [heq, integral_add (f := fun x => qB E x ^ 2 - 2 * t * |qB E x|) (g := fun _ => t ^ 2)
          (isq.sub (ia.const_mul (2 * t))) (integrable_const _),
        integral_sub (f := fun x => qB E x ^ 2) (g := fun x => 2 * t * |qB E x|)
          isq (ia.const_mul (2 * t)),
        integral_const_mul, integral_const, smul_eq_mul, mul_comm (μ.real Set.univ)]
    by_cases hm : μ.real Set.univ = 0
    · have hμ0 : μ = 0 := by
        rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hm
        exact Measure.measure_univ_eq_zero.mp (hm.resolve_right (measure_ne_top μ Set.univ))
      simp [hμ0]
    · have hmp : 0 < μ.real Set.univ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hm)
      have ht := h2 ((∫ x, |qB E x| ∂μ) / μ.real Set.univ)
      rw [hexp] at ht
      have hmul := mul_le_mul_of_nonneg_left ht hmp.le
      field_simp at hmul
      linarith
  have hB6 : (∫ x, qB E x ^ 2 ∂μ) ≤ 6 * h1EndInner (s4_sphereCov 3) μ E E := by
    rw [qH1_eq hrb]
    have iC : Integrable (fun x => ∑ q : Fin 3, ∑ i : Fin 3,
        qCoord E.1 i q x * qCoord E.1 i q x) μ :=
      qInt (continuous_finsetSum Finset.univ fun q _ => continuous_finsetSum Finset.univ
        fun i _ => (qCoord_smooth hrb E i q).continuous.mul (qCoord_smooth hrb E i q).continuous)
    have iN : Integrable (fun x => ∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3,
        qNab E p q i x * qNab E p q i x) μ :=
      qInt (continuous_finsetSum Finset.univ fun p _ => continuous_finsetSum Finset.univ
        fun q _ => continuous_finsetSum Finset.univ fun i _ =>
          (qNab_smooth hrb E p q i).continuous.mul (qNab_smooth hrb E p q i).continuous)
    rw [← integral_add iC iN, ← integral_const_mul]
    refine integral_mono (qInt (hBcont.pow 2)) ((iC.add iN).const_mul 6) fun x => ?_
    have h6 : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
        (a1 - a2 - a3 + a4 - a5 + a6) ^ 2 ≤
          6 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2) :=
      fun a1 a2 a3 a4 a5 a6 => by
        have hid : 6 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2) -
            (a1 - a2 - a3 + a4 - a5 + a6) ^ 2 =
          (a1 + a2) ^ 2 + (a1 + a3) ^ 2 + (a1 - a4) ^ 2 + (a1 + a5) ^ 2 + (a1 - a6) ^ 2 +
          (a2 - a3) ^ 2 + (a2 + a4) ^ 2 + (a2 - a5) ^ 2 + (a2 + a6) ^ 2 + (a3 + a4) ^ 2 +
          (a3 - a5) ^ 2 + (a3 + a6) ^ 2 + (a4 + a5) ^ 2 + (a4 - a6) ^ 2 + (a5 + a6) ^ 2 := by ring
        linarith [sq_nonneg (a1 + a2), sq_nonneg (a1 + a3), sq_nonneg (a1 - a4),
          sq_nonneg (a1 + a5), sq_nonneg (a1 - a6), sq_nonneg (a2 - a3), sq_nonneg (a2 + a4),
          sq_nonneg (a2 - a5), sq_nonneg (a2 + a6), sq_nonneg (a3 + a4), sq_nonneg (a3 - a5),
          sq_nonneg (a3 + a6), sq_nonneg (a4 + a5), sq_nonneg (a4 - a6), sq_nonneg (a5 + a6)]
    have hc0 : qCoord E.1 2 1 x ^ 2 + qCoord E.1 1 2 x ^ 2 ≤
        ∑ q : Fin 3, ∑ i : Fin 3, qCoord E.1 i q x * qCoord E.1 i q x := by
      have hterm : ∀ q : Fin 3, 0 ≤ ∑ i : Fin 3, qCoord E.1 i q x * qCoord E.1 i q x :=
        fun q => Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have h1 : qCoord E.1 2 1 x ^ 2 ≤ ∑ i : Fin 3, qCoord E.1 i 1 x * qCoord E.1 i 1 x := by
        rw [sq]; exact Finset.single_le_sum (fun i _ => mul_self_nonneg (qCoord E.1 i 1 x))
          (Finset.mem_univ 2)
      have h2 : qCoord E.1 1 2 x ^ 2 ≤ ∑ i : Fin 3, qCoord E.1 i 2 x * qCoord E.1 i 2 x := by
        rw [sq]; exact Finset.single_le_sum (fun i _ => mul_self_nonneg (qCoord E.1 i 2 x))
          (Finset.mem_univ 1)
      rw [Fin.sum_univ_three]; linarith [hterm 0]
    have hn0 : qNab E 2 0 2 x ^ 2 + qNab E 0 2 2 x ^ 2 + qNab E 0 1 1 x ^ 2 +
        qNab E 1 0 1 x ^ 2 ≤
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3, qNab E p q i x * qNab E p q i x := by
      have hsl : ∀ (p q i : Fin 3), qNab E p q i x ^ 2 ≤
          ∑ r : Fin 3, qNab E p q r x * qNab E p q r x := fun p q i => by
        rw [sq]; exact Finset.single_le_sum (fun r _ => mul_self_nonneg (qNab E p q r x))
          (Finset.mem_univ i)
      have hnn : ∀ p q : Fin 3, 0 ≤ ∑ r : Fin 3, qNab E p q r x * qNab E p q r x :=
        fun p q => Finset.sum_nonneg fun r _ => mul_self_nonneg _
      have hp0 : qNab E 0 2 2 x ^ 2 + qNab E 0 1 1 x ^ 2 ≤
          ∑ q : Fin 3, ∑ i : Fin 3, qNab E 0 q i x * qNab E 0 q i x := by
        rw [Fin.sum_univ_three]; linarith [hnn 0 0, hsl 0 1 1, hsl 0 2 2]
      have hp1 : qNab E 1 0 1 x ^ 2 ≤
          ∑ q : Fin 3, ∑ i : Fin 3, qNab E 1 q i x * qNab E 1 q i x := by
        rw [Fin.sum_univ_three]; linarith [hsl 1 0 1, hnn 1 1, hnn 1 2]
      have hp2 : qNab E 2 0 2 x ^ 2 ≤
          ∑ q : Fin 3, ∑ i : Fin 3, qNab E 2 q i x * qNab E 2 q i x := by
        rw [Fin.sum_univ_three]; linarith [hsl 2 0 2, hnn 2 1, hnn 2 2]
      rw [Fin.sum_univ_three]; linarith
    have htot : qNab E 2 0 2 x ^ 2 + qNab E 0 2 2 x ^ 2 + qNab E 0 1 1 x ^ 2 +
        qNab E 1 0 1 x ^ 2 + qCoord E.1 2 1 x ^ 2 + qCoord E.1 1 2 x ^ 2 ≤
        (∑ q : Fin 3, ∑ i : Fin 3, qCoord E.1 i q x * qCoord E.1 i q x) +
        (∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3, qNab E p q i x * qNab E p q i x) := by linarith
    exact (h6 _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left htot (by norm_num))
  have hmr : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
  have hsq : (∫ x, |qB E x| ∂μ) ^ 2 ≤
      (6 * μ.real Set.univ) * h1EndInner (s4_sphereCov 3) μ E E :=
    hcs.trans ((mul_le_mul_of_nonneg_left hB6 hmr).trans_eq (by ring))
  refine h1.trans ?_
  have hmn : 0 ≤ 6 * μ.real Set.univ := mul_nonneg (by norm_num) hmr
  rw [← Real.sqrt_mul hmn]
  exact Real.le_sqrt_of_sq_le hsq

private noncomputable def qWaveEnd (f : QSph → ℝ)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) : smoothEndSubmodule 3 QSph :=
  qMkEnd (fun i q x =>
    if i = 1 then qD q f x
    else if i = 2 ∧ q = 0 then -f x
    else if i = 0 ∧ q = 2 then f x
    else 0) fun i q => by
      fin_cases i <;> fin_cases q <;>
        first | exact qD_smooth _ hf | exact hf.neg | exact hf | exact contMDiff_const

private noncomputable def qWaveTwo (f : QSph → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    smoothTwoFormSubmodule 3 QSph :=
  qMkTwo (fun i r x =>
    if i = 0 ∧ r = 2 then f x
    else if i = 2 ∧ r = 0 then -f x
    else 0) fun i r => by
      fin_cases i <;> fin_cases r <;>
        first | exact hf | exact hf.neg | exact contMDiff_const

private theorem qExt_waveEnd (hrb : rb = (s4_sphereRB 3).val) (f : QSph → ℝ)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (x : QSph) (u v : TangentSpace (𝓡 3) x) :
    (qWaveTwo f hf).1 x u v = extCovDerivAt (s4_sphereCov 3) (qWaveEnd f hf).1 x u v := by
  rw [← qExt_spec hrb]
  have hco : ∀ i q, qCoord (qWaveEnd f hf).1 i q = fun y =>
      if i = 1 then qD q f y else if i = 2 ∧ q = 0 then -f y
      else if i = 0 ∧ q = 2 then f y else 0 :=
    fun i q => funext fun y => qMkEnd_coord hrb _ _ i q y
  have hdneg : ∀ p, qD p (fun y => -f y) x = -qD p f x := fun p => by
    have h := qD_sub p (contMDiff_const (c := (0 : ℝ))) hf x
    simp only [zero_sub, qD_const] at h
    exact h
  have c01 : qD 0 (qD 1 f) x - qD 1 (qD 0 f) x = -2 * qD 2 f x := by
    have h := qD_comm 0 1 hf x; simp [qEps] at h; linarith
  have c12 : qD 1 (qD 2 f) x - qD 2 (qD 1 f) x = -2 * qD 0 f x := by
    have h := qD_comm 1 2 hf x; simp [qEps] at h; linarith
  have c20 : qD 2 (qD 0 f) x - qD 0 (qD 2 f) x = -2 * qD 1 f x := by
    have h := qD_comm 2 0 hf x; simp [qEps] at h; linarith
  have hcoeff : ∀ i r : Fin 3, qExtCoeff (qWaveEnd f hf) i r x =
      (if i = 0 ∧ r = 2 then f x else if i = 2 ∧ r = 0 then -f x else 0) := fun i r => by
    fin_cases i <;> fin_cases r <;>
      simp [qExtCoeff, qNab, hco, Fin.sum_univ_three, qEps, qD_const, hdneg] <;> linarith
  change (qWaveTwo f hf).1 x u v = (qExt hrb (qWaveEnd f hf)).1 x u v
  rw [qWaveTwo, qExt, qMkTwo_apply, qMkTwo_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [hcoeff i 2, hcoeff i 0, hcoeff i 1]

private theorem qWave_pair (hrb : rb = (s4_sphereRB 3).val) (μ : Measure QSph)
    {f g : QSph → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) :
    l2TwoFormInner μ (qWaveTwo f hf) (qPsi g hg) = ∫ x, f x * qD 2 g x ∂μ := by
  rw [qWaveTwo, qPsi, qTwoInner_mkTwo hrb]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [Fin.sum_univ_three]

private theorem qWave_norm_le (hrb : rb = (s4_sphereRB 3).val)
    {μ : Measure QSph} (hVol : IsRiemannianVolume 3 QSph μ)
    {f : QSph → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hf1 : ∀ x, |f x| ≤ 1) :
    l2TwoFormInner μ (qWaveTwo f hf) (qWaveTwo f hf) ≤ 2 * μ.real Set.univ := by
  have _fin : IsFiniteMeasure μ := s1_volFin hVol
  rw [qWaveTwo, qTwoInner_mkTwo hrb]
  have heq : (fun x : QSph => ∑ i : Fin 3, ∑ r : Fin 3,
      (if i = 0 ∧ r = 2 then f x else if i = 2 ∧ r = 0 then -f x else 0) *
      (if i = 0 ∧ r = 2 then f x else if i = 2 ∧ r = 0 then -f x else 0)) =
      fun x => 2 * (f x ^ 2) := funext fun x => by simp [Fin.sum_univ_three]; ring
  rw [heq]
  have hle : (∫ x, 2 * (f x ^ 2) ∂μ) ≤ ∫ _ : QSph, (2 : ℝ) ∂μ :=
    integral_mono (qInt (continuous_const.mul (hf.continuous.pow 2))) (integrable_const 2)
      fun x => by
        have hsq : f x ^ 2 ≤ 1 := by
          rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg (f x)) (hf1 x)
        linarith
  rwa [integral_const, smul_eq_mul, mul_comm] at hle

private theorem qS3_h1_compl (hrb : rb = (s4_sphereRB 3).val)
    (μ : Measure QSph) (hVol : IsRiemannianVolume 3 QSph μ) :
    ∃ (H₁ : Type) (_ : NormedAddCommGroup H₁) (_ : InnerProductSpace ℝ H₁)
      (ι₁ : smoothEndSubmodule 3 QSph →ₗ[ℝ] H₁),
      IsHilbertCompletion (h1EndInner (s4_sphereCov 3) μ) ι₁ := by
  have _fin : IsFiniteMeasure μ := s1_volFin hVol
  have iC : ∀ E₁ E₂ : smoothEndSubmodule 3 QSph, Integrable
      (fun x => ∑ q : Fin 3, ∑ i : Fin 3, qCoord E₁.1 i q x * qCoord E₂.1 i q x) μ :=
    fun E₁ E₂ => qInt (continuous_finsetSum Finset.univ fun q _ =>
      continuous_finsetSum Finset.univ fun i _ =>
        (qCoord_smooth hrb E₁ i q).continuous.mul (qCoord_smooth hrb E₂ i q).continuous)
  have iN : ∀ E₁ E₂ : smoothEndSubmodule 3 QSph, Integrable
      (fun x => ∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3, qNab E₁ p q i x * qNab E₂ p q i x) μ :=
    fun E₁ E₂ => qInt (continuous_finsetSum Finset.univ fun p _ =>
      continuous_finsetSum Finset.univ fun q _ => continuous_finsetSum Finset.univ fun i _ =>
        (qNab_smooth hrb E₁ p q i).continuous.mul (qNab_smooth hrb E₂ p q i).continuous)
  have hH1_add : ∀ A B W : smoothEndSubmodule 3 QSph,
      h1EndInner (s4_sphereCov 3) μ (A + B) W =
        h1EndInner (s4_sphereCov 3) μ A W + h1EndInner (s4_sphereCov 3) μ B W := fun A B W => by
    simp only [qH1_eq hrb]
    have hc : ∀ i q x, qCoord (A + B).1 i q x = qCoord A.1 i q x + qCoord B.1 i q x :=
      fun _ _ _ => inner_add_left _ _ _
    have hn : ∀ p q i x, qNab (A + B) p q i x = qNab A p q i x + qNab B p q i x :=
      fun p q i x => by
        have hcf : qCoord (A + B).1 i q = fun y => qCoord A.1 i q y + qCoord B.1 i q y :=
          funext (hc i q)
        simp only [qNab, hcf, qD_add p (qCoord_smooth hrb A i q) (qCoord_smooth hrb B i q),
          hc, mul_add, Finset.sum_add_distrib]
        ring
    have e1 : (∫ x, (∑ q, ∑ i, qCoord (A + B).1 i q x * qCoord W.1 i q x) ∂μ) =
        (∫ x, (∑ q, ∑ i, qCoord A.1 i q x * qCoord W.1 i q x) ∂μ) +
        (∫ x, (∑ q, ∑ i, qCoord B.1 i q x * qCoord W.1 i q x) ∂μ) := by
      rw [← integral_add (iC A W) (iC B W)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
        simp only [hc, add_mul, Finset.sum_add_distrib])
    have e2 : (∫ x, (∑ p, ∑ q, ∑ i, qNab (A + B) p q i x * qNab W p q i x) ∂μ) =
        (∫ x, (∑ p, ∑ q, ∑ i, qNab A p q i x * qNab W p q i x) ∂μ) +
        (∫ x, (∑ p, ∑ q, ∑ i, qNab B p q i x * qNab W p q i x) ∂μ) := by
      rw [← integral_add (iN A W) (iN B W)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
        simp only [hn, add_mul, Finset.sum_add_distrib])
    linarith
  have hH1_smul : ∀ (c : ℝ) (A W : smoothEndSubmodule 3 QSph),
      h1EndInner (s4_sphereCov 3) μ (c • A) W = c * h1EndInner (s4_sphereCov 3) μ A W :=
    fun c A W => by
      simp only [qH1_eq hrb, mul_add, ← integral_const_mul]
      have hc : ∀ i q x, qCoord (c • A).1 i q x = c * qCoord A.1 i q x :=
        fun _ _ _ => real_inner_smul_left _ _ _
      have hn : ∀ p q i x, qNab (c • A) p q i x = c * qNab A p q i x := fun p q i x => by
        have hd : qD p (qCoord (c • A).1 i q) x = c * qD p (qCoord A.1 i q) x := by
          have hcf : qCoord (c • A).1 i q = fun y => c * qCoord A.1 i q y := funext (hc i q)
          rw [hcf, qD_mul p (contMDiff_const (c := c)) (qCoord_smooth hrb A i q), qD_const]
          ring
        simp only [qNab, hd, hc]
        have hs1 : (∑ j : Fin 3, qEps p j i * (c * qCoord A.1 j q x)) =
            ∑ j : Fin 3, c * (qEps p j i * qCoord A.1 j q x) :=
          Finset.sum_congr rfl fun _ _ => by ring
        have hs2 : (∑ r : Fin 3, qEps p q r * (c * qCoord A.1 i r x)) =
            ∑ r : Fin 3, c * (qEps p q r * qCoord A.1 i r x) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [hs1, hs2, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      congr 1
      · exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
          simp only [hc, Finset.mul_sum, mul_assoc])
      · exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
          simp only [hn, Finset.mul_sum, mul_assoc])
  obtain ⟨H₁, ngH, ipH, ι₁, hH₁⟩ := s1_hcEx (ip := h1EndInner (s4_sphereCov 3) μ)
    (fun A B => by simp only [qH1_eq hrb, mul_comm])
    (fun A => by
      rw [qH1_eq hrb]
      exact add_nonneg (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
        (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
    hH1_add hH1_smul
  exact ⟨H₁, ngH, ipH, ι₁, hH₁⟩

private theorem qTwo_entry_cont (hrb : rb = (s4_sphereRB 3).val)
    (A : smoothTwoFormSubmodule 3 QSph) (p q i : Fin 3) :
    Continuous (fun x : QSph => inner ℝ (A.1 x (qE p x) (qE q x)) (qE i x)) := by
  have happ := qTwo_apply_smooth A (qE_smooth p) (qE_smooth q)
  have heq : (fun x : QSph => inner ℝ (A.1 x (qE p x) (qE q x)) (qE i x)) =
      fun x => inner ℝ (s4_dCoe x (A.1 x (qE p x) (qE q x))) (qA i x.1) :=
    funext fun x => (qInner_eq hrb x _ _).trans (by rw [qE_dCoe])
  rw [heq]
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, QAmb) ∞ (fun x => s4_dCoe x (A.1 x (qE p x) (qE q x))) :=
    (contMDiff_snd_tangentBundle_modelSpace QAmb 𝓘(ℝ, QAmb)).comp
      (((contMDiff_coe_sphere (m := ∞) (n := 3) (E := QAmb)).contMDiff_tangentMap
        (by simp)).comp happ)
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, QAmb) ∞ (fun x : QSph => qA i x.1) :=
    (qA i).contDiff.contMDiff.comp (contMDiff_coe_sphere (m := ∞) (n := 3) (E := QAmb))
  exact ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := QAmb)).contDiff.contMDiff.comp
    (h1.prodMk_space h2)).continuous

private theorem qTwo_add (hrb : rb = (s4_sphereRB 3).val)
    {μ : Measure QSph} (hVol : IsRiemannianVolume 3 QSph μ)
    (F G H : smoothTwoFormSubmodule 3 QSph) :
    l2TwoFormInner μ (F + G) H = l2TwoFormInner μ F H + l2TwoFormInner μ G H := by
  have _fin : IsFiniteMeasure μ := s1_volFin hVol
  have iF : ∀ A : smoothTwoFormSubmodule 3 QSph, Integrable
      (fun x => (1 / 2 : ℝ) * ∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3,
        inner ℝ (A.1 x (qE p x) (qE q x)) (qE i x) *
          inner ℝ (H.1 x (qE p x) (qE q x)) (qE i x)) μ := fun A =>
    qInt (continuous_const.mul (continuous_finsetSum Finset.univ fun p _ =>
      continuous_finsetSum Finset.univ fun q _ => continuous_finsetSum Finset.univ fun i _ =>
        (qTwo_entry_cont hrb A p q i).mul (qTwo_entry_cont hrb H p q i)))
  have hrew : ∀ A : smoothTwoFormSubmodule 3 QSph,
      l2TwoFormInner μ A H = ∫ x, (1 / 2 : ℝ) * (∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3,
        inner ℝ (A.1 x (qE p x) (qE q x)) (qE i x) *
          inner ℝ (H.1 x (qE p x) (qE q x)) (qE i x)) ∂μ :=
    fun A => integral_congr_ae (Filter.Eventually.of_forall fun x =>
      congrArg ((1 / 2 : ℝ) * ·) (qTrace_bilin hrb x (A.1 x) (H.1 x)))
  have heq : (∫ x, (1 / 2 : ℝ) * (∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3,
        inner ℝ ((F + G).1 x (qE p x) (qE q x)) (qE i x) *
          inner ℝ (H.1 x (qE p x) (qE q x)) (qE i x)) ∂μ) =
      ∫ x, (((1 / 2 : ℝ) * ∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3,
        inner ℝ (F.1 x (qE p x) (qE q x)) (qE i x) *
          inner ℝ (H.1 x (qE p x) (qE q x)) (qE i x)) +
      ((1 / 2 : ℝ) * ∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3,
        inner ℝ (G.1 x (qE p x) (qE q x)) (qE i x) *
          inner ℝ (H.1 x (qE p x) (qE q x)) (qE i x))) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by
      have hpt : ∀ p q i : Fin 3,
          inner ℝ ((F + G).1 x (qE p x) (qE q x)) (qE i x) =
            inner ℝ (F.1 x (qE p x) (qE q x)) (qE i x) +
              inner ℝ (G.1 x (qE p x) (qE q x)) (qE i x) := fun p q i =>
        inner_add_left (F.1 x (qE p x) (qE q x)) (G.1 x (qE p x) (qE q x)) (qE i x)
      simp_rw [hpt, add_mul, Finset.sum_add_distrib, mul_add])
  exact (hrew (F + G)).trans (heq.trans ((integral_add (iF F) (iF G)).trans
    (congrArg₂ (· + ·) (hrew F).symm (hrew G).symm)))

private theorem qS3_l2_compl (hrb : rb = (s4_sphereRB 3).val)
    (μ : Measure QSph) (hVol : IsRiemannianVolume 3 QSph μ) :
    ∃ (L₂ : Type) (_ : NormedAddCommGroup L₂) (_ : InnerProductSpace ℝ L₂)
      (ι₂ : smoothTwoFormSubmodule 3 QSph →ₗ[ℝ] L₂),
      IsHilbertCompletion (l2TwoFormInner μ) ι₂ :=
  s1_hcEx (ip := l2TwoFormInner μ)
    (fun _ _ => integral_congr_ae (Filter.Eventually.of_forall fun _ =>
      congrArg ((1 / 2 : ℝ) * ·)
        (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => real_inner_comm _ _)))
    (fun _ => integral_nonneg fun _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => real_inner_self_nonneg))
    (qTwo_add hrb hVol)
    (fun c F H =>
      (integral_congr_ae (Filter.Eventually.of_forall fun x => by
        have hpt : ∀ a b,
            inner ℝ ((c • F).1 x (tangentONB x a) (tangentONB x b))
              (H.1 x (tangentONB x a) (tangentONB x b)) =
            c * inner ℝ (F.1 x (tangentONB x a) (tangentONB x b))
              (H.1 x (tangentONB x a) (tangentONB x b)) := fun a b =>
          real_inner_smul_left (F.1 x (tangentONB x a) (tangentONB x b))
            (H.1 x (tangentONB x a) (tangentONB x b)) c
        simp_rw [hpt, ← Finset.mul_sum]; ring)).trans
      (integral_const_mul c (fun x => (1 / 2 : ℝ) * ∑ a, ∑ b,
        inner ℝ (F.1 x (tangentONB x a) (tangentONB x b))
          (H.1 x (tangentONB x a) (tangentONB x b)))))

private noncomputable def qExtLin (hrb : rb = (s4_sphereRB 3).val) :
    smoothEndSubmodule 3 QSph →ₗ[ℝ] smoothTwoFormSubmodule 3 QSph where
  toFun := qExt hrb
  map_add' A B := Subtype.ext (funext fun x => ContinuousLinearMap.ext fun u =>
    ContinuousLinearMap.ext fun v => by
      change (qExt hrb (A + B)).1 x u v = (qExt hrb A).1 x u v + (qExt hrb B).1 x u v
      rw [qExt_spec hrb, qExt_spec hrb, qExt_spec hrb]
      have hadd : ∀ p q, endCovDerivAt (s4_sphereCov 3) (A + B).1 x p q =
          endCovDerivAt (s4_sphereCov 3) A.1 x p q +
            endCovDerivAt (s4_sphereCov 3) B.1 x p q := fun p q => by
        unfold endCovDerivAt
        have hW : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
            (fun y => Bundle.TotalSpace.mk' QMod y
              (FiberBundle.extend (EuclideanSpace ℝ (Fin 3))
                (E := (TangentSpace (𝓡 3) : QSph → Type _)) q y)) x :=
          FiberBundle.mdifferentiableAt_extend (𝓡 3) (EuclideanSpace ℝ (Fin 3)) q
        have hc := qCov_add (s4_mdiffAt_dCoe_apply (qEnd_apply_mdiff A hW))
          (s4_mdiffAt_dCoe_apply (qEnd_apply_mdiff B hW)) p
        change s4_sphereCov 3 (fun y => A.1 y _ + B.1 y _) x p - (A.1 x _ + B.1 x _) = _
        rw [hc]; abel
      unfold extCovDerivAt; rw [hadd, hadd]; abel)
  map_smul' c A := Subtype.ext (funext fun x => ContinuousLinearMap.ext fun u =>
    ContinuousLinearMap.ext fun v => by
      change (qExt hrb (c • A)).1 x u v = c • (qExt hrb A).1 x u v
      rw [qExt_spec hrb, qExt_spec hrb]
      have hsm : ∀ p q, endCovDerivAt (s4_sphereCov 3) (c • A).1 x p q =
          c • endCovDerivAt (s4_sphereCov 3) A.1 x p q := fun p q => by
        unfold endCovDerivAt
        have hW : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
            (fun y => Bundle.TotalSpace.mk' QMod y
              (FiberBundle.extend (EuclideanSpace ℝ (Fin 3))
                (E := (TangentSpace (𝓡 3) : QSph → Type _)) q y)) x :=
          FiberBundle.mdifferentiableAt_extend (𝓡 3) (EuclideanSpace ℝ (Fin 3)) q
        have hc := qCov_smul (mdifferentiableAt_const (c := c))
          (s4_mdiffAt_dCoe_apply (qEnd_apply_mdiff A hW)) p
        change s4_sphereCov 3 (fun y => c • A.1 y _) x p - c • A.1 x _ = _
        have hm0 : qMv (fun _ => c) x p = 0 := by unfold qMv mvfderiv; rw [mfderiv_const]; rfl
        rw [hc, hm0, zero_smul, add_zero, smul_sub]
      unfold extCovDerivAt; rw [hsm, hsm, smul_sub])

private theorem qS3_mk_op (hrb : rb = (s4_sphereRB 3).val)
    {μ : Measure QSph} (hVol : IsRiemannianVolume 3 QSph μ)
    {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    (ι₁ : smoothEndSubmodule 3 QSph →ₗ[ℝ] H₁)
    {L₂ : Type} [NormedAddCommGroup L₂] [InnerProductSpace ℝ L₂]
    (ι₂ : smoothTwoFormSubmodule 3 QSph →ₗ[ℝ] L₂)
    (hH₁ : IsHilbertCompletion (h1EndInner (s4_sphereCov 3) μ) ι₁)
    (hL₂ : IsHilbertCompletion (l2TwoFormInner μ) ι₂) :
    ∃ D : H₁ →L[ℝ] L₂,
      ExtendsExtCovDeriv (s4_sphereCov 3) ι₁ ι₂ D ∧
      (∀ E, D (ι₁ E) = ι₂ (qExt hrb E)) := by
  obtain ⟨D, hD0, _⟩ := s1_hilbertCompletion_extend hH₁ hL₂ (qExtLin hrb)
    (by norm_num : (0 : ℝ) ≤ 2) (qExt_bound hrb hVol)
  refine ⟨D, fun E F hEF => ?_, hD0⟩
  have heq : F = qExtLin hrb E := Subtype.ext (funext fun x => ContinuousLinearMap.ext fun u =>
    ContinuousLinearMap.ext fun v => (hEF x u v).trans (qExt_spec hrb E x u v).symm)
  rw [heq]; exact hD0 E

private theorem qS3_banach_contra (hrb : rb = (s4_sphereRB 3).val)
    {μ : Measure QSph} (hVol : IsRiemannianVolume 3 QSph μ)
    {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    (ι₁ : smoothEndSubmodule 3 QSph →ₗ[ℝ] H₁)
    {L₂ : Type} [NormedAddCommGroup L₂] [InnerProductSpace ℝ L₂]
    (ι₂ : smoothTwoFormSubmodule 3 QSph →ₗ[ℝ] L₂)
    (D : H₁ →L[ℝ] L₂)
    (hH₁ : IsHilbertCompletion (h1EndInner (s4_sphereCov 3) μ) ι₁)
    (hL₂ : IsHilbertCompletion (l2TwoFormInner μ) ι₂)
    (hD : ExtendsExtCovDeriv (s4_sphereCov 3) ι₁ ι₂ D)
    (hD0 : ∀ E, D (ι₁ E) = ι₂ (qExt hrb E)) :
    ¬ IsClosed (Set.range D) := by
  intro hcl
  have _fin : IsFiniteMeasure μ := s1_volFin hVol
  have _cH : CompleteSpace H₁ := hH₁.1
  have _cL : CompleteSpace L₂ := hL₂.1
  have _cR : CompleteSpace (LinearMap.range D.toLinearMap) := hcl.completeSpace_coe
  obtain ⟨C0, _, hopen⟩ := (D.codRestrict (LinearMap.range D.toLinearMap)
    fun u => ⟨u, rfl⟩).exists_preimage_norm_le fun ⟨_, u, hu⟩ => ⟨u, Subtype.ext hu⟩
  let C := max C0 0
  have hC : 0 ≤ C := le_max_right _ _
  have hbound : ∀ (β : H₁) (g : QSph → ℝ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g),
      (∀ x, |g x| ≤ 1) →
      |inner ℝ (D β) (ι₂ (qPsi g hg))| ≤ Real.sqrt (6 * μ.real Set.univ) * ‖β‖ := by
    intro β g hg hg1
    let K := Real.sqrt (6 * μ.real Set.univ)
    have hclosed : IsClosed {u : H₁ | |inner ℝ (D u) (ι₂ (qPsi g hg))| ≤ K * ‖u‖} :=
      isClosed_le ((continuous_id.inner continuous_const).comp D.continuous).abs
        (continuous_const.mul continuous_norm)
    refine hclosed.closure_subset_iff.mpr ?_ (hH₁.2.1 β)
    rintro _ ⟨E, rfl⟩
    have hip : inner ℝ (D (ι₁ E)) (ι₂ (qPsi g hg)) = l2TwoFormInner μ (qExt hrb E) (qPsi g hg) :=
      (congrArg (fun z => inner ℝ z (ι₂ (qPsi g hg))) (hD0 E)).trans
        (hL₂.2.2 (qExt hrb E) (qPsi g hg))
    have hnorm : Real.sqrt (h1EndInner (s4_sphereCov 3) μ E E) = ‖ι₁ E‖ := by
      rw [← hH₁.2.2 E E, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    change |inner ℝ (D (ι₁ E)) (ι₂ (qPsi g hg))| ≤ K * ‖ι₁ E‖
    rw [hip, ← hnorm]
    exact qPairing_smooth_le hrb hVol E hg hg1
  have hstep : ∀ (f g : QSph → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
      (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g),
      (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
      ∫ x, f x * qD 2 g x ∂μ ≤
        Real.sqrt (6 * μ.real Set.univ) * C * Real.sqrt (2 * μ.real Set.univ) := by
    intro f g hf hg hf1 hg1
    have hmem : D (ι₁ (qWaveEnd f hf)) = ι₂ (qWaveTwo f hf) :=
      hD (qWaveEnd f hf) (qWaveTwo f hf) (qExt_waveEnd hrb f hf)
    obtain ⟨β, hβ, hβn⟩ := hopen ⟨ι₂ (qWaveTwo f hf), ι₁ (qWaveEnd f hf), hmem⟩
    have hβeq : D β = ι₂ (qWaveTwo f hf) := congrArg Subtype.val hβ
    have hwn : ‖ι₂ (qWaveTwo f hf)‖ ≤ Real.sqrt (2 * μ.real Set.univ) :=
      Real.le_sqrt_of_sq_le (by
        rw [← real_inner_self_eq_norm_sq, hL₂.2.2 (qWaveTwo f hf) (qWaveTwo f hf)]
        exact qWave_norm_le hrb hVol hf hf1)
    have hβle : ‖β‖ ≤ C * Real.sqrt (2 * μ.real Set.univ) :=
      hβn.trans (mul_le_mul (le_max_left _ _) hwn (norm_nonneg (ι₂ (qWaveTwo f hf))) hC)
    have hpeq : inner ℝ (D β) (ι₂ (qPsi g hg)) = ∫ x, f x * qD 2 g x ∂μ :=
      (congrArg (fun z => inner ℝ z (ι₂ (qPsi g hg))) hβeq).trans
        ((hL₂.2.2 (qWaveTwo f hf) (qPsi g hg)).trans (qWave_pair hrb μ hf hg))
    have hp : ∫ x, f x * qD 2 g x ∂μ ≤ Real.sqrt (6 * μ.real Set.univ) * ‖β‖ := by
      rw [← hpeq]; exact (le_abs_self _).trans (hbound β g hg hg1)
    exact hp.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hβle (Real.sqrt_nonneg _))
  have hcoord : ∀ i : Fin 4, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x : QSph => (x : QAmb) i) :=
    fun i => (EuclideanSpace.proj i).contDiff.contMDiff.comp
      (contMDiff_coe_sphere (m := ∞) (n := 3) (E := QAmb))
  have hcoord_le : ∀ (i : Fin 4) (x : QSph), |(x : QAmb) i| ≤ 1 := fun i x => by
    simpa only [Real.norm_eq_abs, qSph_norm x] using PiLp.norm_apply_le (x : QAmb) i
  have hD2_x0 : ∀ x : QSph, qD 2 (fun y : QSph => (y : QAmb) 0) x = -(x : QAmb) 3 := fun x => by
    let p0 : QAmb →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hc := congrFun (congrArg DFunLike.coe (mfderiv_comp x
      p0.differentiableAt.mdifferentiableAt
      (((contMDiff_coe_sphere (m := ∞) (n := 3) (E := QAmb)).contMDiffAt
        (x := x)).mdifferentiableAt (by simp)))) (qE 2 x)
    have hp0 : mfderiv 𝓘(ℝ, QAmb) 𝓘(ℝ, ℝ) p0 x.1 = p0 := by
      rw [mfderiv_eq_fderiv]; exact p0.fderiv
    change mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (p0 ∘ (Subtype.val : QSph → QAmb)) x (qE 2 x) = _
    refine hc.trans ?_
    change (mfderiv 𝓘(ℝ, QAmb) 𝓘(ℝ, ℝ) p0 x.1) (s4_dCoe x (qE 2 x)) = _
    rw [hp0, qE_dCoe]
    change (qARaw 2 x.1) 0 = -(x : QAmb) 3
    simp [qARaw]
  let M : ℝ := 2 * (Real.sqrt (6 * μ.real Set.univ) * C * Real.sqrt (2 * μ.real Set.univ))
  have hall_m : ∀ m : ℕ, (m : ℝ) * ∫ x : QSph, (x : QAmb) 3 ^ 2 ∂μ ≤ M := fun m => by
    let θ : QSph → ℝ := fun x => (m : ℝ) * (x : QAmb) 0
    have hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ := contMDiff_const.mul (hcoord 0)
    let g1 : QSph → ℝ := fun x => Real.sin (θ x)
    let f1 : QSph → ℝ := fun x => -Real.cos (θ x) * (x : QAmb) 3
    let g2 : QSph → ℝ := fun x => -Real.cos (θ x)
    let f2 : QSph → ℝ := fun x => -Real.sin (θ x) * (x : QAmb) 3
    have hg1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g1 := Real.contDiff_sin.contMDiff.comp hθ
    have hf1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f1 :=
      (Real.contDiff_cos.contMDiff.comp hθ).neg.mul (hcoord 3)
    have hg2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g2 := (Real.contDiff_cos.contMDiff.comp hθ).neg
    have hf2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f2 :=
      (Real.contDiff_sin.contMDiff.comp hθ).neg.mul (hcoord 3)
    have hDθ : ∀ x, qD 2 θ x = -(m : ℝ) * (x : QAmb) 3 := fun x => by
      have hm := qD_mul 2 (contMDiff_const (c := (m : ℝ))) (hcoord 0) x
      change qD 2 θ x = _ at hm
      rw [hm, qD_const, hD2_x0 x]; ring
    have hchain : ∀ (φ : ℝ → ℝ) (φ' : ℝ) (x : QSph), HasDerivAt φ φ' (θ x) →
        qD 2 (φ ∘ θ) x = φ' * qD 2 θ x := fun φ φ' x hφ => by
      have hc := congrFun (congrArg DFunLike.coe (mfderiv_comp x
        hφ.differentiableAt.mdifferentiableAt
        ((hθ.contMDiffAt (x := x)).mdifferentiableAt (by simp)))) (qE 2 x)
      refine hc.trans ?_
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (θ x) (qD 2 θ x) = _
      rw [mfderiv_eq_fderiv, hφ.hasFDerivAt.fderiv]
      change qD 2 θ x • φ' = _
      rw [smul_eq_mul, mul_comm]
    have hDg1 : ∀ x, qD 2 g1 x = (m : ℝ) * f1 x := fun x =>
      (hchain Real.sin (Real.cos (θ x)) x (Real.hasDerivAt_sin (θ x))).trans
        (by rw [hDθ x]; simp only [f1]; ring)
    have hDg2 : ∀ x, qD 2 g2 x = (m : ℝ) * f2 x := fun x => by
      have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Real.cos ∘ θ) := Real.contDiff_cos.contMDiff.comp hθ
      have hsub := qD_sub 2 (contMDiff_const (c := (0 : ℝ))) hc x
      have hg2eq : (fun y => (0 : ℝ) - (Real.cos ∘ θ) y) = g2 := funext fun y => zero_sub _
      rw [hg2eq, qD_const, zero_sub] at hsub
      rw [hsub, hchain Real.cos (-Real.sin (θ x)) x (Real.hasDerivAt_cos (θ x)), hDθ x]
      simp only [f2]; ring
    have s1 := hstep f1 g1 hf1 hg1
      (fun x => by
        rw [abs_mul, abs_neg]
        exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (hcoord_le 3 x))
      (fun x => Real.abs_sin_le_one _)
    have s2 := hstep f2 g2 hf2 hg2
      (fun x => by
        rw [abs_mul, abs_neg]
        exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (hcoord_le 3 x))
      (fun x => by rw [abs_neg]; exact Real.abs_cos_le_one _)
    have hsum : (∫ x, f1 x * qD 2 g1 x ∂μ) + (∫ x, f2 x * qD 2 g2 x ∂μ) =
        (m : ℝ) * ∫ x : QSph, (x : QAmb) 3 ^ 2 ∂μ := by
      have i1 : Integrable (fun x => f1 x * qD 2 g1 x) μ :=
        qInt (hf1.continuous.mul (qD_smooth 2 hg1).continuous)
      have i2 : Integrable (fun x => f2 x * qD 2 g2 x) μ :=
        qInt (hf2.continuous.mul (qD_smooth 2 hg2).continuous)
      rw [← integral_add (f := fun x => f1 x * qD 2 g1 x) (g := fun x => f2 x * qD 2 g2 x) i1 i2,
        ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hDg1 x, hDg2 x, f1, f2]
      calc (-Real.cos (θ x) * (x : QAmb) 3) * ((m : ℝ) * (-Real.cos (θ x) * (x : QAmb) 3)) +
            (-Real.sin (θ x) * (x : QAmb) 3) * ((m : ℝ) * (-Real.sin (θ x) * (x : QAmb) 3))
          = (m : ℝ) * (Real.cos (θ x) ^ 2 + Real.sin (θ x) ^ 2) * (x : QAmb) 3 ^ 2 := by ring
        _ = (m : ℝ) * (x : QAmb) 3 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    dsimp only [M]; linarith
  have hIpos : 0 < ∫ x : QSph, (x : QAmb) 3 ^ 2 ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) (fun h0 => ?_)
    let x3 : QSph := ⟨EuclideanSpace.single 3 1, by simp⟩
    have hz := s1_volZ hVol ((hcoord 3).continuous.pow 2) (fun _ => sq_nonneg _) h0.symm x3
    simp [x3] at hz
  let m0 : ℕ := Nat.floor (M / ∫ x : QSph, (x : QAmb) 3 ^ 2 ∂μ) + 1
  have hgt : M / ∫ x : QSph, (x : QAmb) 3 ^ 2 ∂μ < (m0 : ℝ) := by
    simpa only [m0, Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one (M / ∫ x : QSph, (x : QAmb) 3 ^ 2 ∂μ)
  linarith [(div_lt_iff₀ hIpos).mp hgt, hall_m m0]

private theorem qS3_not_closed (hrb : rb = (s4_sphereRB 3).val)
    (μ : Measure QSph) (hVol : IsRiemannianVolume 3 QSph μ) :
    ∃ (H₁ : Type) (_ : NormedAddCommGroup H₁) (_ : InnerProductSpace ℝ H₁)
      (ι₁ : smoothEndSubmodule 3 QSph →ₗ[ℝ] H₁)
      (L₂ : Type) (_ : NormedAddCommGroup L₂) (_ : InnerProductSpace ℝ L₂)
      (ι₂ : smoothTwoFormSubmodule 3 QSph →ₗ[ℝ] L₂)
      (D : H₁ →L[ℝ] L₂),
      IsHilbertCompletion (h1EndInner (s4_sphereCov 3) μ) ι₁ ∧
      IsHilbertCompletion (l2TwoFormInner μ) ι₂ ∧
      ExtendsExtCovDeriv (s4_sphereCov 3) ι₁ ι₂ D ∧
      ¬ IsClosed (Set.range D) := by
  obtain ⟨H₁, ngH, ipH, ι₁, hH₁⟩ := qS3_h1_compl hrb μ hVol
  obtain ⟨L₂, ngL, ipL, ι₂, hL₂⟩ := qS3_l2_compl hrb μ hVol
  obtain ⟨D, hD, hD0⟩ :=
    @qS3_mk_op _ _ _ hrb μ hVol H₁ ngH ipH ι₁ L₂ ngL ipL ι₂ hH₁ hL₂
  exact ⟨H₁, ngH, ipH, ι₁, L₂, ngL, ipL, ι₂, D, hH₁, hL₂, hD,
    @qS3_banach_contra _ _ _ hrb μ hVol H₁ ngH ipH ι₁ L₂ ngL ipL ι₂ D hH₁ hL₂ hD hD0⟩

end WithBundle

end WithS3Metric

theorem not_forall_closedRange_extCovDerivH1 :
    ¬ (∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      [MeasurableSpace M] [BorelSpace M]
      [Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
      [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _)]
      [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _)]
      (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _)) [cov.ContMDiffCovariantDerivative ∞]
      (μ : MeasureTheory.Measure M),
      cov.IsMetricCompatible → cov.torsion = 0 → IsRiemannianVolume n M μ →
      ∀ (H₁ : Type) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
        (ι₁ : smoothEndSubmodule n M →ₗ[ℝ] H₁)
        (L₂ : Type) [NormedAddCommGroup L₂] [InnerProductSpace ℝ L₂]
        (ι₂ : smoothTwoFormSubmodule n M →ₗ[ℝ] L₂)
        (D : H₁ →L[ℝ] L₂),
        IsHilbertCompletion (h1EndInner cov μ) ι₁ →
        IsHilbertCompletion (l2TwoFormInner μ) ι₂ →
        ExtendsExtCovDeriv cov ι₁ ι₂ D →
        IsClosed (Set.range D)) := by
  intro hall
  let fn : Fact (Module.finrank ℝ QAmb = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let rb := (s4_sphereRB 3).val
  let hsrb := @s4_sphereIsSmoothRB 3 rb rfl
  let hc1rb := @s4_sphereIsC1RB 3 rb rfl
  let hscov := @s4_sphereCov_smooth 3 rb
  obtain ⟨μ, hVol, _⟩ :=
    @exists_unique_riemannianVolume 3 QSph _ _ _ _ _ _ _ _ rb hsrb
  obtain ⟨H₁, ngH, ipH, ι₁, L₂, ngL, ipL, ι₂, D, hH₁, hL₂, hD, hnc⟩ :=
    @qS3_not_closed fn rb hsrb rfl μ hVol
  exact hnc (@hall 3 QSph _ _ _ _ _ _ _ _ rb hsrb hc1rb (s4_sphereCov 3) hscov μ
    (@s4_sphereCov_metric 3 rb hc1rb rfl) (s4_sphereCov_torsion 3) hVol
    H₁ ngH ipH ι₁ L₂ ngL ipL ι₂ D hH₁ hL₂ hD)

end QuatS3

end Mathoverflow423095

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423095.main) :=
  Mathoverflow423095.not_forall_closedRange_extCovDerivH1
