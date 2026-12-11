import OMAStatements.S_mo_281853
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Algebra.Unitization
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
Proof of MO 281853 (Can we "Curve" a manifold, as much as possible?).

Given any smooth embedding `f : M → ℝ^m`, we lift it via the quadratic Veronese-type embedding
`liftMap m : ℝ^m → ℝ^{m+m}`, `a ↦ (a, a ⊙ a)` (where `(a ⊙ a)_i = a_i^2`).
- `liftMap m` has continuous linear left inverse `projL m`, so `g := liftMap m ∘ f` is a smooth
  embedding into `ℝ^{m+m}`.
- In any chart `e` around `x₀ ∈ M`, the Gauss map `P(y) = gaussMap g (e⁻¹ y)` equals the explicit
  projection formula `J (J* J)⁻¹ J*` for `J(y) = fderiv ℝ (g ∘ e⁻¹) y`, proving `gaussMap g` is
  `C^∞`.
- Applying `Q(a, b) := b - 2 h₀(y₀) ⊙ a` to `P(y)(J(y) u) = J(y) u` and differentiating at `y₀`
  in direction `u` gives `Q((dP_{y₀} u)(J(y₀) u)) = 2 (dh₀_{y₀} u) ⊙ (dh₀_{y₀} u)`, so
  `dP_{y₀} u = 0` forces `(dh₀_{y₀} u)_i^2 = 0` for all `i`, hence `dh₀_{y₀} u = 0` and `u = 0`.
-/

open scoped Manifold ContDiff Topology

namespace OMA_P281853

open OMA.S_mo_281853 Filter

private def projLFun (m : ℕ) (z : Euc (m + m)) : Euc m :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm (fun i => z (Fin.castAdd m i))

private lemma projLFun_add (m : ℕ) (x y : Euc (m + m)) :
    projLFun m (x + y) = projLFun m x + projLFun m y := by
  ext i; simp [projLFun]

private lemma projLFun_smul (m : ℕ) (c : ℝ) (x : Euc (m + m)) :
    projLFun m (c • x) = c • projLFun m x := by
  ext i; simp [projLFun]

private noncomputable def projL (m : ℕ) : Euc (m + m) →L[ℝ] Euc m :=
  LinearMap.toContinuousLinearMap
    ⟨⟨projLFun m, projLFun_add m⟩, projLFun_smul m⟩

private def projRFun (m : ℕ) (z : Euc (m + m)) : Euc m :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm (fun i => z (Fin.natAdd m i))

private lemma projRFun_add (m : ℕ) (x y : Euc (m + m)) :
    projRFun m (x + y) = projRFun m x + projRFun m y := by
  ext i; simp [projRFun]

private lemma projRFun_smul (m : ℕ) (c : ℝ) (x : Euc (m + m)) :
    projRFun m (c • x) = c • projRFun m x := by
  ext i; simp [projRFun]

private noncomputable def projR (m : ℕ) : Euc (m + m) →L[ℝ] Euc m :=
  LinearMap.toContinuousLinearMap
    ⟨⟨projRFun m, projRFun_add m⟩, projRFun_smul m⟩

private def inlLFun (m : ℕ) (a : Euc m) : Euc (m + m) :=
  (WithLp.equiv 2 (Fin (m + m) → ℝ)).symm
    (fun j => if h : (j : ℕ) < m then a ⟨j, h⟩ else 0)

private lemma inlLFun_add (m : ℕ) (x y : Euc m) :
    inlLFun m (x + y) = inlLFun m x + inlLFun m y := by
  ext j; by_cases h : (j : ℕ) < m <;> simp [inlLFun, h]

private lemma inlLFun_smul (m : ℕ) (c : ℝ) (x : Euc m) :
    inlLFun m (c • x) = c • inlLFun m x := by
  ext j; by_cases h : (j : ℕ) < m <;> simp [inlLFun, h]

private noncomputable def inlL (m : ℕ) : Euc m →L[ℝ] Euc (m + m) :=
  LinearMap.toContinuousLinearMap
    ⟨⟨inlLFun m, inlLFun_add m⟩, inlLFun_smul m⟩

private def inrLFun (m : ℕ) (a : Euc m) : Euc (m + m) :=
  (WithLp.equiv 2 (Fin (m + m) → ℝ)).symm
    (fun j => if h : m ≤ (j : ℕ) then a ⟨(j : ℕ) - m, Nat.sub_lt_left_of_lt_add h j.isLt⟩ else 0)

private lemma inrLFun_add (m : ℕ) (x y : Euc m) :
    inrLFun m (x + y) = inrLFun m x + inrLFun m y := by
  ext j; by_cases h : m ≤ (j : ℕ) <;> simp [inrLFun, h]

private lemma inrLFun_smul (m : ℕ) (c : ℝ) (x : Euc m) :
    inrLFun m (c • x) = c • inrLFun m x := by
  ext j; by_cases h : m ≤ (j : ℕ) <;> simp [inrLFun, h]

private noncomputable def inrL (m : ℕ) : Euc m →L[ℝ] Euc (m + m) :=
  LinearMap.toContinuousLinearMap
    ⟨⟨inrLFun m, inrLFun_add m⟩, inrLFun_smul m⟩

private def hadamardFun (m : ℕ) (a b : Euc m) : Euc m :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm (fun i => a i * b i)

private lemma hadamardFun_add_right (m : ℕ) (a x y : Euc m) :
    hadamardFun m a (x + y) = hadamardFun m a x + hadamardFun m a y := by
  ext i; simp [hadamardFun, mul_add]

private lemma hadamardFun_smul_right (m : ℕ) (a : Euc m) (c : ℝ) (x : Euc m) :
    hadamardFun m a (c • x) = c • hadamardFun m a x := by
  ext i; simp [hadamardFun, mul_left_comm]

private noncomputable def hadamardRight (m : ℕ) (a : Euc m) : Euc m →L[ℝ] Euc m :=
  LinearMap.toContinuousLinearMap
    ⟨⟨hadamardFun m a, hadamardFun_add_right m a⟩, hadamardFun_smul_right m a⟩

private lemma hadamardRight_add (m : ℕ) (x y : Euc m) :
    hadamardRight m (x + y) = hadamardRight m x + hadamardRight m y := by
  ext b i; simp [hadamardRight, hadamardFun, add_mul]

private lemma hadamardRight_smul (m : ℕ) (c : ℝ) (x : Euc m) :
    hadamardRight m (c • x) = c • hadamardRight m x := by
  ext b i; simp [hadamardRight, hadamardFun, mul_assoc]

private noncomputable def hadamardL (m : ℕ) : Euc m →L[ℝ] Euc m →L[ℝ] Euc m :=
  LinearMap.toContinuousLinearMap
    ⟨⟨hadamardRight m, hadamardRight_add m⟩, hadamardRight_smul m⟩

private noncomputable def liftMap (m : ℕ) (a : Euc m) : Euc (m + m) :=
  inlL m a + inrL m (hadamardL m a a)

@[simp] private lemma projL_inlL (m : ℕ) (a : Euc m) : projL m (inlL m a) = a := by
  ext i; simp [projL, projLFun, inlL, inlLFun]

@[simp] private lemma projL_inrL (m : ℕ) (a : Euc m) : projL m (inrL m a) = 0 := by
  ext i; simp [projL, projLFun, inrL, inrLFun, Nat.not_le_of_lt i.isLt]

@[simp] private lemma projR_inlL (m : ℕ) (a : Euc m) : projR m (inlL m a) = 0 := by
  ext i; simp [projR, projRFun, inlL, inlLFun]

@[simp] private lemma projR_inrL (m : ℕ) (a : Euc m) : projR m (inrL m a) = a := by
  ext i; simp [projR, projRFun, inrL, inrLFun]

@[simp] private lemma projL_liftMap (m : ℕ) (a : Euc m) : projL m (liftMap m a) = a := by
  simp [liftMap]

private lemma hadamardL_apply (m : ℕ) (a b : Euc m) (i : Fin m) :
    hadamardL m a b i = a i * b i := by
  simp [hadamardL, hadamardRight, hadamardFun]

private lemma contDiff_liftMap (m : ℕ) : ContDiff ℝ ∞ (liftMap m) := by
  unfold liftMap
  have h1 : ContDiff ℝ ∞ (fun a : Euc m => inlL m a) := (inlL m).contDiff
  have h2 : ContDiff ℝ ∞ (fun a : Euc m => hadamardL m a a) :=
    (hadamardL m).contDiff.clm_apply contDiff_id
  exact h1.add ((inrL m).contDiff.comp h2)

private lemma isEmbedding_liftMap (m : ℕ) : Topology.IsEmbedding (liftMap m) := by
  have hli : Function.LeftInverse (projL m) (liftMap m) := projL_liftMap m
  exact hli.isEmbedding (projL m).continuous (contDiff_liftMap m).continuous

private lemma hasFDerivAt_hadamard_diag (m : ℕ) (a : Euc m) :
    HasFDerivAt (fun x : Euc m => hadamardL m x x) ((2 : ℝ) • hadamardL m a) a := by
  have h := (hadamardL m).hasFDerivAt.clm_apply (hasFDerivAt_id a)
  have hEq : (hadamardL m a) + ((hadamardL m).flip a) = (2 : ℝ) • hadamardL m a := by
    ext v i
    simp [hadamardL_apply, two_mul, mul_comm]
  simpa [hEq] using h

private lemma hasFDerivAt_liftMap (m : ℕ) (a : Euc m) :
    HasFDerivAt (liftMap m) (inlL m + (inrL m).comp ((2 : ℝ) • hadamardL m a)) a := by
  unfold liftMap
  exact (inlL m).hasFDerivAt.add ((inrL m).hasFDerivAt.comp a (hasFDerivAt_hadamard_diag m a))

private noncomputable def projFormula {k n : ℕ} (J : Euc k →L[ℝ] Euc n) : Euc n →L[ℝ] Euc n :=
  J.comp ((Ring.inverse (J.adjoint.comp J)).comp J.adjoint)

private lemma gram_isUnit_of_injective {k n : ℕ} {J : Euc k →L[ℝ] Euc n}
    (hJ : Function.Injective J) : IsUnit (J.adjoint.comp J) := by
  have hinj : Function.Injective (J.adjoint.comp J) := by
    intro v w hvw
    have hsub : (J.adjoint.comp J) (v - w) = 0 := by simp [map_sub, hvw]
    have hinner : @inner ℝ (Euc k) _ (J.adjoint (J (v - w))) (v - w) = 0 := by
      simpa using congrArg (fun z => @inner ℝ (Euc k) _ z (v - w)) hsub
    rw [ContinuousLinearMap.adjoint_inner_left] at hinner
    have hzero : J (v - w) = 0 := inner_self_eq_zero.mp hinner
    have : v - w = 0 := hJ (by simpa using hzero)
    exact sub_eq_zero.mp this
  have hbij : Function.Bijective (J.adjoint.comp J).toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : Euc k ≃L[ℝ] Euc k :=
    (LinearEquiv.ofBijective (J.adjoint.comp J).toLinearMap hbij).toContinuousLinearEquiv
  refine ⟨⟨J.adjoint.comp J, e.symm.toContinuousLinearMap, ?_, ?_⟩, rfl⟩
  · exact ContinuousLinearMap.ext fun v => e.apply_symm_apply v
  · exact ContinuousLinearMap.ext fun v => e.symm_apply_apply v

private lemma starProjection_eq_zero_of_mem_orthogonal {n : ℕ} (U : Submodule ℝ (Euc n))
    {v : Euc n} (hv : v ∈ Uᗮ) : U.starProjection v = 0 := by
  have hmem : U.starProjection v ∈ U := Submodule.starProjection_apply_mem U v
  have h1 : @inner ℝ (Euc n) _ (U.starProjection v) v = 0 :=
    (Submodule.mem_orthogonal U v).mp hv (U.starProjection v) hmem
  have h2 : @inner ℝ (Euc n) _ (U.starProjection v) (v - U.starProjection v) = 0 :=
    (Submodule.mem_orthogonal U _).mp (Submodule.sub_starProjection_mem_orthogonal v) _ hmem
  rw [inner_sub_right, h1, zero_sub, neg_eq_zero] at h2
  exact inner_self_eq_zero.mp h2

private lemma projFormula_eq_starProjection {k n : ℕ} {J : Euc k →L[ℝ] Euc n}
    (hJ : Function.Injective J) :
    projFormula J = (LinearMap.range J.toLinearMap).starProjection := by
  obtain ⟨u, hu⟩ := gram_isUnit_of_injective hJ
  have hmul : (J.adjoint.comp J).comp (Ring.inverse (J.adjoint.comp J)) =
      ContinuousLinearMap.id ℝ (Euc k) := by
    rw [← hu, Ring.inverse_unit]
    exact u.mul_inv
  refine ContinuousLinearMap.ext fun w => ?_
  set p := projFormula J w
  have hp_mem : p ∈ LinearMap.range J.toLinearMap :=
    ⟨(Ring.inverse (J.adjoint.comp J)) (J.adjoint w), rfl⟩
  have hw_orth : w - p ∈ (LinearMap.range J.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    change @inner ℝ (Euc n) _ (J v) (w - p) = 0
    rw [← ContinuousLinearMap.adjoint_inner_right]
    have : J.adjoint (w - p) = 0 := by
      rw [map_sub]
      change J.adjoint w - ((J.adjoint.comp J).comp (Ring.inverse (J.adjoint.comp J)))
        (J.adjoint w) = 0
      rw [hmul]
      simp
    rw [this, inner_zero_right]
  have hsp : (LinearMap.range J.toLinearMap).starProjection w =
      (LinearMap.range J.toLinearMap).starProjection p +
        (LinearMap.range J.toLinearMap).starProjection (w - p) := by
    rw [← map_add, add_sub_cancel]
  rw [hsp, Submodule.starProjection_eq_self_iff.mpr hp_mem,
    starProjection_eq_zero_of_mem_orthogonal _ hw_orth, add_zero]

private lemma contDiffAt_projFormula {k n : ℕ} {J₀ : Euc k →L[ℝ] Euc n}
    (hJ₀ : Function.Injective J₀) :
    ContDiffAt ℝ ∞ (projFormula (k := k) (n := n)) J₀ := by
  let L : (Euc k →L[ℝ] Euc n) →L[ℝ] (Euc n →L[ℝ] Euc k) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hadj : ContDiff ℝ ∞ (fun J : Euc k →L[ℝ] Euc n => J.adjoint) := L.contDiff
  have hgram : ContDiff ℝ ∞ (fun J : Euc k →L[ℝ] Euc n => J.adjoint.comp J) :=
    hadj.clm_comp contDiff_id
  obtain ⟨u, hu⟩ := gram_isUnit_of_injective hJ₀
  have hinv_u : ContDiffAt ℝ ∞ (Ring.inverse : (Euc k →L[ℝ] Euc k) → (Euc k →L[ℝ] Euc k))
      (J₀.adjoint.comp J₀) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have hinv : ContDiffAt ℝ ∞ (fun J : Euc k →L[ℝ] Euc n => Ring.inverse (J.adjoint.comp J)) J₀ :=
    ContDiffAt.comp (g := Ring.inverse) (f := fun J : Euc k →L[ℝ] Euc n => J.adjoint.comp J)
      J₀ hinv_u hgram.contDiffAt
  have hmid : ContDiffAt ℝ ∞
      (fun J : Euc k →L[ℝ] Euc n => (Ring.inverse (J.adjoint.comp J)).comp J.adjoint) J₀ :=
    hinv.clm_comp hadj.contDiffAt
  exact contDiffAt_id.clm_comp hmid

private lemma mfderiv_to_normed_apply {k : ℕ} {M : Type} {F : Type*}
    [TopologicalSpace M] [ChartedSpace (Euc k) M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : M → F} {x : M}
    (hmd : MDifferentiableAt 𝓘(ℝ, Euc k) 𝓘(ℝ, F) g x)
    (v : Euc k) :
    (mfderiv 𝓘(ℝ, Euc k) 𝓘(ℝ, F) g x v : F) =
      fderiv ℝ (g ∘ (chartAt (Euc k) x).symm) (chartAt (Euc k) x x) v := by
  have h : mfderiv 𝓘(ℝ, Euc k) 𝓘(ℝ, F) g x =
      fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, Euc k) 𝓘(ℝ, F) x g)
        (Set.range 𝓘(ℝ, Euc k)) (extChartAt 𝓘(ℝ, Euc k) x x) := by
    unfold mfderiv
    exact if_pos hmd
  have hv : ((mfderiv 𝓘(ℝ, Euc k) 𝓘(ℝ, F) g x v : F)) =
      fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, Euc k) 𝓘(ℝ, F) x g)
        (Set.range 𝓘(ℝ, Euc k)) (extChartAt 𝓘(ℝ, Euc k) x x) v :=
    congrArg (fun L => (L v : F)) h
  simpa [writtenInExtChartAt, extChartAt, chartAt_self_eq, fderivWithin_univ] using hv

private lemma contDiffAt_written_at_chart {k : ℕ} {M : Type} {F : Type*}
    [TopologicalSpace M] [ChartedSpace (Euc k) M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : M → F} (hg : ContMDiff 𝓘(ℝ, Euc k) 𝓘(ℝ, F) ∞ g) (x : M) :
    ContDiffAt ℝ ∞ (g ∘ (chartAt (Euc k) x).symm) (chartAt (Euc k) x x) := by
  have h := (contMDiffAt_iff.mp (hg x)).2
  simpa [writtenInExtChartAt, extChartAt, chartAt_self_eq, contDiffWithinAt_univ] using h

private lemma chart_fderiv_eq_mfderiv_comp {k n : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Euc k) M] [IsManifold 𝓘(ℝ, Euc k) ∞ M]
    {g : M → Euc n} (hg : ContMDiff 𝓘(ℝ, Euc k) 𝓘(ℝ, Euc n) ∞ g)
    (x₀ : M) {y : Euc k} (hy : y ∈ (chartAt (Euc k) x₀).target) :
    ∃ A : Euc k ≃L[ℝ] Euc k, ∀ v : Euc k,
      fderiv ℝ (g ∘ (chartAt (Euc k) x₀).symm) y v =
        (mfderiv 𝓘(ℝ, Euc k) 𝓘(ℝ, Euc n) g ((chartAt (Euc k) x₀).symm y) (A v) : Euc n) := by
  set e := chartAt (Euc k) x₀
  set x := e.symm y
  have hx : x ∈ e.source := e.map_target hy
  set e' := chartAt (Euc k) x
  have hx' : x ∈ e'.source := mem_chart_source (Euc k) x
  have htrans : e.symm.trans e' ∈ contDiffGroupoid ∞ 𝓘(ℝ, Euc k) :=
    HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, Euc k))
      (chart_mem_atlas (Euc k) x₀) (chart_mem_atlas (Euc k) x)
  have hy_src : y ∈ (e.symm.trans e').source := ⟨hy, hx'⟩
  have hy_tgt : e' x ∈ (e.symm.trans e').target := by
    refine ⟨e'.map_source hx', ?_⟩
    simpa [e'.left_inv hx'] using hx
  have hφ_cd : ContDiffAt ℝ ∞ (e' ∘ e.symm) y := by
    have h1 := htrans.1.contDiffWithinAt (x := y) (by simpa using hy_src)
    exact h1.contDiffAt (by simpa using (e.symm.trans e').open_source.mem_nhds hy_src)
  have hψ_cd : ContDiffAt ℝ ∞ (e ∘ e'.symm) (e' x) := by
    have h1 := htrans.2.contDiffWithinAt (x := e' x) (by simpa using hy_tgt)
    exact h1.contDiffAt (by simpa using (e.symm.trans e').open_target.mem_nhds hy_tgt)
  have hφ_diff : DifferentiableAt ℝ (e' ∘ e.symm) y := hφ_cd.differentiableAt (by simp)
  have hψ_diff : DifferentiableAt ℝ (e ∘ e'.symm) (e' x) := hψ_cd.differentiableAt (by simp)
  have hψφ : (e ∘ e'.symm) ∘ (e' ∘ e.symm) =ᶠ[𝓝 y] id := by
    filter_upwards [(e.symm.trans e').open_source.mem_nhds hy_src] with z hz
    have hz1 : z ∈ e.target := hz.1
    have hz2 : e.symm z ∈ e'.source := hz.2
    simp only [Function.comp_apply, id_eq]
    rw [e'.left_inv hz2, e.right_inv hz1]
  have hφψ : (e' ∘ e.symm) ∘ (e ∘ e'.symm) =ᶠ[𝓝 (e' x)] id := by
    filter_upwards [(e.symm.trans e').open_target.mem_nhds hy_tgt] with z hz
    have hz1 : z ∈ e'.target := hz.1
    have hz2 : e'.symm z ∈ e.source := hz.2
    simp only [Function.comp_apply, id_eq]
    rw [e.left_inv hz2, e'.right_inv hz1]
  have hL : (fderiv ℝ (e ∘ e'.symm) (e' x)).comp (fderiv ℝ (e' ∘ e.symm) y) =
      ContinuousLinearMap.id ℝ (Euc k) := by
    have h1 := (hψ_diff.hasFDerivAt.comp y hφ_diff.hasFDerivAt).fderiv
    rw [hψφ.fderiv_eq, fderiv_id] at h1
    exact h1.symm
  have hR : (fderiv ℝ (e' ∘ e.symm) y).comp (fderiv ℝ (e ∘ e'.symm) (e' x)) =
      ContinuousLinearMap.id ℝ (Euc k) := by
    have hxy : (e ∘ e'.symm) (e' x) = y := by
      simp only [Function.comp_apply]
      rw [e'.left_inv hx']
      exact e.right_inv hy
    have hφ_at : DifferentiableAt ℝ (e' ∘ e.symm) ((e ∘ e'.symm) (e' x)) := by
      rwa [hxy]
    have h1 := (hφ_at.hasFDerivAt.comp (e' x) hψ_diff.hasFDerivAt).fderiv
    rw [hφψ.fderiv_eq, fderiv_id, hxy] at h1
    exact h1.symm
  let A : Euc k ≃L[ℝ] Euc k :=
    ContinuousLinearEquiv.equivOfInverse (fderiv ℝ (e' ∘ e.symm) y)
      (fderiv ℝ (e ∘ e'.symm) (e' x))
      (fun v => by simpa using congrArg (fun T => T v) hL)
      (fun v => by simpa using congrArg (fun T => T v) hR)
  refine ⟨A, fun v => ?_⟩
  have hg_cd : ContDiffAt ℝ ∞ (g ∘ e'.symm) (e' x) := contDiffAt_written_at_chart hg x
  have hg_diff : DifferentiableAt ℝ (g ∘ e'.symm) (e' x) := hg_cd.differentiableAt (by simp)
  have hcomp_eq : g ∘ e.symm =ᶠ[𝓝 y] (g ∘ e'.symm) ∘ (e' ∘ e.symm) := by
    filter_upwards [(e.symm.trans e').open_source.mem_nhds hy_src] with z hz
    have hz2 : e.symm z ∈ e'.source := hz.2
    simp only [Function.comp_apply]
    rw [e'.left_inv hz2]
  have hmd : MDifferentiableAt 𝓘(ℝ, Euc k) 𝓘(ℝ, Euc n) g x := (hg x).mdifferentiableAt (by simp)
  rw [hcomp_eq.fderiv_eq, fderiv_comp y hg_diff hφ_diff, ContinuousLinearMap.comp_apply,
    mfderiv_to_normed_apply hmd]
  rfl

private lemma gaussMap_eq_projFormula_in_chart {k n : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Euc k) M] [IsManifold 𝓘(ℝ, Euc k) ∞ M]
    {g : M → Euc n} (hg : IsSmoothImmersion k n g)
    (x₀ : M) {y : Euc k} (hy : y ∈ (chartAt (Euc k) x₀).target) :
    gaussMap k n g ((chartAt (Euc k) x₀).symm y) =
      projFormula (fderiv ℝ (g ∘ (chartAt (Euc k) x₀).symm) y) := by
  obtain ⟨A, hA⟩ := chart_fderiv_eq_mfderiv_comp hg.1 x₀ hy
  have hJ_inj : Function.Injective (fderiv ℝ (g ∘ (chartAt (Euc k) x₀).symm) y) := by
    intro v w hvw
    apply A.injective
    apply hg.2 _
    rw [← hA v, ← hA w, hvw]
  rw [projFormula_eq_starProjection hJ_inj]
  unfold gaussMap
  congr 1
  have hset :
      Set.range (fun v : Euc k =>
        (mfderiv 𝓘(ℝ, Euc k) 𝓘(ℝ, Euc n) g ((chartAt (Euc k) x₀).symm y) v : Euc n)) =
      (LinearMap.range (fderiv ℝ (g ∘ (chartAt (Euc k) x₀).symm) y).toLinearMap : Set (Euc n)) := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨A.symm v, ?_⟩
      change fderiv ℝ (g ∘ (chartAt (Euc k) x₀).symm) y (A.symm v) = _
      rw [hA (A.symm v), A.apply_symm_apply]
    · rintro ⟨v, rfl⟩
      exact ⟨A v, (hA v).symm⟩
  exact (congrArg (@Submodule.span ℝ (Euc n) _ _ _) hset).trans (Submodule.span_eq _)

private lemma contDiffAt_comp_chart_symm {k n : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Euc k) M] [IsManifold 𝓘(ℝ, Euc k) ∞ M]
    {g : M → Euc n} (hg : ContMDiff 𝓘(ℝ, Euc k) 𝓘(ℝ, Euc n) ∞ g)
    (x₀ : M) {y : Euc k} (hy : y ∈ (chartAt (Euc k) x₀).target) :
    ContDiffAt ℝ ∞ (g ∘ (chartAt (Euc k) x₀).symm) y := by
  set e := chartAt (Euc k) x₀
  set x := e.symm y
  set e' := chartAt (Euc k) x
  have hx' : x ∈ e'.source := mem_chart_source (Euc k) x
  have htrans : e.symm.trans e' ∈ contDiffGroupoid ∞ 𝓘(ℝ, Euc k) :=
    HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, Euc k))
      (chart_mem_atlas (Euc k) x₀) (chart_mem_atlas (Euc k) x)
  have hy_src : y ∈ (e.symm.trans e').source := ⟨hy, hx'⟩
  have hφ_cd : ContDiffAt ℝ ∞ (e' ∘ e.symm) y := by
    have h1 := htrans.1.contDiffWithinAt (x := y) (by simpa using hy_src)
    exact h1.contDiffAt (by simpa using (e.symm.trans e').open_source.mem_nhds hy_src)
  have hg_cd : ContDiffAt ℝ ∞ (g ∘ e'.symm) (e' x) := contDiffAt_written_at_chart hg x
  have hcomp_eq : g ∘ e.symm =ᶠ[𝓝 y] (g ∘ e'.symm) ∘ (e' ∘ e.symm) := by
    filter_upwards [(e.symm.trans e').open_source.mem_nhds hy_src] with z hz
    have hz2 : e.symm z ∈ e'.source := hz.2
    simp only [Function.comp_apply]
    rw [e'.left_inv hz2]
  exact (hg_cd.comp y hφ_cd).congr_of_eventuallyEq hcomp_eq

private lemma contMDiff_gaussMap {k n : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Euc k) M] [IsManifold 𝓘(ℝ, Euc k) ∞ M]
    {g : M → Euc n} (hg : IsSmoothImmersion k n g) :
    ContMDiff 𝓘(ℝ, Euc k) 𝓘(ℝ, Euc n →L[ℝ] Euc n) ∞ (gaussMap k n g) := by
  intro x₀
  set e := chartAt (Euc k) x₀
  set y₀ := e x₀
  have hy₀ : y₀ ∈ e.target := e.map_source (mem_chart_source (Euc k) x₀)
  have hh : ContDiffAt ℝ ∞ (g ∘ e.symm) y₀ := contDiffAt_comp_chart_symm hg.1 x₀ hy₀
  have hJ : ContDiffAt ℝ ∞ (fderiv ℝ (g ∘ e.symm)) y₀ := hh.fderiv_right (by simp)
  obtain ⟨A, hA⟩ := chart_fderiv_eq_mfderiv_comp hg.1 x₀ hy₀
  have hJ_inj : Function.Injective (fderiv ℝ (g ∘ e.symm) y₀) := by
    intro v w hvw
    apply A.injective
    apply hg.2 _
    rw [← hA v, ← hA w, hvw]
  have hP_cd : ContDiffAt ℝ ∞ (projFormula ∘ fderiv ℝ (g ∘ e.symm)) y₀ :=
    (contDiffAt_projFormula hJ_inj).comp y₀ hJ
  have heq : gaussMap k n g ∘ e.symm =ᶠ[𝓝 y₀] projFormula ∘ fderiv ℝ (g ∘ e.symm) := by
    filter_upwards [e.open_target.mem_nhds hy₀] with y hy
    exact gaussMap_eq_projFormula_in_chart hg x₀ hy
  have hcd : ContDiffAt ℝ ∞ (gaussMap k n g ∘ e.symm) y₀ := hP_cd.congr_of_eventuallyEq heq
  rw [contMDiffAt_iff]
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousAt (gaussMap k n g ∘ e.symm) y₀ := hcd.continuousAt
    have hcomp := hcont.comp (e.continuousAt (mem_chart_source (Euc k) x₀))
    refine hcomp.congr ?_
    filter_upwards [e.open_source.mem_nhds (mem_chart_source (Euc k) x₀)] with z hz
    simp [Function.comp_apply, e.left_inv hz]
  · simpa [writtenInExtChartAt, extChartAt, chartAt_self_eq] using hcd.contDiffWithinAt

private lemma isSmoothEmbedding_lift {k m : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Euc k) M] [IsManifold 𝓘(ℝ, Euc k) ∞ M]
    {f : M → Euc m} (hf : IsSmoothEmbedding k m f) :
    IsSmoothEmbedding k (m + m) (liftMap m ∘ f) := by
  have hg_cd : ContMDiff 𝓘(ℝ, Euc k) 𝓘(ℝ, Euc (m + m)) ∞ (liftMap m ∘ f) :=
    (contDiff_liftMap m).contMDiff.comp hf.1.1
  refine ⟨⟨hg_cd, ?_⟩, (isEmbedding_liftMap m).comp hf.2⟩
  intro x
  have hcomp : projL m ∘ (liftMap m ∘ f) = f := by
    ext z; simp [Function.comp_apply]
  have hmd : MDifferentiableAt 𝓘(ℝ, Euc k) 𝓘(ℝ, Euc (m + m)) (liftMap m ∘ f) x :=
    (hg_cd x).mdifferentiableAt (by simp)
  have hproj_md : MDifferentiableAt 𝓘(ℝ, Euc (m + m)) 𝓘(ℝ, Euc m) (projL m)
      ((liftMap m ∘ f) x) :=
    ((projL m).contDiff (n := (1 : ℕ∞))).contMDiff.mdifferentiable (by simp) _
  have hmf := mfderiv_comp x hproj_md hmd
  rw [hcomp] at hmf
  intro u v huv
  apply hf.1.2 x
  rw [hmf]
  exact congrArg
    (mfderiv 𝓘(ℝ, Euc (m + m)) 𝓘(ℝ, Euc m) (projL m) ((liftMap m ∘ f) x)) huv

private lemma gaussMap_lift_immersion {k m : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Euc k) M] [IsManifold 𝓘(ℝ, Euc k) ∞ M]
    {f : M → Euc m} (hf : IsSmoothEmbedding k m f) (x₀ : M) :
    Function.Injective
      (mfderiv 𝓘(ℝ, Euc k) 𝓘(ℝ, Euc (m + m) →L[ℝ] Euc (m + m))
        (gaussMap k (m + m) (liftMap m ∘ f)) x₀) := by
  set g := liftMap m ∘ f
  have hg : IsSmoothEmbedding k (m + m) g := isSmoothEmbedding_lift hf
  have hP_md : ContMDiff 𝓘(ℝ, Euc k) 𝓘(ℝ, Euc (m + m) →L[ℝ] Euc (m + m)) ∞
      (gaussMap k (m + m) g) :=
    contMDiff_gaussMap hg.1
  set e := chartAt (Euc k) x₀
  set y₀ := e x₀
  have hy₀ : y₀ ∈ e.target := e.map_source (mem_chart_source (Euc k) x₀)
  set h₀ : Euc k → Euc m := f ∘ e.symm
  set h : Euc k → Euc (m + m) := g ∘ e.symm
  set P : Euc k → (Euc (m + m) →L[ℝ] Euc (m + m)) := gaussMap k (m + m) g ∘ e.symm
  set J₀ : Euc k → (Euc k →L[ℝ] Euc m) := fderiv ℝ h₀
  set J : Euc k → (Euc k →L[ℝ] Euc (m + m)) := fderiv ℝ h
  have hh₀_cd : ContDiffAt ℝ ∞ h₀ y₀ := contDiffAt_comp_chart_symm hf.1.1 x₀ hy₀
  have hh_cd : ContDiffAt ℝ ∞ h y₀ := contDiffAt_comp_chart_symm hg.1.1 x₀ hy₀
  have hJ₀_cd : ContDiffAt ℝ ∞ J₀ y₀ := hh₀_cd.fderiv_right (by simp)
  have hJ_cd : ContDiffAt ℝ ∞ J y₀ := hh_cd.fderiv_right (by simp)
  have hP_cd : ContDiffAt ℝ ∞ P y₀ := contDiffAt_written_at_chart hP_md x₀
  have hP_md_at : MDifferentiableAt 𝓘(ℝ, Euc k) 𝓘(ℝ, Euc (m + m) →L[ℝ] Euc (m + m))
      (gaussMap k (m + m) g) x₀ := (hP_md x₀).mdifferentiableAt (by simp)
  have hmf_P : ∀ v : Euc k,
      (mfderiv 𝓘(ℝ, Euc k) 𝓘(ℝ, Euc (m + m) →L[ℝ] Euc (m + m)) (gaussMap k (m + m) g) x₀ v :
        Euc (m + m) →L[ℝ] Euc (m + m)) = fderiv ℝ P y₀ v :=
    mfderiv_to_normed_apply hP_md_at
  have hinj_P : Function.Injective (fderiv ℝ P y₀) := by
    refine (injective_iff_map_eq_zero (fderiv ℝ P y₀)).mpr ?_
    intro u hu
    let Q : Euc (m + m) →L[ℝ] Euc m :=
      projR m - ((2 : ℝ) • hadamardL m (h₀ y₀)).comp (projL m)
    have hJ_eq : ∀ y ∈ e.target,
        J y = (inlL m + (inrL m).comp ((2 : ℝ) • hadamardL m (h₀ y))).comp (J₀ y) := by
      intro y hy
      have hdy : DifferentiableAt ℝ h₀ y :=
        (contDiffAt_comp_chart_symm hf.1.1 x₀ hy).differentiableAt (by simp)
      have hcomp := (hasFDerivAt_liftMap m (h₀ y)).comp y hdy.hasFDerivAt
      exact hcomp.fderiv
    have hQJ : ∀ y ∈ e.target, ∀ v : Euc k,
        Q (J y v) = (2 : ℝ) • hadamardL m (h₀ y - h₀ y₀) (J₀ y v) := by
      intro y hy v
      rw [hJ_eq y hy]
      simp [Q, map_sub, smul_sub]
    have hQP₀ : ∀ w : Euc (m + m), Q (P y₀ w) = 0 := by
      intro w
      have hP0_eq : P y₀ = (LinearMap.range (J y₀).toLinearMap).starProjection := by
        obtain ⟨A, hA⟩ := chart_fderiv_eq_mfderiv_comp hg.1.1 x₀ hy₀
        have hJ_inj : Function.Injective (J y₀) := by
          intro v₁ v₂ hv
          apply A.injective
          apply hg.1.2 _
          rw [← hA v₁, ← hA v₂, hv]
        change gaussMap k (m + m) g (e.symm y₀) = _
        rw [gaussMap_eq_projFormula_in_chart hg.1 x₀ hy₀, projFormula_eq_starProjection hJ_inj]
      rw [hP0_eq]
      have hmem : (LinearMap.range (J y₀).toLinearMap).starProjection w ∈
          LinearMap.range (J y₀).toLinearMap :=
        Submodule.starProjection_apply_mem _ w
      rcases hmem with ⟨v, hv⟩
      rw [← hv]
      change Q (J y₀ v) = 0
      rw [hQJ y₀ hy₀ v, sub_self, map_zero, zero_apply, smul_zero]
    have hPJ : ∀ y ∈ e.target, P y (J y u) = J y u := by
      intro y hy
      obtain ⟨A, hA⟩ := chart_fderiv_eq_mfderiv_comp hg.1.1 x₀ hy
      have hJ_inj : Function.Injective (J y) := by
        intro v₁ v₂ hv
        apply A.injective
        apply hg.1.2 _
        rw [← hA v₁, ← hA v₂, hv]
      change gaussMap k (m + m) g (e.symm y) (J y u) = J y u
      rw [gaussMap_eq_projFormula_in_chart hg.1 x₀ hy, projFormula_eq_starProjection hJ_inj]
      exact Submodule.starProjection_eq_self_iff.mpr ⟨u, rfl⟩
    set F : Euc k → Euc m := fun y => Q (J y u)
    have hF_eq1 : F =ᶠ[𝓝 y₀] fun y => (2 : ℝ) • hadamardL m (h₀ y - h₀ y₀) (J₀ y u) := by
      filter_upwards [e.open_target.mem_nhds hy₀] with y hy
      exact hQJ y hy u
    have hd_sub : HasFDerivAt (fun y => h₀ y - h₀ y₀) (J₀ y₀) y₀ :=
      (hh₀_cd.differentiableAt (by simp)).hasFDerivAt.sub_const (h₀ y₀)
    have hd_had : HasFDerivAt (fun y => hadamardL m (h₀ y - h₀ y₀))
        ((hadamardL m).comp (J₀ y₀)) y₀ :=
      (hadamardL m).hasFDerivAt.comp y₀ hd_sub
    have hd_J0u : DifferentiableAt ℝ (fun y => J₀ y u) y₀ :=
      (hJ₀_cd.differentiableAt (by simp)).clm_apply (differentiableAt_const u)
    have hF_d1 : HasFDerivAt F
        ((2 : ℝ) • ((hadamardL m (h₀ y₀ - h₀ y₀)).comp (fderiv ℝ (fun y => J₀ y u) y₀) +
          (((hadamardL m).comp (J₀ y₀)).flip (J₀ y₀ u)))) y₀ := by
      have h1 := (hd_had.clm_apply hd_J0u.hasFDerivAt).const_smul (2 : ℝ)
      exact h1.congr_of_eventuallyEq hF_eq1
    have hF_eq2 : F =ᶠ[𝓝 y₀] fun y => Q (P y (J y u)) := by
      filter_upwards [e.open_target.mem_nhds hy₀] with y hy
      simp [F, hPJ y hy]
    have hd_P : HasFDerivAt P (fderiv ℝ P y₀) y₀ :=
      (hP_cd.differentiableAt (by simp)).hasFDerivAt
    have hd_Ju : DifferentiableAt ℝ (fun y => J y u) y₀ :=
      (hJ_cd.differentiableAt (by simp)).clm_apply (differentiableAt_const u)
    have hF_d2 : HasFDerivAt F
        (Q.comp ((P y₀).comp (fderiv ℝ (fun y => J y u) y₀) +
          (fderiv ℝ P y₀).flip (J y₀ u))) y₀ := by
      have h1 := Q.hasFDerivAt.comp y₀ (hd_P.clm_apply hd_Ju.hasFDerivAt)
      exact h1.congr_of_eventuallyEq hF_eq2
    have hderiv_eq := hF_d1.unique hF_d2
    have heval := congrArg (fun T => T u) hderiv_eq
    simp [sub_self, hu, hQP₀] at heval
    have hJ0u : J₀ y₀ u = 0 := by
      ext i
      have hi := congrArg (fun z : Euc m => z i) heval
      simp only [hadamardL_apply, PiLp.zero_apply] at hi
      exact mul_self_eq_zero.mp hi
    obtain ⟨A₀, hA₀⟩ := chart_fderiv_eq_mfderiv_comp hf.1.1 x₀ hy₀
    have hJ0_inj : Function.Injective (J₀ y₀) := by
      intro v₁ v₂ hv
      apply A₀.injective
      apply hf.1.2 _
      rw [← hA₀ v₁, ← hA₀ v₂, hv]
    exact hJ0_inj (by simpa using hJ0u)
  intro u v huv
  exact hinj_P (by rw [← hmf_P u, ← hmf_P v]; exact huv)

end OMA_P281853

theorem OMA.solution : type_of% @OMA.S_mo_281853.main := by
  rintro k M _ _ _ ⟨m, f, hf⟩
  exact ⟨m + m, OMA_P281853.liftMap m ∘ f, OMA_P281853.isSmoothEmbedding_lift hf,
    OMA_P281853.contMDiff_gaussMap (OMA_P281853.isSmoothEmbedding_lift hf).1,
    OMA_P281853.gaussMap_lift_immersion hf⟩
