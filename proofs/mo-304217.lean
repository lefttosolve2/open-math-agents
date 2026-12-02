import OMAStatements.S_mo_304217
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting

namespace OMA.P_mo_304217

open Complex

noncomputable section


lemma pathConnectedSpace_ne_zero : PathConnectedSpace {z : ℂ // z ≠ 0} := by
  have j1 : ∀ y : {z : ℂ // z ≠ 0}, Joined ⟨1, one_ne_zero⟩ y := fun y => by
    let f : C(ℂ, {z : ℂ // z ≠ 0}) := ⟨fun z => ⟨Complex.exp z, Complex.exp_ne_zero z⟩, by fun_prop⟩
    exact ⟨(PathConnectedSpace.somePath 0 (Complex.log y.1)).map f.continuous |>.cast
      (Subtype.ext Complex.exp_zero.symm) (Subtype.ext (Complex.exp_log y.2).symm)⟩
  exact ⟨⟨⟨1, one_ne_zero⟩⟩, fun x y => (j1 x).symm.trans (j1 y)⟩

theorem pi1_X0_comm (x₀ : ℝ × {z : ℂ // z ≠ 0}) (a b : FundamentalGroup (ℝ × {z : ℂ // z ≠ 0}) x₀) :
    a * b = b * a := by
  have : PathConnectedSpace {z : ℂ // z ≠ 0} := pathConnectedSpace_ne_zero
  let x1 : {z : ℂ // z ≠ 0} := ⟨1, one_ne_zero⟩
  let e1 : FundamentalGroup (ℝ × {z : ℂ // z ≠ 0}) x₀ ≃*
      FundamentalGroup (ℝ × {z : ℂ // z ≠ 0}) ((0 : ℝ), x1) :=
    FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x₀ ((0 : ℝ), x1)
  suffices h : ∀ u v : FundamentalGroup (ℝ × {z : ℂ // z ≠ 0}) ((0 : ℝ), x1),
      u * v = v * u by
    apply e1.injective
    rw [map_mul, map_mul]
    exact h (e1 a) (e1 b)
  intro u v
  let e3 : FundamentalGroup {z : ℂ // z ≠ 0} x1 ≃*
      (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi * I)))ᵐᵒᵖ :=
    Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv ⟨0, Subtype.ext Complex.exp_zero⟩
  have hL : Path.Homotopic.projLeft (u * v) = Path.Homotopic.projLeft (v * u) := Subsingleton.elim _ _
  have hR : Path.Homotopic.projRight (u * v) = Path.Homotopic.projRight (v * u) := by
    let F := FundamentalGroupoidFunctor.projRight (TopCat.of ℝ) (TopCat.of {z : ℂ // z ≠ 0})
    have hc : ∀ p q : FundamentalGroup (ℝ × {z : ℂ // z ≠ 0}) ((0 : ℝ), x1),
        FundamentalGroup.fromPath (Path.Homotopic.projRight (p * q)) =
        FundamentalGroup.fromPath (Path.Homotopic.projRight p) *
        FundamentalGroup.fromPath (Path.Homotopic.projRight q) :=
      fun p q => F.map_comp q p
    change FundamentalGroup.fromPath (Path.Homotopic.projRight (u * v)) =
      FundamentalGroup.fromPath (Path.Homotopic.projRight (v * u))
    apply e3.injective
    rw [hc, hc, map_mul, map_mul]
    exact mul_comm _ _
  rw [← Path.Homotopic.prod_projLeft_projRight (u * v),
      ← Path.Homotopic.prod_projLeft_projRight (v * u), hL, hR]

def e4 : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] ℂ × ℂ where
  toFun x := (x 0 + x 1 * I, x 2 + x 3 * I)
  invFun p := (EuclideanSpace.equiv (Fin 4) ℝ).symm ![p.1.re, p.1.im, p.2.re, p.2.im]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv p := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp ?_
    rw [continuous_pi_iff]
    intro i; fin_cases i <;> dsimp <;> fun_prop

lemma e4_norm_sq (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = Complex.normSq (e4 x).1 + Complex.normSq (e4 x).2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_four, e4, Complex.normSq_apply]
  ring

abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
abbrev S3K := { x : S3 // (e4 x.1).1 ^ 2 ≠ (e4 x.1).2 ^ 3 }
abbrev CovE := { p : S3K × ℂ // p.2 ^ 3 - 3 * (e4 p.1.1.1).2 * p.2 + 2 * (e4 p.1.1.1).1 = 0 }

def covProj (p : CovE) : S3K := p.1.1

lemma continuous_covProj : Continuous covProj := by
  unfold covProj; fun_prop

lemma covProj_bound (p : CovE) : ‖p.1.2‖ ≤ 3 := by
  have hx : ‖p.1.1.1.1‖ = 1 := by simp [mem_sphere_zero_iff_norm.mp p.1.1.1.2]
  have hsq := e4_norm_sq p.1.1.1.1
  rw [hx, one_pow] at hsq
  have hz : ‖(e4 p.1.1.1.1).1‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
    linarith [Complex.normSq_nonneg (e4 p.1.1.1.1).2]
  have hw : ‖(e4 p.1.1.1.1).2‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
    linarith [Complex.normSq_nonneg (e4 p.1.1.1.1).1]
  have heq : p.1.2 ^ 3 = 3 * (e4 p.1.1.1.1).2 * p.1.2 - 2 * (e4 p.1.1.1.1).1 := by
    linear_combination p.2
  by_contra! hgt
  have h1 : ‖p.1.2 ^ 3‖ = ‖p.1.2‖ ^ 3 := norm_pow _ 3
  have h2 : ‖3 * (e4 p.1.1.1.1).2 * p.1.2 - 2 * (e4 p.1.1.1.1).1‖ ≤ 3 * ‖p.1.2‖ + 2 := by
    calc ‖3 * (e4 p.1.1.1.1).2 * p.1.2 - 2 * (e4 p.1.1.1.1).1‖
        ≤ ‖3 * (e4 p.1.1.1.1).2 * p.1.2‖ + ‖2 * (e4 p.1.1.1.1).1‖ := norm_sub_le _ _
      _ = 3 * ‖(e4 p.1.1.1.1).2‖ * ‖p.1.2‖ + 2 * ‖(e4 p.1.1.1.1).1‖ := by simp
      _ ≤ 3 * 1 * ‖p.1.2‖ + 2 * 1 := by gcongr
      _ = 3 * ‖p.1.2‖ + 2 := by ring
  rw [heq] at h1
  have hsq3 : 9 < ‖p.1.2‖ ^ 2 := by nlinarith
  nlinarith

lemma isClosedMap_covProj : IsClosedMap covProj := by
  let emb : CovE → S3K × Metric.closedBall (0 : ℂ) 3 :=
    fun p => (p.1.1, ⟨p.1.2, mem_closedBall_zero_iff.mpr (covProj_bound p)⟩)
  have hemb : Topology.IsClosedEmbedding emb := by
    refine { toIsEmbedding := ?_, isClosed_range := ?_ }
    · have h1 : Topology.IsEmbedding (fun p : CovE => (p.1.1, p.1.2)) := Topology.IsEmbedding.subtypeVal
      have h2 : Topology.IsEmbedding (fun q : S3K × Metric.closedBall (0 : ℂ) 3 => (q.1, (q.2 : ℂ))) :=
        Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal
      exact (Topology.IsEmbedding.of_comp_iff h2).mp h1
    · have : Set.range emb = { q : S3K × Metric.closedBall (0 : ℂ) 3 |
          (q.2 : ℂ) ^ 3 - 3 * (e4 q.1.1.1).2 * q.2 + 2 * (e4 q.1.1.1).1 = 0 } := by
        ext ⟨x, ⟨y, hy⟩⟩
        simp [emb]
      rw [this]
      exact isClosed_eq (by fun_prop) continuous_const
  have : CompactSpace (Metric.closedBall (0 : ℂ) 3) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 3)
  exact (isClosedMap_fst_of_compactSpace (X := S3K) (Y := Metric.closedBall (0 : ℂ) 3)).comp hemb.isClosedMap

lemma finite_fiber_covProj (x : S3K) : (covProj ⁻¹' {x}).Finite := by
  let P : Polynomial ℂ := Polynomial.X ^ 3 - Polynomial.C (3 * (e4 x.1.1).2) * Polynomial.X +
    Polynomial.C (2 * (e4 x.1.1).1)
  have hP : P ≠ 0 := by
    intro h0
    have hc : P.coeff 3 = 0 := by simp [h0]
    simp [P] at hc
  refine Set.Finite.of_finite_image (f := fun p => p.1.2) (s := covProj ⁻¹' {x}) ?_ ?_
  · refine (P.roots.toFinset.finite_toSet).subset fun y hy => ?_
    rcases hy with ⟨p, hp, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, covProj] at hp
    simpa [P, hp] using p.2
  · intro a ha b hb hab
    simp only [Set.mem_preimage, Set.mem_singleton_iff, covProj] at ha hb
    exact Subtype.ext (Prod.ext (ha.trans hb.symm) hab)

lemma covProj_localHomeo (e : CovE) :
    ∃ φ : OpenPartialHomeomorph CovE S3K, e ∈ φ.source ∧ φ = covProj := by
  classical
  let z₀ := (e4 e.1.1.1.1).1
  let w₀ := (e4 e.1.1.1.1).2
  let l₀ := e.1.2
  have hne : l₀ ^ 2 - w₀ ≠ 0 := by
    intro h0
    have hw : w₀ = l₀ ^ 2 := (sub_eq_zero.mp h0).symm
    have hz : 2 * z₀ = 2 * l₀ ^ 3 := by
      have := e.2
      change l₀ ^ 3 - 3 * w₀ * l₀ + 2 * z₀ = 0 at this
      rw [hw] at this
      linear_combination this
    have hz1 : z₀ = l₀ ^ 3 := by linear_combination hz / 2
    have hbad : z₀ ^ 2 = w₀ ^ 3 := by rw [hz1, hw]; ring
    exact e.1.1.2 hbad
  let F : (ℂ × ℂ) × ℂ → (ℂ × ℂ) × ℂ := fun p => (p.1, p.2 ^ 3 - 3 * p.1.2 * p.2 + 2 * p.1.1)
  let dF : ((ℂ × ℂ) × ℂ) ≃L[ℂ] ((ℂ × ℂ) × ℂ) :=
    { toFun := fun d => (d.1, (3 * (l₀ ^ 2 - w₀)) * d.2 - 3 * l₀ * d.1.2 + 2 * d.1.1)
      invFun := fun d => (d.1, (d.2 + 3 * l₀ * d.1.2 - 2 * d.1.1) / (3 * (l₀ ^ 2 - w₀)))
      left_inv := fun d => by
        ext <;> (simp; try (field_simp [mul_ne_zero (by norm_num : (3 : ℂ) ≠ 0) hne]; ring))
      right_inv := fun d => by
        ext <;> (simp; try (field_simp [mul_ne_zero (by norm_num : (3 : ℂ) ≠ 0) hne]; ring))
      map_add' := fun a b => by ext <;> simp <;> ring
      map_smul' := fun c a => by ext <;> simp <;> ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hF : HasStrictFDerivAt F (dF : ((ℂ × ℂ) × ℂ) →L[ℂ] ((ℂ × ℂ) × ℂ)) ((z₀, w₀), l₀) := by
    have h1 : HasStrictFDerivAt (fun p : (ℂ × ℂ) × ℂ => p.1)
        (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ) ((z₀, w₀), l₀) :=
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ).hasStrictFDerivAt
    have hp2 : HasStrictFDerivAt (fun p : (ℂ × ℂ) × ℂ => p.2)
        (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ℂ) ((z₀, w₀), l₀) :=
      (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ℂ).hasStrictFDerivAt
    have hp12 : HasStrictFDerivAt (fun p : (ℂ × ℂ) × ℂ => p.1.2)
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ)) ((z₀, w₀), l₀) :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ)).hasStrictFDerivAt
    have hp11 : HasStrictFDerivAt (fun p : (ℂ × ℂ) × ℂ => p.1.1)
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ)) ((z₀, w₀), l₀) :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ)).hasStrictFDerivAt
    have hcub := ((hp2.mul hp2).mul hp2)
    have h2 := (hcub.sub ((hp12.const_mul 3).mul hp2)).add (hp11.const_mul 2)
    have h12 := h1.prodMk h2
    refine (h12.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => by
      ext <;> (simp [F]; try ring))
    apply ContinuousLinearMap.ext; intro d
    ext <;> (simp [dF]; try ring)
  let ψ := hF.toOpenPartialHomeomorph F
  have hmem_src : ((z₀, w₀), l₀) ∈ ψ.source := hF.mem_toOpenPartialHomeomorph_source
  have hF0 : F ((z₀, w₀), l₀) = ((z₀, w₀), 0) := by
    ext <;> (simp [F]; try exact e.2)
  have hmem_tgt : ((z₀, w₀), (0 : ℂ)) ∈ ψ.target := by
    rw [← hF0]
    exact ψ.map_source hmem_src
  let U : Set S3K := { x : S3K | (e4 x.1.1, (0 : ℂ)) ∈ ψ.target }
  let V : Set CovE := { p : CovE | p.1.1 ∈ U ∧ (e4 p.1.1.1.1, p.1.2) ∈ ψ.source }
  have hU_open : IsOpen U := ψ.open_target.preimage (by fun_prop)
  have hV_open : IsOpen V :=
    (hU_open.preimage continuous_covProj).inter (ψ.open_source.preimage (by fun_prop))
  have hU_mem : covProj e ∈ U := hmem_tgt
  have hV_mem : e ∈ V := ⟨hU_mem, hmem_src⟩
  let invAux : ∀ x ∈ U, CovE := fun x hx =>
    ⟨(x, (ψ.symm (e4 x.1.1, 0)).2), by
      have h := ψ.right_inv hx
      change F (ψ.symm (e4 x.1.1, 0)) = (e4 x.1.1, 0) at h
      have h2 := congrArg Prod.snd h
      have h1 := congrArg Prod.fst h
      simp only [F] at h1 h2
      have h1a : (ψ.symm (e4 x.1.1, 0)).1.1 = (e4 x.1.1).1 := congrArg Prod.fst h1
      have h1b : (ψ.symm (e4 x.1.1, 0)).1.2 = (e4 x.1.1).2 := congrArg Prod.snd h1
      change (ψ.symm (e4 x.1.1, 0)).2 ^ 3 - 3 * (e4 x.1.1).2 * (ψ.symm (e4 x.1.1, 0)).2 +
        2 * (e4 x.1.1).1 = 0
      rw [← h1a, ← h1b]; exact h2⟩
  refine ⟨{
    toFun := covProj
    invFun := fun x => if hx : x ∈ U then invAux x hx else e
    source := V
    target := U
    map_source' := fun p hp => hp.1
    map_target' := fun x hx => by
      simp only [hx, ↓reduceDIte]
      refine ⟨hx, ?_⟩
      have h := ψ.right_inv hx
      change F (ψ.symm (e4 x.1.1, 0)) = (e4 x.1.1, 0) at h
      have h1 : (ψ.symm (e4 x.1.1, 0)).1 = e4 x.1.1 := congrArg Prod.fst h
      change (e4 x.1.1, (ψ.symm (e4 x.1.1, 0)).2) ∈ ψ.source
      have heq : (e4 x.1.1, (ψ.symm (e4 x.1.1, 0)).2) = ψ.symm (e4 x.1.1, 0) :=
        Prod.ext h1.symm rfl
      rw [heq]
      exact ψ.map_target hx
    left_inv' := fun p hp => by
      simp only [hp.1, ↓reduceDIte, covProj, invAux]
      have hFp : ψ (e4 p.1.1.1.1, p.1.2) = (e4 p.1.1.1.1, 0) := by
        change F (e4 p.1.1.1.1, p.1.2) = (e4 p.1.1.1.1, 0)
        ext <;> (simp [F]; try exact p.2)
      have hlinv := ψ.left_inv hp.2
      rw [hFp] at hlinv
      exact Subtype.ext (Prod.ext rfl (by simpa using congrArg Prod.snd hlinv))
    right_inv' := fun x hx => by
      simp only [hx, ↓reduceDIte, covProj, invAux]
    open_source := hV_open
    open_target := hU_open
    continuousOn_toFun := continuous_covProj.continuousOn
    continuousOn_invFun := by
      have hcont : ContinuousOn (fun x : S3K => (x, (ψ.symm (e4 x.1.1, 0)).2)) U :=
        continuousOn_id.prodMk (continuous_snd.comp_continuousOn
          (ψ.continuousOn_symm.comp (Continuous.continuousOn (by fun_prop)) fun x hx => hx))
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : U.domRestrict (fun x => if hx : x ∈ U then invAux x hx else e) =
          fun x : U => invAux x.1 x.2 := by
        funext x; simp [x.2]
      rw [heq]
      exact (continuousOn_iff_continuous_domRestrict.mp hcont).subtype_mk _
  }, hV_mem, rfl⟩

lemma isCoveringMap_covProj : IsCoveringMap covProj :=
  fun x => isClosedMap_covProj.isEvenlyCovered_of_openPartialHomeomorph
    (finite_fiber_covProj x) (fun e _ => covProj_localHomeo e)

def mkS3K (z w : ℂ) (h1 : Complex.normSq z + Complex.normSq w = 1) (h2 : z ^ 2 ≠ w ^ 3) : S3K :=
  ⟨⟨e4.symm (z, w), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖e4.symm (z, w)‖ ^ 2 = 1 := by
      rw [e4_norm_sq, e4.apply_symm_apply]; exact h1
    nlinarith [norm_nonneg (e4.symm (z, w))]⟩, by
    simpa [e4.apply_symm_apply] using h2⟩

@[simp] lemma e4_mkS3K (z w : ℂ) (h1 : Complex.normSq z + Complex.normSq w = 1) (h2 : z ^ 2 ≠ w ^ 3) :
    e4 (mkS3K z w h1 h2).1.1 = (z, w) :=
  e4.apply_symm_apply (z, w)

def x₀ : S3K := mkS3K 0 1 (by simp) (by norm_num)
def x₁ : S3K := mkS3K (I * √(99 / 100)) (1 / 10)
  (by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    have h1 : ‖I * (√(99 / 100) : ℂ)‖ = √(99 / 100) := by
      simp [abs_of_nonneg (Real.sqrt_nonneg _)]
    have h2 : ‖(1 / 10 : ℂ)‖ = 1 / 10 := by norm_num
    rw [h1, h2, Real.sq_sqrt (by norm_num)]
    norm_num)
  (by
    intro h
    have hn : ‖(I * (√(99 / 100) : ℂ)) ^ 2‖ = ‖((1 / 10 : ℂ) ^ 3)‖ := congrArg norm h
    simp only [norm_pow, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 99 / 100)] at hn
    norm_num at hn)

def e₀ : covProj ⁻¹' {x₀} :=
  ⟨⟨(x₀, 0), by simp [x₀]⟩, rfl⟩

def pathAlpha : Path x₀ x₀ where
  toFun t := mkS3K 0 (Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I))
    (by
      rw [Complex.normSq_zero, zero_add, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_ofReal_mul_I, one_pow])
    (by
      intro h
      rw [zero_pow (by norm_num)] at h
      exact pow_ne_zero 3 (Complex.exp_ne_zero _) h.symm)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact e4.symm.continuous.comp (continuous_const.prodMk (by fun_prop))
  source' := by
    apply Subtype.ext; apply Subtype.ext; apply e4.injective
    simp [x₀]
  target' := by
    apply Subtype.ext; apply Subtype.ext; apply e4.injective
    simp only [x₀, e4_mkS3K, Set.Icc.coe_one, mul_one, Prod.mk.injEq]
    refine ⟨trivial, ?_⟩
    simp [Complex.exp_two_pi_mul_I]

lemma e4_pathAlpha (t : unitInterval) :
    e4 (pathAlpha t).1.1 = (0, Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I)) :=
  e4.apply_symm_apply _

lemma monodromy_alpha_eq_iff (e : covProj ⁻¹' {x₀}) :
    isCoveringMap_covProj.monodromy ⟦pathAlpha⟧ e = e ↔ e = e₀ := by
  have hroots : e.1.1.2 = 0 ∨ e.1.1.2 = √3 ∨ e.1.1.2 = -√3 := by
    have heq := e.1.2
    have hx : e.1.1.1 = x₀ := e.2
    rw [hx] at heq
    simp only [x₀, e4_mkS3K] at heq
    have hf : e.1.1.2 * (e.1.1.2 - √3) * (e.1.1.2 + √3) = 0 := by
      have hs : (√3 : ℂ) ^ 2 = 3 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      calc e.1.1.2 * (e.1.1.2 - √3) * (e.1.1.2 + √3)
          = e.1.1.2 ^ 3 - 3 * 1 * e.1.1.2 + 2 * 0 := by linear_combination -e.1.1.2 * hs
        _ = 0 := heq
    rcases mul_eq_zero.mp hf with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left; exact h1
      · right; left; exact sub_eq_zero.mp h2
    · right; right; exact eq_neg_of_add_eq_zero_left h3
  have lift0 : isCoveringMap_covProj.monodromy ⟦pathAlpha⟧ e₀ = e₀ := by
    let Γ : Path e₀.1 e₀.1 :=
      { toFun := fun t => ⟨(pathAlpha t, 0), by
          change (0 : ℂ) ^ 3 - 3 * (e4 (pathAlpha t).1.1).2 * 0 + 2 * (e4 (pathAlpha t).1.1).1 = 0
          rw [e4_pathAlpha]; ring⟩
        continuous_toFun := by exact Continuous.subtype_mk (pathAlpha.continuous.prodMk continuous_const) _
        source' := by ext <;> simp [e₀, pathAlpha]
        target' := by ext <;> simp [e₀, pathAlpha] }
    exact isCoveringMap_covProj.monodromy_eq_of_map_eq (γ := ⟦pathAlpha⟧) (Γ := ⟦Γ⟧) rfl
  constructor
  · intro hfix
    rcases hroots with h0 | hpos | hneg
    · exact Subtype.ext (Subtype.ext (Prod.ext (e.2.trans e₀.2.symm) h0))
    · exfalso
      have hs : (√3 : ℂ) ^ 2 = 3 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      let ep : covProj ⁻¹' {x₀} :=
        ⟨⟨(x₀, √3), by simp only [x₀, e4_mkS3K]; linear_combination (√3 : ℂ) * hs⟩, rfl⟩
      let em : covProj ⁻¹' {x₀} :=
        ⟨⟨(x₀, -√3), by simp only [x₀, e4_mkS3K]; linear_combination -(√3 : ℂ) * hs⟩, rfl⟩
      let Γ : Path ep.1 em.1 :=
        { toFun := fun t => ⟨(pathAlpha t, √3 * Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * I)), by
            change (√3 * Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * I)) ^ 3 -
              3 * (e4 (pathAlpha t).1.1).2 * (√3 * Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * I)) +
              2 * (e4 (pathAlpha t).1.1).1 = 0
            rw [e4_pathAlpha]
            have hexp : Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * I) ^ 2 =
                Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I) := by
              rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
            calc (√3 * Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * I)) ^ 3 -
                  3 * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I) *
                    (√3 * Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * I)) + 2 * 0
                = Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * I) * √3 *
                    ((√3 : ℂ) ^ 2 * Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * I) ^ 2 -
                      3 * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I)) := by ring
              _ = 0 := by rw [hs, hexp]; ring⟩
          continuous_toFun := by exact Continuous.subtype_mk (pathAlpha.continuous.prodMk (by fun_prop)) _
          source' := by ext <;> simp [ep, pathAlpha]
          target' := by
            apply Subtype.ext; apply Prod.ext
            · simp [em, pathAlpha]
            · simp [em, Complex.exp_pi_mul_I] }
      have hm := isCoveringMap_covProj.monodromy_eq_of_map_eq (γ := ⟦pathAlpha⟧) (Γ := ⟦Γ⟧) rfl
      have heeq : e = ep := Subtype.ext (Subtype.ext (Prod.ext (e.2.trans ep.2.symm) hpos))
      rw [heeq] at hfix
      have hne : ep ≠ em := by
        intro hc
        have h1 : (√3 : ℂ) = -√3 := congrArg (fun p => p.1.1.2) hc
        have h2 : (√3 : ℝ) = -√3 := by exact_mod_cast h1
        have h3 : (0 : ℝ) < √3 := by positivity
        linarith
      exact hne (hfix.symm.trans hm)
    · exfalso
      have hs : (√3 : ℂ) ^ 2 = 3 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      let em : covProj ⁻¹' {x₀} :=
        ⟨⟨(x₀, -√3), by simp only [x₀, e4_mkS3K]; linear_combination -(√3 : ℂ) * hs⟩, rfl⟩
      let ep : covProj ⁻¹' {x₀} :=
        ⟨⟨(x₀, √3), by simp only [x₀, e4_mkS3K]; linear_combination (√3 : ℂ) * hs⟩, rfl⟩
      let Γ : Path em.1 ep.1 :=
        { toFun := fun t => ⟨(pathAlpha t, -√3 * Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * I)), by
            change (-√3 * Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * I)) ^ 3 -
              3 * (e4 (pathAlpha t).1.1).2 * (-√3 * Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * I)) +
              2 * (e4 (pathAlpha t).1.1).1 = 0
            rw [e4_pathAlpha]
            have hexp : Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * I) ^ 2 =
                Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I) := by
              rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
            calc (-√3 * Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * I)) ^ 3 -
                  3 * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I) *
                    (-√3 * Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * I)) + 2 * 0
                = -Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * I) * √3 *
                    ((√3 : ℂ) ^ 2 * Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * I) ^ 2 -
                      3 * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I)) := by ring
              _ = 0 := by rw [hs, hexp]; ring⟩
          continuous_toFun := by exact Continuous.subtype_mk (pathAlpha.continuous.prodMk (by fun_prop)) _
          source' := by ext <;> simp [em, pathAlpha]
          target' := by
            apply Subtype.ext; apply Prod.ext
            · simp [ep, pathAlpha]
            · simp [ep, Complex.exp_pi_mul_I] }
      have hm := isCoveringMap_covProj.monodromy_eq_of_map_eq (γ := ⟦pathAlpha⟧) (Γ := ⟦Γ⟧) rfl
      have heeq : e = em := Subtype.ext (Subtype.ext (Prod.ext (e.2.trans em.2.symm) hneg))
      rw [heeq] at hfix
      have hne : em ≠ ep := by
        intro hc
        have h1 : (-√3 : ℂ) = √3 := congrArg (fun p => p.1.1.2) hc
        have h2 : (-√3 : ℝ) = √3 := by exact_mod_cast h1
        have h3 : (0 : ℝ) < √3 := by positivity
        linarith
      exact hne (hfix.symm.trans hm)
  · rintro rfl; exact lift0

def pathP : Path x₀ x₁ where
  toFun t := mkS3K (I * Real.sin (Real.arccos (1 / 10) * t))
      (Real.cos (Real.arccos (1 / 10) * t))
    (by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      simp only [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact Real.sin_sq_add_cos_sq _)
    (by
      have hcos_pos : 0 < Real.cos (Real.arccos (1 / 10) * t) := by
        apply Real.cos_pos_of_mem_Ioo
        have h0 : 0 < Real.arccos (1 / 10 : ℝ) := by
          rw [← Real.arccos_one]
          exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
        have hpi : Real.arccos (1 / 10 : ℝ) < Real.pi / 2 := by
          rw [← Real.arccos_zero]
          exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
        constructor <;> nlinarith [t.2.1, t.2.2]
      intro h
      have hre := congrArg Complex.re h
      simp only [mul_pow, I_sq, neg_mul, one_mul, ← Complex.ofReal_pow, Complex.neg_re,
        Complex.ofReal_re] at hre
      have h1 : 0 ≤ Real.sin (Real.arccos (1 / 10) * t) ^ 2 := sq_nonneg _
      have h2 : 0 < Real.cos (Real.arccos (1 / 10) * t) ^ 3 := pow_pos hcos_pos 3
      linarith)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact e4.symm.continuous.comp ((continuous_const.mul (by fun_prop)).prodMk (by fun_prop))
  source' := by
    apply Subtype.ext; apply Subtype.ext; apply e4.injective
    simp [x₀]
  target' := by
    apply Subtype.ext; apply Subtype.ext; apply e4.injective
    simp only [x₁, e4_mkS3K, Set.Icc.coe_one, mul_one, Prod.mk.injEq]
    constructor
    · rw [Real.sin_arccos, show (1 : ℝ) - (1 / 10 : ℝ) ^ 2 = 99 / 100 by norm_num]
    · rw [Real.cos_arccos (by norm_num) (by norm_num)]; norm_num

def pathGamma : Path x₁ x₁ where
  toFun t := mkS3K (I * √(99 / 100) * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I)) (1 / 10)
    (by
      have h1 : ‖I * (√(99 / 100) : ℂ) * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I)‖ = √(99 / 100) := by
        simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using
          congrArg (fun x => √(99 / 100) * x) (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t))
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h1, Real.sq_sqrt (by norm_num)]
      norm_num)
    (by
      intro h
      have hn := congrArg norm h
      have hexp : ‖Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I)‖ = 1 :=
        Complex.norm_exp_ofReal_mul_I _
      simp only [norm_pow, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), hexp, mul_one,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 99 / 100)] at hn
      norm_num at hn)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact e4.symm.continuous.comp ((continuous_const.mul (by fun_prop)).prodMk continuous_const)
  source' := by
    apply Subtype.ext; apply Subtype.ext; apply e4.injective
    simp [x₁]
  target' := by
    apply Subtype.ext; apply Subtype.ext; apply e4.injective
    simp only [x₁, e4_mkS3K, Set.Icc.coe_one, mul_one, Prod.mk.injEq]
    refine ⟨?_, trivial⟩
    have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * I) = 1 := by
      simpa using Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]

lemma e4_pathGamma (t : unitInterval) :
    e4 (pathGamma t).1.1 =
      (I * √(99 / 100) * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I), (1 / 10 : ℂ)) :=
  e4.apply_symm_apply _

lemma monodromy_gamma_no_fix (e : covProj ⁻¹' {x₁}) :
    isCoveringMap_covProj.monodromy ⟦pathGamma⟧ e ≠ e := by
  intro hfix
  let Γ := isCoveringMap_covProj.liftPath pathGamma e.1 (pathGamma.source.trans e.2.symm)
  have hΓ0 : Γ 0 = e.1 := isCoveringMap_covProj.liftPath_zero ..
  have hΓ1 : Γ 1 = (isCoveringMap_covProj.monodromy ⟦pathGamma⟧ e).1 := rfl
  rw [hfix, ← hΓ0] at hΓ1
  let l : unitInterval → ℂ := fun t => (Γ t).1.2
  have hl_cont : Continuous l := by unfold l; fun_prop
  have hl_eq : ∀ t, l t ^ 3 - (3 / 10 : ℂ) * l t +
      2 * (I * √(99 / 100) * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I)) = 0 := by
    intro t
    have hp := (Γ t).2
    have hcov : covProj (Γ t) = pathGamma t :=
      congr_fun (isCoveringMap_covProj.liftPath_lifts pathGamma e.1 (pathGamma.source.trans e.2.symm)) t
    change (Γ t).1.2 ^ 3 - 3 * (e4 (covProj (Γ t)).1.1).2 * (Γ t).1.2 +
      2 * (e4 (covProj (Γ t)).1.1).1 = 0 at hp
    rw [hcov, e4_pathGamma] at hp
    change l t ^ 3 - 3 * (1 / 10 : ℂ) * l t +
      2 * (I * √(99 / 100) * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I)) = 0 at hp
    linear_combination hp
  have hrt : (9 / 10 : ℝ) < √(99 / 100) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hl_bnd : ∀ t, 1 < ‖l t‖ ∧ ‖l t‖ < 2 := by
    intro t
    have heq : l t ^ 3 - (3 / 10 : ℂ) * l t =
        -(2 * (I * √(99 / 100) * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I))) := by
      linear_combination hl_eq t
    have hexp : ‖Complex.exp ((2 * ↑Real.pi * ↑(t : ℝ)) * I)‖ = 1 :=
      by simpa using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)
    have hnorm : ‖l t ^ 3 - (3 / 10 : ℂ) * l t‖ = 2 * √(99 / 100) := by
      rw [heq, norm_neg]
      simp [abs_of_nonneg (Real.sqrt_nonneg _), hexp]
    have hle : ‖l t ^ 3 - (3 / 10 : ℂ) * l t‖ ≤ ‖l t‖ ^ 3 + (3 / 10) * ‖l t‖ := by
      calc ‖l t ^ 3 - (3 / 10 : ℂ) * l t‖
          ≤ ‖l t ^ 3‖ + ‖(3 / 10 : ℂ) * l t‖ := norm_sub_le _ _
        _ = ‖l t‖ ^ 3 + (3 / 10) * ‖l t‖ := by simp [norm_pow]
    have hge : ‖l t‖ ^ 3 - (3 / 10) * ‖l t‖ ≤ ‖l t ^ 3 - (3 / 10 : ℂ) * l t‖ := by
      have := norm_sub_norm_le (l t ^ 3) ((3 / 10 : ℂ) * l t)
      simpa [norm_pow, norm_mul] using this
    constructor
    · by_contra! h1
      have hpow : ‖l t‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
      linarith
    · by_contra! h2
      have hsq : 4 ≤ ‖l t‖ ^ 2 := by nlinarith
      have : 74 / 10 ≤ ‖l t‖ ^ 3 - (3 / 10) * ‖l t‖ := by nlinarith
      have hlt : √(99 / 100) < 1 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
  let z1 : ℂ := -2 * (I * √(99 / 100))
  let q : unitInterval → ℂ := fun t =>
    l t ^ 3 / (z1 * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I))
  have hq_close : ∀ t, ‖q t - 1‖ < 1 / 3 := by
    intro t
    have hdenom_ne : z1 * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero I_ne_zero ?_)) (Complex.exp_ne_zero _)
      exact_mod_cast (show √(99 / 100) ≠ 0 by positivity)
    have hdiff : l t ^ 3 - z1 * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I) = (3 / 10 : ℂ) * l t := by
      dsimp [z1]; linear_combination hl_eq t
    rw [show q t - 1 = ((3 / 10 : ℂ) * l t) / (z1 * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I)) by
      dsimp [q]; rw [div_sub_one hdenom_ne, hdiff]]
    rw [norm_div]
    have hn1 : ‖(3 / 10 : ℂ) * l t‖ < 6 / 10 := by
      rw [norm_mul, show ‖(3 / 10 : ℂ)‖ = 3 / 10 by norm_num]
      linarith [(hl_bnd t).2]
    have hn2 : 18 / 10 < ‖z1 * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I)‖ := by
      have hexp : ‖Complex.exp ((2 * ↑Real.pi * ↑(t : ℝ)) * I)‖ = 1 :=
        by simpa using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)
      have : ‖z1 * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I)‖ = 2 * √(99 / 100) := by
        dsimp [z1]; simp [abs_of_nonneg (Real.sqrt_nonneg _), hexp]
      linarith
    rw [div_lt_iff₀ (by linarith)]
    linarith
  let v : unitInterval → ℂ := fun t =>
    (l t / l 0) * Complex.exp ((-(2 * Real.pi * (t : ℝ) / 3 : ℝ) : ℂ) * I)
  have hv_re : ∀ t, 0 < (v t ^ 3).re := by
    intro t
    have hl0 : l 0 ≠ 0 := norm_pos_iff.mp (by linarith [(hl_bnd 0).1])
    have hq0 : q 0 ≠ 0 := by
      intro h0
      have := hq_close 0
      rw [h0] at this; norm_num at this
    have hz1 : z1 ≠ 0 := by
      refine mul_ne_zero (by norm_num) (mul_ne_zero I_ne_zero ?_)
      exact_mod_cast (show √(99 / 100) ≠ 0 by positivity)
    have hv3 : v t ^ 3 = q t / q 0 := by
      have hexp : Complex.exp ((-(2 * Real.pi * (t : ℝ) / 3 : ℝ) : ℂ) * I) ^ 3 =
          (Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I))⁻¹ := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
        congr 1; push_cast; ring
      dsimp [v, q]
      rw [mul_pow, div_pow, hexp]
      simp only [Set.Icc.coe_zero, mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      field_simp [hl0, hz1, Complex.exp_ne_zero]
    rw [hv3]
    have hdiv : (q t / q 0).re = (q t * starRingEnd ℂ (q 0)).re / Complex.normSq (q 0) := by
      rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.re_mul_ofReal, div_eq_mul_inv]
    rw [hdiv]
    refine div_pos ?_ (Complex.normSq_pos.mpr hq0)
    have ha : ‖q t - 1‖ < 1 / 3 := hq_close t
    have hb : ‖q 0 - 1‖ < 1 / 3 := hq_close 0
    have hst : ‖(q t - 1) * starRingEnd ℂ (q 0 - 1)‖ < 1 / 9 := by
      rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg (q t - 1), norm_nonneg (q 0 - 1)]
    have hre1 : -1 / 3 < (q t - 1).re := by linarith [abs_le.mp (abs_re_le_norm (q t - 1))]
    have hre2 : -1 / 3 < (q 0 - 1).re := by linarith [abs_le.mp (abs_re_le_norm (q 0 - 1))]
    have hre3 : -1 / 9 < ((q t - 1) * starRingEnd ℂ (q 0 - 1)).re := by
      linarith [abs_le.mp (abs_re_le_norm ((q t - 1) * starRingEnd ℂ (q 0 - 1)))]
    have hid : q t * starRingEnd ℂ (q 0) =
        1 + (q t - 1) + starRingEnd ℂ (q 0 - 1) + (q t - 1) * starRingEnd ℂ (q 0 - 1) := by
      simp only [map_sub, map_one]; ring
    rw [hid]
    simp only [Complex.add_re, Complex.one_re, Complex.conj_re]
    linarith
  let g : ℝ → ℂ := fun t => if ht : t ∈ Set.Icc (0 : ℝ) 1 then v ⟨t, ht⟩ else 1
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Set.Icc (0 : ℝ) 1).domRestrict g = v := by
      funext t; dsimp [Set.domRestrict, g]; split_ifs with h
      · rfl
      · exact (h t.2).elim
    rw [this]
    unfold v; fun_prop
  let h : ℝ → ℝ := fun t => (g t).re - (1 / 2) * ‖g t‖
  have hh_cont : ContinuousOn h (Set.Icc 0 1) :=
    (Complex.continuous_re.comp_continuousOn hg_cont).sub
      (continuousOn_const.mul (continuous_norm.comp_continuousOn hg_cont))
  have hh0 : 0 < h 0 := by
    have hl0 : l 0 ≠ 0 := norm_pos_iff.mp (by linarith [(hl_bnd 0).1])
    have hv0 : v 0 = 1 := by simp [v, hl0]
    simp [h, g, hv0]
    norm_num
  have hh1 : h 1 < 0 := by
    have hl1 : l 1 = l 0 := congrArg (fun p => p.1.2) hΓ1
    have hl0 : l 0 ≠ 0 := norm_pos_iff.mp (by linarith [(hl_bnd 0).1])
    have hv1 : v 1 = Complex.exp ((-(2 * Real.pi / 3) : ℝ) * I) := by
      simp [v, hl1, div_self hl0]
    have hre1 : (v 1).re = -1 / 2 := by
      rw [hv1, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
        show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    have hn1 : ‖v 1‖ = 1 := by
      rw [hv1]
      exact Complex.norm_exp_ofReal_mul_I _
    have hg1 : g 1 = v 1 := dif_pos (Set.right_mem_Icc.mpr zero_le_one)
    dsimp [h]
    rw [hg1, hre1, hn1]
    norm_num
  have hzero : (0 : ℝ) ∈ Set.Icc (h 1) (h 0) := ⟨hh1.le, hh0.le⟩
  obtain ⟨t, ht, hht⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hh_cont hzero
  have hvt : (v ⟨t, ht⟩).re = (1 / 2) * ‖v ⟨t, ht⟩‖ := by
    simp only [h, g, dif_pos ht] at hht
    linarith
  have hcube0 : ((v ⟨t, ht⟩) ^ 3).re = -‖v ⟨t, ht⟩‖ ^ 3 := by
    set w := v ⟨t, ht⟩
    have hid : (w ^ 3).re = w.re * (4 * w.re ^ 2 - 3 * ‖w‖ ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [pow_succ, Complex.mul_re, Complex.mul_im]
      ring
    rw [hid, hvt]
    ring
  have hpos := hv_re ⟨t, ht⟩
  have hnonneg : 0 ≤ ‖v ⟨t, ht⟩‖ ^ 3 := pow_nonneg (norm_nonneg _) 3
  linarith

def pathBeta : Path x₀ x₀ := pathP.trans (pathGamma.trans pathP.symm)

theorem pi1_S3K_noncomm :
    (FundamentalGroup.fromPath ⟦pathAlpha⟧) * (FundamentalGroup.fromPath ⟦pathBeta⟧) ≠
    (FundamentalGroup.fromPath ⟦pathBeta⟧) * (FundamentalGroup.fromPath ⟦pathAlpha⟧) := by
  intro heq
  let perm := isCoveringMap_covProj.monodromyPerm x₀
  have hperm := congrArg perm heq
  simp only [map_mul] at hperm
  let α := perm (FundamentalGroup.fromPath ⟦pathAlpha⟧)
  let β := perm (FundamentalGroup.fromPath ⟦pathBeta⟧)
  have hfix : α (β e₀) = β e₀ := by
    have h1 : (α * β) e₀ = (β * α) e₀ := congrFun (congrArg Equiv.toFun hperm) e₀
    change α (β e₀) = β (α e₀) at h1
    have hα0 : α e₀ = e₀ := (monodromy_alpha_eq_iff e₀).mpr rfl
    rwa [hα0] at h1
  have hβ0 : β e₀ = e₀ := (monodromy_alpha_eq_iff (β e₀)).mp hfix
  have hβ_eq : β e₀ =
      isCoveringMap_covProj.monodromy ⟦pathP.symm⟧
        (isCoveringMap_covProj.monodromy ⟦pathGamma⟧
          (isCoveringMap_covProj.monodromy ⟦pathP⟧ e₀)) := by
    change isCoveringMap_covProj.monodromy ⟦pathP.trans (pathGamma.trans pathP.symm)⟧ e₀ = _
    simp [Path.Homotopic.Quotient.mk_trans, IsCoveringMap.monodromy_trans_apply]
  have hinv := congrArg (isCoveringMap_covProj.monodromy ⟦pathP⟧) (hβ0.symm.trans hβ_eq)
  have hid : ∀ u : covProj ⁻¹' {x₁},
      isCoveringMap_covProj.monodromy (⟦pathP⟧ : Path.Homotopic.Quotient x₀ x₁)
        (isCoveringMap_covProj.monodromy (⟦pathP.symm⟧ : Path.Homotopic.Quotient x₁ x₀) u) = u := by
    intro u
    let q1 : Path.Homotopic.Quotient x₁ x₀ := ⟦pathP.symm⟧
    let q2 : Path.Homotopic.Quotient x₀ x₁ := ⟦pathP⟧
    rw [← IsCoveringMap.monodromy_trans_apply isCoveringMap_covProj q1 q2 u]
    have htr : Path.Homotopic.Quotient.trans q1 q2 = Path.Homotopic.Quotient.refl x₁ := by
      let g2 : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x₁ := q2
      exact CategoryTheory.Groupoid.inv_comp g2
    have hrefl : isCoveringMap_covProj.monodromy (Path.Homotopic.Quotient.refl x₁) u = u := by
      rw [IsCoveringMap.monodromy_refl]; rfl
    exact (congrArg (fun q => isCoveringMap_covProj.monodromy q u) htr).trans hrefl
  rw [hid] at hinv
  exact monodromy_gamma_no_fix _ hinv.symm
open scoped Manifold ContDiff
lemma exists_r0 : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧ r₀ ^ 6 + r₀ ^ 4 = 1 := by
  have hc : ContinuousOn (fun r : ℝ => r ^ 6 + r ^ 4) (Set.Icc 0 1) := by fun_prop
  have h1 : (1 : ℝ) ∈ Set.Icc ((0 : ℝ) ^ 6 + 0 ^ 4) (1 ^ 6 + 1 ^ 4) := by norm_num
  obtain ⟨r₀, hr₀, heq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc h1
  refine ⟨r₀, ?_, ?_, heq⟩
  · refine lt_of_le_of_ne hr₀.1 ?_
    intro h0; rw [← h0] at heq; norm_num at heq
  · refine lt_of_le_of_ne hr₀.2 ?_
    intro h1'; rw [h1'] at heq; norm_num at heq

def r₀ : ℝ := exists_r0.choose
lemma hr₀_pos : 0 < r₀ := exists_r0.choose_spec.1
lemma hr₀_lt_one : r₀ < 1 := exists_r0.choose_spec.2.1
lemma hr₀_eq : r₀ ^ 6 + r₀ ^ 4 = 1 := exists_r0.choose_spec.2.2

def v₀ : EuclideanSpace ℝ (Fin 4) := e4.symm ((r₀ ^ 3 : ℝ), (r₀ ^ 2 : ℝ))
lemma hv₀_norm : ‖v₀‖ = 1 := by
  have hsq : ‖v₀‖ ^ 2 = 1 := by
    rw [e4_norm_sq, v₀, e4.apply_symm_apply]
    simp only [Complex.normSq_ofReal]
    linear_combination hr₀_eq
  nlinarith [norm_nonneg v₀]

abbrev V₃ := (ℝ ∙ v₀)ᗮ

def uFn (s : ℝ) : ℂ := (r₀ : ℂ) * ((s - I) * (s + I)⁻¹)

lemma add_I_ne_zero (s : ℝ) : (s : ℂ) + I ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him

lemma uFn_norm (s : ℝ) : ‖uFn s‖ = r₀ := by
  rw [uFn, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos, norm_mul, norm_inv]
  have hn : ‖(s : ℂ) - I‖ = ‖(s : ℂ) + I‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
  rw [hn, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (add_I_ne_zero s)), mul_one]

lemma uFn_zero : uFn 0 = -r₀ := by
  simp [uFn]

lemma uFn_ne_r0 (s : ℝ) : uFn s ≠ r₀ := by
  intro h
  have h1 : (s - I) * (s + I)⁻¹ = (1 : ℂ) := by
    apply mul_left_cancel₀ (by exact_mod_cast hr₀_pos.ne' : (r₀ : ℂ) ≠ 0)
    simpa [uFn] using h
  rw [← div_eq_mul_inv, div_eq_one_iff_eq (add_I_ne_zero s)] at h1
  have him := congrArg Complex.im h1
  simp at him
  norm_num at him

lemma uFn_inj : Function.Injective uFn := by
  intro s₁ s₂ h
  have h1 : ((s₁ : ℂ) - I) / (s₁ + I) = ((s₂ : ℂ) - I) / (s₂ + I) := by
    apply mul_left_cancel₀ (by exact_mod_cast hr₀_pos.ne' : (r₀ : ℂ) ≠ 0)
    simpa [uFn, div_eq_mul_inv] using h
  rw [div_eq_div_iff (add_I_ne_zero s₁) (add_I_ne_zero s₂)] at h1
  have h2 : (2 : ℂ) * I * (s₁ - s₂) = 0 := by linear_combination h1
  have h3 : (s₁ : ℂ) - s₂ = 0 := by
    rcases mul_eq_zero.mp h2 with h0 | h0
    · exfalso; exact mul_ne_zero (by norm_num) I_ne_zero h0
    · exact h0
  exact_mod_cast sub_eq_zero.mp h3

lemma uFn_surj {w : ℂ} (hw : ‖w‖ = r₀) (hne : w ≠ r₀) : ∃ s : ℝ, uFn s = w := by
  let z := w / r₀
  have hzr : (r₀ : ℂ) ≠ 0 := by exact_mod_cast hr₀_pos.ne'
  have hz1 : ‖z‖ = 1 := by
    rw [norm_div, hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos, div_self hr₀_pos.ne']
  have hzne : z ≠ 1 := by
    intro h1; apply hne; rw [← mul_one w, ← div_mul_cancel₀ w hzr]; simp [z, h1]
  have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hns : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz1, one_pow]
    rw [Complex.normSq_apply] at hns
    linarith
  have hden : (1 : ℝ) - z.re ≠ 0 := by
    intro h0
    have hre : z.re = 1 := (sub_eq_zero.mp h0).symm
    rw [hre, one_pow] at hzsq
    have him : z.im = 0 := by nlinarith
    apply hzne; apply Complex.ext <;> simp [hre, him]
  let s : ℝ := -z.im / (1 - z.re)
  refine ⟨s, ?_⟩
  rw [uFn, ← div_eq_mul_inv, show w = r₀ * z by dsimp [z]; exact (mul_div_cancel₀ w hzr).symm]
  congr 1
  rw [div_eq_iff (add_I_ne_zero s)]
  apply Complex.ext
  · simp only [sub_re, ofReal_re, I_re, sub_zero, mul_re, add_re, add_im, ofReal_im, I_im, zero_add]
    dsimp [s]
    field_simp [hden]
    ring
  · simp only [sub_im, ofReal_im, I_im, zero_sub, mul_im, add_re, ofReal_re, I_re, add_zero,
      add_im, zero_add]
    dsimp [s]
    field_simp [hden]
    linear_combination hzsq

def pCurve (s : ℝ) : EuclideanSpace ℝ (Fin 4) := e4.symm (uFn s ^ 3, uFn s ^ 2)

lemma pCurve_mem_S3 (s : ℝ) : pCurve s ∈ S3 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖pCurve s‖ ^ 2 = 1 := by
    rw [pCurve, e4_norm_sq, e4.apply_symm_apply, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      norm_pow, norm_pow, uFn_norm]
    linear_combination hr₀_eq
  nlinarith [norm_nonneg (pCurve s)]

lemma pCurve_ne_v0 (s : ℝ) : pCurve s ≠ v₀ := by
  intro h
  have h1 := congrArg e4 h
  simp only [pCurve, v₀, e4.apply_symm_apply, Prod.mk.injEq] at h1
  have hu0 : uFn s ≠ 0 := norm_ne_zero_iff.mp (by rw [uFn_norm]; exact hr₀_pos.ne')
  have hu : uFn s = r₀ := by
    calc uFn s = uFn s ^ 3 / uFn s ^ 2 := by field_simp [hu0]
      _ = (r₀ : ℂ) ^ 3 / (r₀ : ℂ) ^ 2 := by push_cast at h1; rw [h1.1, h1.2]
      _ = r₀ := by field_simp [show (r₀ : ℂ) ≠ 0 by exact_mod_cast hr₀_pos.ne']
  exact uFn_ne_r0 s hu

lemma pCurve_range :
    Set.range pCurve = { x : EuclideanSpace ℝ (Fin 4) | x ∈ S3 ∧ (e4 x).1 ^ 2 = (e4 x).2 ^ 3 ∧ x ≠ v₀ } := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨pCurve_mem_S3 s, ?_, pCurve_ne_v0 s⟩
    simp only [pCurve, e4.apply_symm_apply]
    ring
  · rintro ⟨hxS, hzw, hxv⟩
    set z := (e4 x).1
    set w := (e4 x).2
    have hnorm : Complex.normSq z + Complex.normSq w = 1 := by
      rw [← e4_norm_sq, mem_sphere_zero_iff_norm.mp hxS, one_pow]
    have hw0 : w ≠ 0 := by
      intro h0
      have hz0 : z = 0 := by
        rw [h0, zero_pow (by norm_num)] at hzw
        exact sq_eq_zero_iff.mp hzw
      rw [hz0, h0] at hnorm; norm_num at hnorm
    let c := z / w
    have hc2 : c ^ 2 = w := by
      dsimp [c]; rw [div_pow, hzw]; field_simp [hw0]
    have hc3 : c ^ 3 = z := by
      calc c ^ 3 = c * c ^ 2 := by ring
        _ = (z / w) * w := by rw [hc2]
        _ = z := div_mul_cancel₀ z hw0
    have hcnorm : ‖c‖ = r₀ := by
      have h1 : ‖c‖ ^ 6 + ‖c‖ ^ 4 = 1 := by
        rw [Complex.normSq_eq_norm_sq z, Complex.normSq_eq_norm_sq w] at hnorm
        rw [← hc3, ← hc2, norm_pow, norm_pow] at hnorm
        linear_combination hnorm
      have hdiff : (‖c‖ ^ 2 - r₀ ^ 2) * (‖c‖ ^ 4 + ‖c‖ ^ 2 * r₀ ^ 2 + r₀ ^ 4 + ‖c‖ ^ 2 + r₀ ^ 2) = 0 := by
        linear_combination h1 - hr₀_eq
      rcases mul_eq_zero.mp hdiff with h0 | hpos
      · have : ‖c‖ ^ 2 = r₀ ^ 2 := sub_eq_zero.mp h0
        nlinarith [norm_nonneg c, hr₀_pos]
      · exfalso
        have hr2 : 0 < r₀ ^ 2 := sq_pos_of_pos hr₀_pos
        nlinarith [sq_nonneg (‖c‖ ^ 2), hr2]
    have hcne : c ≠ r₀ := by
      intro hcr
      apply hxv; apply e4.injective
      change (z, w) = e4 v₀
      rw [v₀, e4.apply_symm_apply, ← hc3, ← hc2, hcr]
      push_cast; rfl
    obtain ⟨s, hs⟩ := uFn_surj hcnorm hcne
    refine ⟨s, ?_⟩
    apply e4.injective
    simp only [pCurve, e4.apply_symm_apply, hs, hc3, hc2]
    rfl

def gammaTilde (s : ℝ) : V₃ := stereoToFun v₀ (pCurve s) - stereoToFun v₀ (pCurve 0)

lemma contDiff_uFn : ContDiff ℝ ∞ uFn := by
  unfold uFn
  have h1 : ContDiff ℝ ∞ (fun s : ℝ => (s : ℂ) - I) :=
    (Complex.ofRealCLM.contDiff).sub contDiff_const
  have h2 : ContDiff ℝ ∞ (fun s : ℝ => (s : ℂ) + I) :=
    (Complex.ofRealCLM.contDiff).add contDiff_const
  exact contDiff_const.mul (h1.mul (h2.inv add_I_ne_zero))

lemma contDiff_pCurve : ContDiff ℝ ∞ pCurve := by
  unfold pCurve
  exact e4.symm.contDiff.comp ((contDiff_uFn.pow 3).prodMk (contDiff_uFn.pow 2))

lemma contDiff_gammaTilde : ContDiff ℝ ∞ gammaTilde := by
  have h1 : ContDiff ℝ ∞ (fun s => stereoToFun v₀ (pCurve s)) := by
    refine contDiffOn_stereoToFun.comp_contDiff contDiff_pCurve fun s => ?_
    intro h
    have hlt : innerSL ℝ v₀ (pCurve s) < 1 :=
      (inner_lt_one_iff_real_of_norm_eq_one hv₀_norm (mem_sphere_zero_iff_norm.mp (pCurve_mem_S3 s))).mpr
        (pCurve_ne_v0 s).symm
    exact hlt.ne h
  exact h1.sub contDiff_const

lemma gammaTilde_inj : Function.Injective gammaTilde := by
  intro s₁ s₂ h
  have hs : stereoToFun v₀ (pCurve s₁) = stereoToFun v₀ (pCurve s₂) := sub_left_inj.mp h
  have hl := congrArg (stereoInvFun hv₀_norm) hs
  rw [stereo_left_inv hv₀_norm (x := ⟨pCurve s₁, pCurve_mem_S3 s₁⟩) (pCurve_ne_v0 s₁),
    stereo_left_inv hv₀_norm (x := ⟨pCurve s₂, pCurve_mem_S3 s₂⟩) (pCurve_ne_v0 s₂)] at hl
  have hp : pCurve s₁ = pCurve s₂ := congrArg Subtype.val hl
  have he := congrArg e4 hp
  simp only [pCurve, e4.apply_symm_apply, Prod.mk.injEq] at he
  have hu0 : uFn s₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [uFn_norm]; exact hr₀_pos.ne')
  have hu : uFn s₁ = uFn s₂ := by
    calc uFn s₁ = uFn s₁ ^ 3 / uFn s₁ ^ 2 := by field_simp [hu0]
      _ = uFn s₂ ^ 3 / uFn s₂ ^ 2 := by rw [he.1, he.2]
      _ = uFn s₂ := by
        have hu0' : uFn s₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [uFn_norm]; exact hr₀_pos.ne')
        field_simp [hu0']
  exact uFn_inj hu

def homeoS3K : S3K ≃ₜ ↥((Set.range gammaTilde)ᶜ) :=
  let c₀ := stereoToFun v₀ (pCurve 0)
  have hmem_dom : ∀ x : S3K, innerSL ℝ v₀ x.1.1 ≠ 1 := fun x => by
    have hxne : x.1.1 ≠ v₀ := by
      intro h
      have hbad : (e4 x.1.1).1 ^ 2 = (e4 x.1.1).2 ^ 3 := by
        rw [h, v₀, e4.apply_symm_apply]; push_cast; ring
      exact x.2 hbad
    have hlt := (inner_lt_one_iff_real_of_norm_eq_one hv₀_norm (mem_sphere_zero_iff_norm.mp x.1.2)).mpr hxne.symm
    exact hlt.ne
  have hinv_mem : ∀ y : ↥((Set.range gammaTilde)ᶜ),
      ((stereoInvFun hv₀_norm (y.1 + c₀)).1 ∈
        { x : EuclideanSpace ℝ (Fin 4) | x ∈ S3 ∧ (e4 x).1 ^ 2 ≠ (e4 x).2 ^ 3 }) := by
    intro y
    refine ⟨(stereoInvFun hv₀_norm (y.1 + c₀)).2, ?_⟩
    intro heq
    have hne : (stereoInvFun hv₀_norm (y.1 + c₀)).1 ≠ v₀ :=
      Subtype.coe_ne_coe.mpr (stereoInvFun_ne_north_pole hv₀_norm (y.1 + c₀))
    have hmem : (stereoInvFun hv₀_norm (y.1 + c₀)).1 ∈ Set.range pCurve := by
      rw [pCurve_range]; exact ⟨(stereoInvFun hv₀_norm (y.1 + c₀)).2, heq, hne⟩
    obtain ⟨s, hs⟩ := hmem
    apply y.2
    refine ⟨s, ?_⟩
    have hst := congrArg (stereoToFun v₀) hs.symm
    rw [stereo_right_inv hv₀_norm (y.1 + c₀)] at hst
    change stereoToFun v₀ (pCurve s) - c₀ = y.1
    rw [← hst]; abel
  { toFun := fun x => ⟨stereoToFun v₀ x.1.1 - c₀, by
      rintro ⟨s, hs⟩
      have hst : stereoToFun v₀ x.1.1 = stereoToFun v₀ (pCurve s) := by
        have := congrArg (· + c₀) hs
        simpa [gammaTilde, c₀] using this.symm
      have hl := congrArg (stereoInvFun hv₀_norm) hst
      rw [stereo_left_inv hv₀_norm (x := x.1) (by
        intro h; apply x.2; rw [h, v₀, e4.apply_symm_apply]; push_cast; ring),
        stereo_left_inv hv₀_norm (x := ⟨pCurve s, pCurve_mem_S3 s⟩) (pCurve_ne_v0 s)] at hl
      have hp : x.1.1 = pCurve s := congrArg Subtype.val hl
      apply x.2
      rw [hp, pCurve, e4.apply_symm_apply]; ring⟩
    invFun := fun y => ⟨⟨(stereoInvFun hv₀_norm (y.1 + c₀)).1, (hinv_mem y).1⟩, (hinv_mem y).2⟩
    left_inv := fun x => by
      apply Subtype.ext; apply Subtype.ext
      have h1 : (stereoToFun v₀ x.1.1 - c₀) + c₀ = stereoToFun v₀ x.1.1 := sub_add_cancel _ _
      simp only [h1]
      exact congrArg Subtype.val (stereo_left_inv hv₀_norm (x := x.1) (by
        intro h; apply x.2; rw [h, v₀, e4.apply_symm_apply]; push_cast; ring))
    right_inv := fun y => by
      apply Subtype.ext
      simp only [stereo_right_inv hv₀_norm (y.1 + c₀)]
      abel
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine Continuous.sub ?_ continuous_const
      exact continuousOn_stereoToFun.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        (fun x => hmem_dom x)
    continuous_invFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact continuous_subtype_val.comp ((continuous_stereoInvFun hv₀_norm).comp (continuous_subtype_val.add continuous_const)) }

def hUFn (s : ℝ) : ℂ := (2 * r₀ : ℂ) * ((s : ℂ) + I)⁻¹

lemma uFn_sub_zero (s : ℝ) : uFn s - uFn 0 = (s : ℂ) * hUFn s := by
  rw [uFn, uFn_zero, hUFn]
  field_simp [add_I_ne_zero s]
  ring

def dpFn (s : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  e4.symm (hUFn s * (uFn s ^ 2 - (r₀ : ℂ) * uFn s + (r₀ : ℂ) ^ 2), hUFn s * (uFn s - (r₀ : ℂ)))

lemma pCurve_sub_zero (s : ℝ) : pCurve s - pCurve 0 = s • dpFn s := by
  apply e4.injective
  rw [map_sub, map_smul, pCurve, pCurve, dpFn, e4.apply_symm_apply, e4.apply_symm_apply,
    e4.apply_symm_apply]
  have hu : uFn s - (-r₀) = (s : ℂ) * hUFn s := by
    rw [← uFn_zero]; exact uFn_sub_zero s
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
  · calc uFn s ^ 3 - uFn 0 ^ 3
        = (uFn s - (-r₀)) * (uFn s ^ 2 - r₀ * uFn s + r₀ ^ 2) := by rw [uFn_zero]; ring
      _ = (s : ℂ) * (hUFn s * (uFn s ^ 2 - r₀ * uFn s + r₀ ^ 2)) := by rw [hu]; ring
  · calc uFn s ^ 2 - uFn 0 ^ 2
        = (uFn s - (-r₀)) * (uFn s - r₀) := by rw [uFn_zero]; ring
      _ = (s : ℂ) * (hUFn s * (uFn s - r₀)) := by rw [hu]; ring

def denomFn (s : ℝ) : ℝ := 1 - innerSL ℝ v₀ (pCurve s)

lemma denomFn_pos (s : ℝ) : 0 < denomFn s := by
  have hlt : innerSL ℝ v₀ (pCurve s) < 1 :=
    (inner_lt_one_iff_real_of_norm_eq_one hv₀_norm (mem_sphere_zero_iff_norm.mp (pCurve_mem_S3 s))).mpr
      (pCurve_ne_v0 s).symm
  unfold denomFn; linarith

def gFn (s : ℝ) : V₃ :=
  (2 / denomFn s) • V₃.orthogonalProjectionOnto (dpFn s) +
  (2 * innerSL ℝ v₀ (dpFn s) / (denomFn s * denomFn 0)) • V₃.orthogonalProjectionOnto (pCurve 0)

lemma smul_gFn (s : ℝ) : s • gFn s = gammaTilde s := by
  have hden : denomFn 0 - denomFn s = s * innerSL ℝ v₀ (dpFn s) := by
    simp only [denomFn]
    have h1 : innerSL ℝ v₀ (pCurve s) - innerSL ℝ v₀ (pCurve 0) = s * innerSL ℝ v₀ (dpFn s) := by
      rw [← map_sub, pCurve_sub_zero, map_smul, smul_eq_mul]
    linarith
  have hproj : V₃.orthogonalProjectionOnto (pCurve s) - V₃.orthogonalProjectionOnto (pCurve 0) =
      s • V₃.orthogonalProjectionOnto (dpFn s) := by
    rw [← map_sub, pCurve_sub_zero, map_smul]
  have hd0 : denomFn 0 ≠ 0 := (denomFn_pos 0).ne'
  have hds : denomFn s ≠ 0 := (denomFn_pos s).ne'
  calc s • gFn s
      = (s * (2 / denomFn s)) • V₃.orthogonalProjectionOnto (dpFn s) +
          (s * (2 * innerSL ℝ v₀ (dpFn s) / (denomFn s * denomFn 0))) •
            V₃.orthogonalProjectionOnto (pCurve 0) := by
          simp only [gFn, smul_add, smul_smul]
    _ = (2 / denomFn s) • (s • V₃.orthogonalProjectionOnto (dpFn s)) +
          ((2 * (denomFn 0 - denomFn s)) / (denomFn s * denomFn 0)) •
            V₃.orthogonalProjectionOnto (pCurve 0) := by
          congr 1
          · rw [smul_smul, mul_comm s (2 / denomFn s)]
          · congr 1; calc s * (2 * innerSL ℝ v₀ (dpFn s) / (denomFn s * denomFn 0))
                = 2 * (s * innerSL ℝ v₀ (dpFn s)) / (denomFn s * denomFn 0) := by ring
              _ = 2 * (denomFn 0 - denomFn s) / (denomFn s * denomFn 0) := by rw [← hden]
    _ = (2 / denomFn s) • (V₃.orthogonalProjectionOnto (pCurve s) -
            V₃.orthogonalProjectionOnto (pCurve 0)) +
          (2 / denomFn s - 2 / denomFn 0) • V₃.orthogonalProjectionOnto (pCurve 0) := by
          rw [hproj]
          congr 2
          field_simp [hd0, hds]
    _ = (2 / denomFn s) • V₃.orthogonalProjectionOnto (pCurve s) -
          (2 / denomFn 0) • V₃.orthogonalProjectionOnto (pCurve 0) := by
          rw [smul_sub, sub_smul]; abel
    _ = gammaTilde s := rfl

lemma contDiff_gFn : ContDiff ℝ ∞ gFn := by
  have hhu : ContDiff ℝ ∞ hUFn := by
    unfold hUFn
    exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.add contDiff_const).inv add_I_ne_zero)
  have hdp : ContDiff ℝ ∞ dpFn := by
    unfold dpFn
    exact e4.symm.contDiff.comp
      ((hhu.mul (((contDiff_uFn.pow 2).sub (contDiff_const.mul contDiff_uFn)).add contDiff_const)).prodMk
        (hhu.mul (contDiff_uFn.sub contDiff_const)))
  have hden : ContDiff ℝ ∞ denomFn := by
    unfold denomFn
    exact contDiff_const.sub ((innerSL ℝ v₀).contDiff.comp contDiff_pCurve)
  unfold gFn
  have h1 : ContDiff ℝ ∞ (fun s => 2 / denomFn s) :=
    contDiff_const.div hden (fun s => (denomFn_pos s).ne')
  have h2 : ContDiff ℝ ∞ (fun s => 2 * innerSL ℝ v₀ (dpFn s) / (denomFn s * denomFn 0)) :=
    (contDiff_const.mul ((innerSL ℝ v₀).contDiff.comp hdp)).div (hden.mul contDiff_const)
      (fun s => mul_ne_zero (denomFn_pos s).ne' (denomFn_pos 0).ne')
  exact (h1.smul (V₃.orthogonalProjectionOnto.contDiff.comp hdp)).add
    (h2.smul contDiff_const)

lemma deriv_pCurve_ne_zero (s : ℝ) : deriv pCurve s ≠ 0 := by
  let u' : ℂ := (r₀ : ℂ) * (2 * I / ((s : ℂ) + I) ^ 2)
  have hu_deriv : HasDerivAt uFn u' s := by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) - I) 1 s := by
      exact ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := s)).sub (hasDerivAt_const s I)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) + I) 1 s := by
      exact ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := s)).add (hasDerivAt_const s I)).congr_deriv (by simp)
    have hdiv := h1.mul (h2.inv (add_I_ne_zero s))
    have hmul := (hasDerivAt_const s (r₀ : ℂ)).mul hdiv
    refine hmul.congr_deriv ?_
    dsimp [u']
    field_simp [add_I_ne_zero s]
    ring
  have hp_deriv : HasDerivAt pCurve (e4.symm (3 * uFn s ^ 2 * u', 2 * uFn s * u')) s := by
    have h2 : HasDerivAt (fun x : ℝ => uFn x * uFn x) (u' * uFn s + uFn s * u') s :=
      hu_deriv.mul hu_deriv
    have h3 : HasDerivAt (fun x : ℝ => uFn x * uFn x * uFn x)
        ((u' * uFn s + uFn s * u') * uFn s + uFn s * uFn s * u') s :=
      h2.mul hu_deriv
    have h3' : HasDerivAt (fun x : ℝ => uFn x ^ 3) (3 * uFn s ^ 2 * u') s := by
      convert h3 using 1
      · funext x; ring
      · ring
    have h2' : HasDerivAt (fun x : ℝ => uFn x ^ 2) (2 * uFn s * u') s := by
      convert h2 using 1
      · funext x; ring
      · ring
    exact e4.symm.hasFDerivAt.comp_hasDerivAt s (h3'.prodMk h2')
  rw [hp_deriv.deriv]
  intro h0
  have h1 := congrArg (fun p => (e4 p).2) h0
  simp only [e4.apply_symm_apply, map_zero, Prod.snd_zero] at h1
  have hu0 : uFn s ≠ 0 := norm_ne_zero_iff.mp (by rw [uFn_norm]; exact hr₀_pos.ne')
  have hu'0 : u' ≠ 0 := by
    dsimp [u']
    refine mul_ne_zero (by exact_mod_cast hr₀_pos.ne') (div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
      (pow_ne_zero 2 (add_I_ne_zero s)))
  exact mul_ne_zero (mul_ne_zero (by norm_num) hu0) hu'0 h1

lemma deriv_gammaTilde_ne_zero (s : ℝ) : deriv gammaTilde s ≠ 0 := by
  let c₀ := stereoToFun v₀ (pCurve 0)
  let G : V₃ → EuclideanSpace ℝ (Fin 4) := fun w => stereoInvFunAux v₀ ((w : EuclideanSpace ℝ (Fin 4)) + c₀)
  have hG_comp : ∀ u : ℝ, G (gammaTilde u) = pCurve u := fun u => by
    simp only [G, gammaTilde, c₀, Submodule.coe_sub, sub_add_cancel]
    exact congrArg Subtype.val (stereo_left_inv hv₀_norm (x := ⟨pCurve u, pCurve_mem_S3 u⟩) (pCurve_ne_v0 u))
  have hG_cd : ContDiff ℝ ∞ G := by
    unfold G
    exact contDiff_stereoInvFunAux.comp (V₃.subtypeL.contDiff.add contDiff_const)
  have hG_diff : HasFDerivAt G (fderiv ℝ G (gammaTilde s)) (gammaTilde s) :=
    (hG_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hgt_diff : DifferentiableAt ℝ gammaTilde s :=
    (contDiff_gammaTilde.differentiable (by simp)).differentiableAt
  have hcomp_deriv : HasDerivAt (G ∘ gammaTilde) ((fderiv ℝ G (gammaTilde s)) (deriv gammaTilde s)) s :=
    hG_diff.comp_hasDerivAt s hgt_diff.hasDerivAt
  have heq_fn : G ∘ gammaTilde = pCurve := funext hG_comp
  rw [heq_fn] at hcomp_deriv
  intro h0
  have hdp : deriv pCurve s = 0 := by
    rw [hcomp_deriv.deriv, h0, map_zero]
  exact deriv_pCurve_ne_zero s hdp

lemma gFn_zero_ne_zero : gFn 0 ≠ 0 := by
  intro h0
  have hcoord : ∀ i : Fin 4, (gFn 0 : EuclideanSpace ℝ (Fin 4)) i = ((deriv gammaTilde (0 : ℝ) : V₃) : EuclideanSpace ℝ (Fin 4)) i := by
    intro i
    let fi : ℝ → ℝ := fun s => ((EuclideanSpace.proj i).comp V₃.subtypeL) (gFn s)
    have hfi_cd : ContDiff ℝ ∞ fi := ((EuclideanSpace.proj i).comp V₃.subtypeL).contDiff.comp contDiff_gFn
    have h1 : HasDerivAt (fun s : ℝ => s * fi s) (fi 0) 0 := by
      have hmul := (hasDerivAt_id (0 : ℝ)).mul (hfi_cd.differentiable (by simp)).differentiableAt.hasDerivAt
      exact hmul.congr_deriv (by simp)
    have hgt : (fun s : ℝ => s * fi s) = fun s => (gammaTilde s : EuclideanSpace ℝ (Fin 4)) i := by
      funext s
      have hs := congrArg (fun v : V₃ => (v : EuclideanSpace ℝ (Fin 4)) i) (smul_gFn s)
      simpa [fi] using hs
    rw [hgt] at h1
    have h2 : HasDerivAt (fun s => (gammaTilde s : EuclideanSpace ℝ (Fin 4)) i)
        ((EuclideanSpace.proj i) (V₃.subtypeL (deriv gammaTilde 0))) 0 :=
      ((EuclideanSpace.proj i).comp V₃.subtypeL).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (contDiff_gammaTilde.differentiable (by simp)).differentiableAt.hasDerivAt
    exact h1.unique h2
  have heq : (gFn 0 : EuclideanSpace ℝ (Fin 4)) = ((deriv gammaTilde (0 : ℝ) : V₃) : EuclideanSpace ℝ (Fin 4)) := by
    ext i; exact hcoord i
  rw [h0, ZeroMemClass.coe_zero] at heq
  exact deriv_gammaTilde_ne_zero 0 (V₃.subtype_injective heq.symm)

lemma gFn_lower_bound : ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, c ≤ ‖gFn s‖ := by
  let w : ℝ → V₃ := fun s => stereoToFun v₀ (pCurve s)
  have hnorm_id : ∀ s : ℝ, (‖w s‖ ^ 2 + 4) * ‖pCurve s - v₀‖ ^ 2 = 16 := fun s => by
    have hinv : (stereoInvFun hv₀_norm (w s) : EuclideanSpace ℝ (Fin 4)) = pCurve s :=
      congrArg Subtype.val (stereo_left_inv hv₀_norm (x := ⟨pCurve s, pCurve_mem_S3 s⟩) (pCurve_ne_v0 s))
    have hhw : inner ℝ v₀ (w s : EuclideanSpace ℝ (Fin 4)) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (w s).2
    have hinner : inner ℝ v₀ (pCurve s) = (‖w s‖ ^ 2 - 4) / (‖w s‖ ^ 2 + 4) := by
      rw [← hinv, stereoInvFun_apply, inner_smul_right, inner_add_right,
        inner_smul_right, inner_smul_right, hhw, mul_zero, zero_add, real_inner_self_eq_norm_mul_norm,
        hv₀_norm, mul_one, mul_one]
      have hpos : 0 < ‖w s‖ ^ 2 + 4 := by positivity
      simp only [Submodule.coe_norm]
      ring
    have hpv : ‖pCurve s - v₀‖ ^ 2 = 2 * (1 - inner ℝ v₀ (pCurve s)) := by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp (pCurve_mem_S3 s), hv₀_norm, real_inner_comm]
      ring
    have hpos : 0 < ‖w s‖ ^ 2 + 4 := by positivity
    rw [hpv, hinner]
    field_simp [hpos.ne']
    ring
  have hdiff_bound : ∀ s : ℝ, ‖pCurve s - v₀‖ ^ 2 ≤ 52 / (s ^ 2 + 1) := fun s => by
    have hus : ‖uFn s - (r₀ : ℂ)‖ ^ 2 = 4 * r₀ ^ 2 / (s ^ 2 + 1) := by
      have hid : uFn s - (r₀ : ℂ) = (-2 * (r₀ : ℂ) * I) / ((s : ℂ) + I) := by
        rw [uFn, ← div_eq_mul_inv]; field_simp [add_I_ne_zero s]; ring
      rw [hid, norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      ring
    have h3 : ‖uFn s ^ 3 - (r₀ : ℂ) ^ 3‖ ≤ 3 * ‖uFn s - (r₀ : ℂ)‖ := by
      have hid : uFn s ^ 3 - (r₀ : ℂ) ^ 3 = (uFn s - r₀) * (uFn s ^ 2 + uFn s * r₀ + r₀ ^ 2) := by ring
      rw [hid, norm_mul]
      have htri : ‖uFn s ^ 2 + uFn s * (r₀ : ℂ) + (r₀ : ℂ) ^ 2‖ ≤ 3 := by
        calc ‖uFn s ^ 2 + uFn s * (r₀ : ℂ) + (r₀ : ℂ) ^ 2‖
            ≤ ‖uFn s ^ 2‖ + ‖uFn s * (r₀ : ℂ)‖ + ‖(r₀ : ℂ) ^ 2‖ := by
                linarith [norm_add_le (uFn s ^ 2 + uFn s * r₀) (r₀ ^ 2), norm_add_le (uFn s ^ 2) (uFn s * r₀)]
          _ = r₀ ^ 2 + r₀ * r₀ + r₀ ^ 2 := by
                simp [norm_pow, uFn_norm, Complex.norm_real, abs_of_pos hr₀_pos]
          _ ≤ 3 := by nlinarith [hr₀_pos, hr₀_lt_one]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right htri (norm_nonneg _)
    have h2 : ‖uFn s ^ 2 - (r₀ : ℂ) ^ 2‖ ≤ 2 * ‖uFn s - (r₀ : ℂ)‖ := by
      have hid : uFn s ^ 2 - (r₀ : ℂ) ^ 2 = (uFn s - r₀) * (uFn s + r₀) := by ring
      rw [hid, norm_mul]
      have htri : ‖uFn s + (r₀ : ℂ)‖ ≤ 2 := by
        calc ‖uFn s + (r₀ : ℂ)‖ ≤ ‖uFn s‖ + ‖(r₀ : ℂ)‖ := norm_add_le _ _
          _ = r₀ + r₀ := by simp [uFn_norm, Complex.norm_real, abs_of_pos hr₀_pos]
          _ ≤ 2 := by linarith [hr₀_lt_one]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right htri (norm_nonneg _)
    have hsq : ‖pCurve s - v₀‖ ^ 2 =
        Complex.normSq (uFn s ^ 3 - (r₀ : ℂ) ^ 3) + Complex.normSq (uFn s ^ 2 - (r₀ : ℂ) ^ 2) := by
      rw [e4_norm_sq, map_sub, pCurve, v₀, e4.apply_symm_apply, e4.apply_symm_apply]
      push_cast; rfl
    rw [hsq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    have h3sq : ‖uFn s ^ 3 - (r₀ : ℂ) ^ 3‖ ^ 2 ≤ 9 * ‖uFn s - (r₀ : ℂ)‖ ^ 2 := by
      nlinarith [norm_nonneg (uFn s ^ 3 - (r₀ : ℂ) ^ 3), norm_nonneg (uFn s - (r₀ : ℂ))]
    have h2sq : ‖uFn s ^ 2 - (r₀ : ℂ) ^ 2‖ ^ 2 ≤ 4 * ‖uFn s - (r₀ : ℂ)‖ ^ 2 := by
      nlinarith [norm_nonneg (uFn s ^ 2 - (r₀ : ℂ) ^ 2), norm_nonneg (uFn s - (r₀ : ℂ))]
    have h13 : ‖uFn s ^ 3 - (r₀ : ℂ) ^ 3‖ ^ 2 + ‖uFn s ^ 2 - (r₀ : ℂ) ^ 2‖ ^ 2 ≤
        13 * (4 * r₀ ^ 2 / (s ^ 2 + 1)) := by linarith
    have hr1 : 4 * r₀ ^ 2 ≤ 4 := by nlinarith [hr₀_pos, hr₀_lt_one]
    have hs1 : (0 : ℝ) < s ^ 2 + 1 := by positivity
    have : 13 * (4 * r₀ ^ 2 / (s ^ 2 + 1)) ≤ 52 / (s ^ 2 + 1) := by
      rw [show (52 : ℝ) / (s ^ 2 + 1) = 13 * (4 / (s ^ 2 + 1)) by ring]
      gcongr
    linarith
  have hw_lower : ∀ s : ℝ, (s ^ 2 + 1) / 4 ≤ ‖w s‖ ^ 2 + 4 := fun s => by
    have h1 := hnorm_id s
    have h2 := hdiff_bound s
    have hpos : (0 : ℝ) < ‖pCurve s - v₀‖ ^ 2 := by
      rw [sq_pos_iff, norm_ne_zero_iff, sub_ne_zero]
      exact pCurve_ne_v0 s
    have hdiv : 16 / (52 / (s ^ 2 + 1)) ≤ ‖w s‖ ^ 2 + 4 := by
      calc 16 / (52 / (s ^ 2 + 1)) ≤ 16 / ‖pCurve s - v₀‖ ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) hpos h2
        _ = ‖w s‖ ^ 2 + 4 := by rw [← h1, mul_div_cancel_right₀ _ hpos.ne']
    have hle : (s ^ 2 + 1) / 4 ≤ 16 / (52 / (s ^ 2 + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      calc ((s ^ 2 + 1) / 4) * (52 / (s ^ 2 + 1)) = 13 := by field_simp; ring
        _ ≤ 16 := by norm_num
    linarith
  let R : ℝ := max 10 (6 * ‖w 0‖ + 10)
  have hR_pos : 0 < R := by positivity
  have htail : ∀ s : ℝ, R ≤ |s| → 1 / 6 ≤ ‖gFn s‖ := fun s hs => by
    have hs_pos : 0 < |s| := lt_of_lt_of_le hR_pos hs
    have hw_s : |s| / 3 ≤ ‖w s‖ := by
      have h1 := hw_lower s
      have hs2 : 100 ≤ s ^ 2 := by
        have h10 : 10 ≤ |s| := le_trans (le_max_left _ _) hs
        nlinarith [sq_abs s]
      have hsq : (|s| / 3) ^ 2 ≤ ‖w s‖ ^ 2 := by
        rw [div_pow, sq_abs]
        linarith
      nlinarith [norm_nonneg (w s), abs_nonneg s]
    have hw0 : ‖w 0‖ ≤ |s| / 6 := by
      have h6 : 6 * ‖w 0‖ + 10 ≤ |s| := le_trans (le_max_right _ _) hs
      linarith
    have hgt : |s| / 6 ≤ ‖gammaTilde s‖ := by
      have htri : ‖w s‖ - ‖w 0‖ ≤ ‖w s - w 0‖ := norm_sub_norm_le _ _
      change ‖w s‖ - ‖w 0‖ ≤ ‖gammaTilde s‖ at htri
      linarith
    rw [← smul_gFn s, norm_smul, Real.norm_eq_abs] at hgt
    rw [← mul_le_mul_iff_right₀ hs_pos]
    linarith
  have hcpt : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  have hne : (Set.Icc (-R) R).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨s₀, hs₀, hmin⟩ := hcpt.exists_isMinOn hne (contDiff_gFn.continuous.norm.continuousOn)
  have hs₀_pos : 0 < ‖gFn s₀‖ := by
    rw [norm_pos_iff]
    by_cases h0 : s₀ = 0
    · rw [h0]; exact gFn_zero_ne_zero
    · intro hg0
      have hgt0 : gammaTilde s₀ = 0 := by rw [← smul_gFn s₀, hg0, smul_zero]
      have hgt0' : gammaTilde s₀ = gammaTilde 0 := by
        rw [hgt0]; simp [gammaTilde]
      exact h0 (gammaTilde_inj hgt0')
  refine ⟨min (1 / 6) ‖gFn s₀‖, lt_min (by norm_num) hs₀_pos, fun s => ?_⟩
  by_cases hs : |s| ≤ R
  · exact (min_le_right _ _).trans (hmin (abs_le.mp hs))
  · exact (min_le_left _ _).trans (htail s (le_of_not_ge hs))

def gammaFn (t s : ℝ) : V₃ := s • gFn (t ^ 2 * s)
def phiFn (q : ℝ × ℝ) : ℝ × V₃ := (q.1, gammaFn q.1 q.2)

lemma contDiff_phiFn : ContDiff ℝ ∞ phiFn := by
  unfold phiFn gammaFn
  exact contDiff_fst.prodMk (contDiff_snd.smul (contDiff_gFn.comp ((contDiff_fst.pow 2).mul contDiff_snd)))

lemma isClosedEmbedding_phiFn : Topology.IsClosedEmbedding phiFn := by
  obtain ⟨c, hc_pos, hc_le⟩ := gFn_lower_bound
  have hinj : Function.Injective phiFn := by
    rintro ⟨t₁, s₁⟩ ⟨t₂, s₂⟩ h
    have ht : t₁ = t₂ := congrArg Prod.fst h
    subst ht
    have hg : gammaFn t₁ s₁ = gammaFn t₁ s₂ := congrArg Prod.snd h
    by_cases ht0 : t₁ = 0
    · subst ht0
      simp only [gammaFn, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hg
      have hs : (s₁ - s₂) • gFn 0 = 0 := by rw [sub_smul, hg, sub_self]
      rcases smul_eq_zero.mp hs with h0 | h0
      · exact Prod.ext rfl (sub_eq_zero.mp h0)
      · exact absurd h0 gFn_zero_ne_zero
    · have ht2 : t₁ ^ 2 ≠ 0 := pow_ne_zero 2 ht0
      have hsm := congrArg ((t₁ ^ 2) • ·) hg
      simp only [gammaFn, smul_smul] at hsm
      rw [smul_gFn, smul_gFn] at hsm
      have hs := mul_left_cancel₀ ht2 (gammaTilde_inj hsm)
      exact Prod.ext rfl hs
  have hclosed : IsClosedMap phiFn := by
    intro F hF
    rw [← closure_eq_iff_isClosed]
    apply subset_antisymm _ subset_closure
    intro y hy
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hy
    choose q hqF hqu using hu_mem
    have hbd : Bornology.IsBounded (Set.range (phiFn ∘ q)) := by
      have hqeq : (phiFn ∘ q) = u := funext hqu
      rw [hqeq]
      exact hu_lim.cauchySeq.isBounded_range
    obtain ⟨B, hB⟩ := hbd.subset_closedBall 0
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (mem_closedBall_zero_iff.mp (hB ⟨0, rfl⟩))
    have hq_mem : ∀ n, q n ∈ Metric.closedBall (0 : ℝ × ℝ) (max B (B / c)) := fun n => by
      have hqn := mem_closedBall_zero_iff.mp (hB ⟨n, rfl⟩)
      have h1 : ‖(q n).1‖ ≤ B := le_trans (norm_fst_le (phiFn (q n))) hqn
      have h2 : ‖gammaFn (q n).1 (q n).2‖ ≤ B := le_trans (norm_snd_le (phiFn (q n))) hqn
      have hc2 : c * ‖(q n).2‖ ≤ ‖gammaFn (q n).1 (q n).2‖ := by
        rw [gammaFn, norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_left (hc_le _) (norm_nonneg _)
      have h2' : ‖(q n).2‖ ≤ B / c := (le_div_iff₀ hc_pos).mpr (by linarith)
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      exact max_le (le_trans h1 (le_max_left _ _)) (le_trans h2' (le_max_right _ _))
    obtain ⟨q₀, -, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ℝ × ℝ) (max B (B / c))).tendsto_subseq hq_mem
    have hq₀F : q₀ ∈ F := hF.mem_of_tendsto hφ_lim (Filter.Eventually.of_forall fun n => hqF (φ n))
    have hlim1 : Filter.Tendsto (fun n => phiFn (q (φ n))) Filter.atTop (nhds (phiFn q₀)) :=
      contDiff_phiFn.continuous.continuousAt.tendsto.comp hφ_lim
    have hlim2 : Filter.Tendsto (fun n => phiFn (q (φ n))) Filter.atTop (nhds y) := by
      have heq : (fun n => phiFn (q (φ n))) = fun n => u (φ n) := funext fun n => hqu (φ n)
      rw [heq]
      exact hu_lim.comp hφ_mono.tendsto_atTop
    have hy_eq : y = phiFn q₀ := tendsto_nhds_unique hlim2 hlim1
    exact hy_eq ▸ Set.mem_image_of_mem phiFn hq₀F
  exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    contDiff_phiFn.continuous hinj hclosed

lemma hv₀_ne_zero : v₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hv₀_norm]; norm_num)

lemma finrank_V₃ : Module.finrank ℝ V₃ = 3 := by
  have h1 : Module.finrank ℝ (ℝ ∙ v₀) = 1 := finrank_span_singleton hv₀_ne_zero
  have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v₀)
  have h4 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  linarith

noncomputable def orthogEquiv (v₁ : V₃) (hv₁ : v₁ ≠ 0) : (ℝ × ℂ) ≃L[ℝ] V₃ := by
  let u₁ : V₃ := ‖v₁‖⁻¹ • v₁
  have hu₁_norm : ‖u₁‖ = 1 := norm_smul_inv_norm hv₁
  have hu₁_ne : u₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₁_norm]; norm_num)
  let W₂ : Submodule ℝ V₃ := (ℝ ∙ u₁)ᗮ
  have hW₂_fin : Module.finrank ℝ W₂ = 2 := by
    have h1 : Module.finrank ℝ (ℝ ∙ u₁) = 1 := finrank_span_singleton hu₁_ne
    have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u₁)
    linarith [finrank_V₃]
  let b : OrthonormalBasis (Fin 2) ℝ W₂ := (stdOrthonormalBasis ℝ W₂).reindex (finCongr hW₂_fin)
  let b0 : V₃ := (b 0 : V₃)
  let b1 : V₃ := (b 1 : V₃)
  have hb0_mem : b0 ∈ (ℝ ∙ u₁)ᗮ := (b 0).2
  have hb1_mem : b1 ∈ (ℝ ∙ u₁)ᗮ := (b 1).2
  have hb0_orth_V : inner ℝ u₁ b0 = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp hb0_mem
  have hb1_orth_V : inner ℝ u₁ b1 = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp hb1_mem
  have hb0_orth : inner ℝ (u₁ : EuclideanSpace ℝ (Fin 4)) (b0 : EuclideanSpace ℝ (Fin 4)) = 0 :=
    hb0_orth_V
  have hb1_orth : inner ℝ (u₁ : EuclideanSpace ℝ (Fin 4)) (b1 : EuclideanSpace ℝ (Fin 4)) = 0 :=
    hb1_orth_V
  have hb0_norm : inner ℝ (b0 : EuclideanSpace ℝ (Fin 4)) (b0 : EuclideanSpace ℝ (Fin 4)) = 1 := by
    change inner ℝ b0 b0 = 1
    rw [real_inner_self_eq_norm_sq, show ‖b0‖ = ‖b 0‖ from rfl, b.orthonormal.1 0, one_pow]
  have hb1_norm : inner ℝ (b1 : EuclideanSpace ℝ (Fin 4)) (b1 : EuclideanSpace ℝ (Fin 4)) = 1 := by
    change inner ℝ b1 b1 = 1
    rw [real_inner_self_eq_norm_sq, show ‖b1‖ = ‖b 1‖ from rfl, b.orthonormal.1 1, one_pow]
  have hb01 : inner ℝ (b0 : EuclideanSpace ℝ (Fin 4)) (b1 : EuclideanSpace ℝ (Fin 4)) = 0 :=
    b.orthonormal.2 (by decide)
  have hb10 : inner ℝ (b1 : EuclideanSpace ℝ (Fin 4)) (b0 : EuclideanSpace ℝ (Fin 4)) = 0 :=
    b.orthonormal.2 (by decide)
  have hu₁_inner : inner ℝ (u₁ : EuclideanSpace ℝ (Fin 4)) (u₁ : EuclideanSpace ℝ (Fin 4)) = 1 := by
    change inner ℝ u₁ u₁ = 1
    rw [real_inner_self_eq_norm_sq, hu₁_norm, one_pow]
  have hv₁_eq : v₁ = ‖v₁‖ • u₁ := by
    dsimp [u₁]
    change v₁ = ‖v₁‖ • (‖v₁‖⁻¹ • v₁)
    rw [smul_smul]
    have hmul : ‖(v₁ : EuclideanSpace ℝ (Fin 4))‖ * ‖(v₁ : EuclideanSpace ℝ (Fin 4))‖⁻¹ = 1 :=
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (by exact Subtype.coe_ne_coe.mpr hv₁))
    change v₁ = (‖(v₁ : EuclideanSpace ℝ (Fin 4))‖ * ‖(v₁ : EuclideanSpace ℝ (Fin 4))‖⁻¹) • v₁
    rw [hmul, one_smul]
  have hv₁_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁
  exact
    { toFun := fun p => p.1 • v₁ + p.2.re • b0 + p.2.im • b1
      invFun := fun x =>
        (inner ℝ u₁ x / ‖v₁‖, (inner ℝ b0 x : ℂ) + (inner ℝ b1 x : ℂ) * Complex.I)
      left_inv := fun ⟨r, z⟩ => by
        have hb0u : inner ℝ (b0 : EuclideanSpace ℝ (Fin 4)) (u₁ : EuclideanSpace ℝ (Fin 4)) = 0 := by
          rw [real_inner_comm]; exact hb0_orth
        have hb1u : inner ℝ (b1 : EuclideanSpace ℝ (Fin 4)) (u₁ : EuclideanSpace ℝ (Fin 4)) = 0 := by
          rw [real_inner_comm]; exact hb1_orth
        have hb0v : inner ℝ (b0 : EuclideanSpace ℝ (Fin 4)) (v₁ : EuclideanSpace ℝ (Fin 4)) = 0 := by
          conv_lhs => rhs; rw [hv₁_eq]
          rw [Submodule.coe_smul_of_tower, inner_smul_right, hb0u, mul_zero]
        have hb1v : inner ℝ (b1 : EuclideanSpace ℝ (Fin 4)) (v₁ : EuclideanSpace ℝ (Fin 4)) = 0 := by
          conv_lhs => rhs; rw [hv₁_eq]
          rw [Submodule.coe_smul_of_tower, inner_smul_right, hb1u, mul_zero]
        have huv : inner ℝ (u₁ : EuclideanSpace ℝ (Fin 4)) (v₁ : EuclideanSpace ℝ (Fin 4)) = ‖v₁‖ := by
          have hcoe : (v₁ : EuclideanSpace ℝ (Fin 4)) = ‖v₁‖ • (u₁ : EuclideanSpace ℝ (Fin 4)) :=
            congrArg Subtype.val hv₁_eq
          calc inner ℝ (u₁ : EuclideanSpace ℝ (Fin 4)) (v₁ : EuclideanSpace ℝ (Fin 4))
              = inner ℝ (u₁ : EuclideanSpace ℝ (Fin 4)) (‖v₁‖ • (u₁ : EuclideanSpace ℝ (Fin 4))) := by
                  rw [hcoe]
            _ = ‖v₁‖ * inner ℝ (u₁ : EuclideanSpace ℝ (Fin 4)) (u₁ : EuclideanSpace ℝ (Fin 4)) :=
                  inner_smul_right _ _ _
            _ = ‖v₁‖ := by rw [hu₁_inner, mul_one]
        have hfst : inner ℝ u₁ (r • v₁ + z.re • b0 + z.im • b1) / ‖v₁‖ = r := by
          change inner ℝ (u₁ : EuclideanSpace ℝ (Fin 4))
              (r • (v₁ : EuclideanSpace ℝ (Fin 4)) + z.re • (b0 : EuclideanSpace ℝ (Fin 4)) +
                z.im • (b1 : EuclideanSpace ℝ (Fin 4))) / ‖v₁‖ = r
          rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
            hb0_orth, hb1_orth, huv]
          field_simp [hv₁_pos.ne']
          ring
        have hre : inner ℝ b0 (r • v₁ + z.re • b0 + z.im • b1) = z.re := by
          change inner ℝ (b0 : EuclideanSpace ℝ (Fin 4))
              (r • (v₁ : EuclideanSpace ℝ (Fin 4)) + z.re • (b0 : EuclideanSpace ℝ (Fin 4)) +
                z.im • (b1 : EuclideanSpace ℝ (Fin 4))) = z.re
          rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
            hb0v, hb0_norm, hb01]
          ring
        have him : inner ℝ b1 (r • v₁ + z.re • b0 + z.im • b1) = z.im := by
          change inner ℝ (b1 : EuclideanSpace ℝ (Fin 4))
              (r • (v₁ : EuclideanSpace ℝ (Fin 4)) + z.re • (b0 : EuclideanSpace ℝ (Fin 4)) +
                z.im • (b1 : EuclideanSpace ℝ (Fin 4))) = z.im
          rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
            hb1v, hb10, hb1_norm]
          ring
        apply Prod.ext
        · exact hfst
        · apply Complex.ext <;> simp [hre, him]
      right_inv := fun x => by
        let w : V₃ := x - (inner ℝ u₁ x) • u₁
        have hw_mem : w ∈ W₂ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
          dsimp [w]
          change inner ℝ (u₁ : EuclideanSpace ℝ (Fin 4))
              ((x : EuclideanSpace ℝ (Fin 4)) - (inner ℝ u₁ x) • (u₁ : EuclideanSpace ℝ (Fin 4))) = 0
          rw [inner_sub_right, inner_smul_right, hu₁_inner]
          change inner ℝ u₁ x - inner ℝ u₁ x * 1 = 0
          ring
        let w_sub : W₂ := ⟨w, hw_mem⟩
        have hrepr := b.sum_repr' w_sub
        have hw_eq : (inner ℝ b0 w) • b0 + (inner ℝ b1 w) • b1 = w := by
          have hval := congrArg Subtype.val hrepr
          rw [Fin.sum_univ_two] at hval
          simpa [b0, b1, w_sub] using hval
        have hb0u : inner ℝ (b0 : EuclideanSpace ℝ (Fin 4)) (u₁ : EuclideanSpace ℝ (Fin 4)) = 0 := by
          rw [real_inner_comm]; exact hb0_orth
        have hb1u : inner ℝ (b1 : EuclideanSpace ℝ (Fin 4)) (u₁ : EuclideanSpace ℝ (Fin 4)) = 0 := by
          rw [real_inner_comm]; exact hb1_orth
        have h0w : inner ℝ b0 w = inner ℝ b0 x := by
          dsimp [w]
          change inner ℝ (b0 : EuclideanSpace ℝ (Fin 4))
              ((x : EuclideanSpace ℝ (Fin 4)) - (inner ℝ u₁ x) • (u₁ : EuclideanSpace ℝ (Fin 4))) =
            inner ℝ b0 x
          rw [inner_sub_right, inner_smul_right, hb0u, mul_zero, sub_zero]
          rfl
        have h1w : inner ℝ b1 w = inner ℝ b1 x := by
          dsimp [w]
          change inner ℝ (b1 : EuclideanSpace ℝ (Fin 4))
              ((x : EuclideanSpace ℝ (Fin 4)) - (inner ℝ u₁ x) • (u₁ : EuclideanSpace ℝ (Fin 4))) =
            inner ℝ b1 x
          rw [inner_sub_right, inner_smul_right, hb1u, mul_zero, sub_zero]
          rfl
        rw [h0w, h1w] at hw_eq
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
          Complex.mul_im, zero_add]
        calc (inner ℝ u₁ x / ‖v₁‖) • v₁ + (inner ℝ b0 x) • b0 + (inner ℝ b1 x) • b1
            = (inner ℝ u₁ x) • u₁ + ((inner ℝ b0 x) • b0 + (inner ℝ b1 x) • b1) := by
                have hterm : (inner ℝ u₁ x / ‖v₁‖) • v₁ = (inner ℝ u₁ x) • u₁ := by
                  conv_lhs => rhs; rw [hv₁_eq]
                  rw [smul_smul, div_mul_cancel₀ _ hv₁_pos.ne']
                rw [hterm, add_assoc]
          _ = (inner ℝ u₁ x) • u₁ + w := by rw [hw_eq]
          _ = x := by dsimp [w]; abel
      map_add' := fun ⟨r₁, z₁⟩ ⟨r₂, z₂⟩ => by simp [add_smul]; abel
      map_smul' := fun c ⟨r, z⟩ => by simp [smul_add, smul_smul]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

lemma orthogEquiv_apply_one_zero (v₁ : V₃) (hv₁ : v₁ ≠ 0) :
    orthogEquiv v₁ hv₁ (1, 0) = v₁ := by
  change (1 : ℝ) • v₁ + (0 : ℂ).re • _ + (0 : ℂ).im • _ = v₁
  simp

lemma orthogEquiv_apply (v₁ : V₃) (hv₁ : v₁ ≠ 0) (r : ℝ) (z : ℂ) :
    orthogEquiv v₁ hv₁ (r, z) = r • v₁ + (orthogEquiv v₁ hv₁) (0, z) := by
  have h1 := (orthogEquiv v₁ hv₁).map_add (r, (0 : ℂ)) (0, z)
  have hrz : (r, (0 : ℂ)) + (0, z) = (r, z) := by ext <;> simp
  rw [hrz] at h1
  rw [h1]
  congr 1
  have hr : orthogEquiv v₁ hv₁ (r, 0) = r • orthogEquiv v₁ hv₁ (1, 0) := by
    rw [← (orthogEquiv v₁ hv₁).map_smul r (1, 0)]
    congr 1; ext <;> simp
  rw [hr, orthogEquiv_apply_one_zero]

noncomputable def eZ : ↥(Set.range phiFn) ≃ₜ ℝ × ℝ where
  toEquiv := (Equiv.ofInjective phiFn isClosedEmbedding_phiFn.injective).symm
  continuous_toFun := by
    rw [isClosedEmbedding_phiFn.isEmbedding.isInducing.continuous_iff]
    have heq : (phiFn ∘ (Equiv.ofInjective phiFn isClosedEmbedding_phiFn.injective).symm) = Subtype.val :=
      funext fun z => Equiv.apply_ofInjective_symm isClosedEmbedding_phiFn.injective z
    change Continuous (phiFn ∘ (Equiv.ofInjective phiFn isClosedEmbedding_phiFn.injective).symm)
    rw [heq]
    exact continuous_subtype_val
  continuous_invFun := contDiff_phiFn.continuous.subtype_mk _

lemma gammaFn_deriv_snd_ne_zero (t₀ s₀ : ℝ) :
    (fderiv ℝ phiFn (t₀, s₀) (0, 1)).2 ≠ 0 := by
  have hphi_diff : HasFDerivAt phiFn (fderiv ℝ phiFn (t₀, s₀)) (t₀, s₀) :=
    (contDiff_phiFn.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hs_diff : HasDerivAt (fun s : ℝ => (t₀, s)) (0, 1) s₀ :=
    (hasDerivAt_const s₀ t₀).prodMk (hasDerivAt_id s₀)
  have hg_diff := hphi_diff.comp_hasDerivAt s₀ hs_diff
  intro hv0
  have hcoord : ∀ i : Fin 4,
      HasDerivAt (fun s : ℝ => (gammaFn t₀ s : EuclideanSpace ℝ (Fin 4)) i) 0 s₀ := fun i => by
    have hL : HasFDerivAt (fun p : ℝ × V₃ => (EuclideanSpace.proj i) (V₃.subtypeL p.2))
        (((EuclideanSpace.proj i).comp V₃.subtypeL).comp (ContinuousLinearMap.snd ℝ ℝ V₃)) (phiFn (t₀, s₀)) :=
      (((EuclideanSpace.proj i).comp V₃.subtypeL).comp (ContinuousLinearMap.snd ℝ ℝ V₃)).hasFDerivAt
    have h := hL.comp_hasDerivAt s₀ hg_diff
    exact h.congr_deriv (by simp [hv0])
  by_cases ht0 : t₀ = 0
  · subst ht0
    have h0 : ∀ i : Fin 4, (gFn 0 : EuclideanSpace ℝ (Fin 4)) i = 0 := fun i => by
      have h1 : HasDerivAt (fun s : ℝ => s * (gFn 0 : EuclideanSpace ℝ (Fin 4)) i)
          ((gFn 0 : EuclideanSpace ℝ (Fin 4)) i) s₀ :=
        ((hasDerivAt_id s₀).mul_const ((gFn 0 : EuclideanSpace ℝ (Fin 4)) i)).congr_deriv (by simp)
      have heq : (fun s : ℝ => s * (gFn 0 : EuclideanSpace ℝ (Fin 4)) i) =
          fun s => (gammaFn 0 s : EuclideanSpace ℝ (Fin 4)) i := by
        funext s; simp [gammaFn]
      rw [heq] at h1
      exact h1.unique (hcoord i)
    have : gFn 0 = 0 := V₃.subtype_injective (by ext i; exact h0 i)
    exact gFn_zero_ne_zero this
  · have ht2 : t₀ ^ 2 ≠ 0 := pow_ne_zero 2 ht0
    have h0 : ∀ i : Fin 4, ((deriv gammaTilde (t₀ ^ 2 * s₀) : V₃) : EuclideanSpace ℝ (Fin 4)) i = 0 := fun i => by
      have hg_d : HasDerivAt (fun s : ℝ => (gammaTilde s : EuclideanSpace ℝ (Fin 4)) i)
          ((EuclideanSpace.proj i) (V₃.subtypeL (deriv gammaTilde (t₀ ^ 2 * s₀)))) (t₀ ^ 2 * s₀) :=
        ((EuclideanSpace.proj i).comp V₃.subtypeL).hasFDerivAt.comp_hasDerivAt (t₀ ^ 2 * s₀)
          (contDiff_gammaTilde.differentiable (by simp)).differentiableAt.hasDerivAt
      have hin : HasDerivAt (fun s : ℝ => t₀ ^ 2 * s) (t₀ ^ 2) s₀ :=
        ((hasDerivAt_id s₀).const_mul (t₀ ^ 2)).congr_deriv (by simp)
      have hcomp := ((hg_d.comp s₀ hin).const_mul (t₀ ^ 2)⁻¹).congr_deriv (by
        change (t₀ ^ 2)⁻¹ * (((deriv gammaTilde (t₀ ^ 2 * s₀) : V₃) : EuclideanSpace ℝ (Fin 4)) i * t₀ ^ 2) =
          ((deriv gammaTilde (t₀ ^ 2 * s₀) : V₃) : EuclideanSpace ℝ (Fin 4)) i
        field_simp [ht2])
      have heq : (fun y : ℝ => (t₀ ^ 2)⁻¹ * ((fun s => (gammaTilde s : EuclideanSpace ℝ (Fin 4)) i) ∘ (fun x => t₀ ^ 2 * x)) y) =
          fun s => (gammaFn t₀ s : EuclideanSpace ℝ (Fin 4)) i := by
        funext s
        dsimp
        rw [← smul_gFn (t₀ ^ 2 * s), gammaFn]
        simp only [Submodule.coe_smul_of_tower, PiLp.smul_apply, smul_eq_mul]
        field_simp [ht2]
      rw [heq] at hcomp
      exact hcomp.unique (hcoord i)
    have : (deriv gammaTilde (t₀ ^ 2 * s₀) : V₃) = 0 := V₃.subtype_injective (by ext i; exact h0 i)
    exact deriv_gammaTilde_ne_zero (t₀ ^ 2 * s₀) this

noncomputable def homeoX₀ :
    ↥((Set.range (gammaFn 0))ᶜ) ≃ₜ ℝ × {z : ℂ // z ≠ 0} :=
  let L := orthogEquiv (gFn 0) gFn_zero_ne_zero
  { toFun := fun x =>
      ((L.symm x.1).1, ⟨(L.symm x.1).2, fun hz => by
        apply x.2
        refine ⟨(L.symm x.1).1, ?_⟩
        rw [gammaFn, zero_pow (by norm_num), zero_mul]
        change (L.symm x.1).1 • gFn 0 = x.1
        rw [← orthogEquiv_apply_one_zero (gFn 0) gFn_zero_ne_zero]
        have h1 : (L.symm x.1).1 • L (1, 0) = L ((L.symm x.1).1, 0) := by
          rw [← L.map_smul]; congr 1; ext <;> simp
        rw [h1, show ((L.symm x.1).1, (0 : ℂ)) = L.symm x.1 from by ext <;> simp [hz],
          L.apply_symm_apply]⟩)
    invFun := fun p =>
      ⟨L (p.1, p.2.1), by
        rintro ⟨s, hs⟩
        apply p.2.2
        have hs' : L (s, 0) = L (p.1, p.2.1) := by
          have h1 : L (s, 0) = s • gFn 0 := by
            rw [orthogEquiv_apply]
            have hz : L (0, 0) = 0 := L.map_zero
            change L (0, 0) = 0 at hz
            rw [hz, add_zero]
          rw [h1]
          simpa [gammaFn] using hs
        exact congrArg Prod.snd (L.injective hs').symm⟩
    left_inv := fun x => by
      apply Subtype.ext
      exact L.apply_symm_apply x.1
    right_inv := fun p => by
      ext <;> simp [L.symm_apply_apply]
    continuous_toFun := by
      refine Continuous.prodMk (continuous_fst.comp (L.symm.continuous.comp continuous_subtype_val)) ?_
      exact Continuous.subtype_mk (continuous_snd.comp (L.symm.continuous.comp continuous_subtype_val)) _
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      exact L.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) }

section ZManifold
open TopologicalSpace

local instance instChartedSpaceZ : ChartedSpace (ℝ × ℝ) ↥(Set.range phiFn) :=
  eZ.isOpenEmbedding.singletonChartedSpace

local instance instIsManifoldZ : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ ↥(Set.range phiFn) :=
  eZ.isOpenEmbedding.isManifold_singleton

lemma smoothEmbedding_Z :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × V₃) ∞
      (Subtype.val : ↥(Set.range phiFn) → ℝ × V₃) := by
  refine ⟨?_, Topology.IsEmbedding.subtypeVal⟩
  have himm : Manifold.IsImmersionOfComplement ℂ 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × V₃) ∞
      (Subtype.val : ↥(Set.range phiFn) → ℝ × V₃) := by
    intro z₀
    let t₀ := (eZ z₀).1
    let s₀ := (eZ z₀).2
    have hq₀ : (t₀, s₀) = eZ z₀ := by ext <;> rfl
    let v₁ := (fderiv ℝ phiFn (t₀, s₀) (0, 1)).2
    have hv₁ : v₁ ≠ 0 := gammaFn_deriv_snd_ne_zero t₀ s₀
    let L := orthogEquiv v₁ hv₁
    let v₀' := (fderiv ℝ phiFn (t₀, s₀) (1, 0)).2
    let equiv : ((ℝ × ℝ) × ℂ) ≃L[ℝ] (ℝ × V₃) :=
      { toFun := fun p => (p.1.1, p.1.1 • v₀' + L (p.1.2, p.2))
        invFun := fun y =>
          ((y.1, (L.symm (y.2 - y.1 • v₀')).1), (L.symm (y.2 - y.1 • v₀')).2)
        left_inv := fun ⟨⟨dt, ds⟩, z⟩ => by
          simp only [add_sub_cancel_left, L.symm_apply_apply]
        right_inv := fun ⟨dt, w⟩ => by
          ext
          · rfl
          · simp only [L.apply_symm_apply]; abel
        map_add' := fun ⟨⟨a₁, b₁⟩, z₁⟩ ⟨⟨a₂, b₂⟩, z₂⟩ => by
          refine Prod.ext rfl ?_
          dsimp
          rw [add_smul, ← Prod.mk_add_mk, L.map_add]; abel
        map_smul' := fun c ⟨⟨dt, ds⟩, z⟩ => by
          refine Prod.ext rfl ?_
          dsimp
          have hsm : (c * ds, (c : ℂ) * z) = c • (ds, z) := by ext <;> simp [Complex.real_smul]
          rw [smul_add, smul_smul, hsm, L.map_smul]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let Φ : ((ℝ × ℝ) × ℂ) → (ℝ × V₃) := fun p => phiFn p.1 + (0, L (0, p.2))
    let Ψ : (ℝ × V₃) → (ℝ × V₃) := Φ ∘ equiv.symm
    let p₀ : ℝ × V₃ := equiv ((t₀, s₀), 0)
    have hΦ_cd : ContDiff ℝ ∞ Φ :=
      (contDiff_phiFn.comp contDiff_fst).add
        (contDiff_const.prodMk (L.contDiff.comp (contDiff_const.prodMk contDiff_snd)))
    have hΨ_cd : ContDiff ℝ ∞ Ψ := hΦ_cd.comp equiv.symm.contDiff
    have hΦ_fd : HasFDerivAt Φ (equiv : ((ℝ × ℝ) × ℂ) →L[ℝ] (ℝ × V₃)) ((t₀, s₀), 0) := by
      have h1 : HasFDerivAt (fun p : (ℝ × ℝ) × ℂ => phiFn p.1)
          ((fderiv ℝ phiFn (t₀, s₀)).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℂ)) ((t₀, s₀), 0) :=
        (contDiff_phiFn.differentiable (by simp)).differentiableAt.hasFDerivAt.comp ((t₀, s₀), 0)
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℂ).hasFDerivAt
      have h2 : HasFDerivAt (fun p : (ℝ × ℝ) × ℂ => (0, L (0, p.2)))
          ((ContinuousLinearMap.inr ℝ ℝ V₃).comp
            (L.toContinuousLinearMap.comp
              ((ContinuousLinearMap.inr ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℂ))))
          ((t₀, s₀), 0) :=
        ((ContinuousLinearMap.inr ℝ ℝ V₃).comp
          (L.toContinuousLinearMap.comp
            ((ContinuousLinearMap.inr ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℂ)))).hasFDerivAt
      refine (h1.add h2).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨⟨dt, ds⟩, dz⟩ => Prod.ext ?_ ?_
      · have hfp : HasFDerivAt (Prod.fst ∘ phiFn) (ContinuousLinearMap.fst ℝ ℝ ℝ) (t₀, s₀) :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
        have hfp' : HasFDerivAt (Prod.fst ∘ phiFn)
            ((ContinuousLinearMap.fst ℝ ℝ V₃).comp (fderiv ℝ phiFn (t₀, s₀))) (t₀, s₀) :=
          (ContinuousLinearMap.fst ℝ ℝ V₃).hasFDerivAt.comp (t₀, s₀)
            (contDiff_phiFn.differentiable (by simp)).differentiableAt.hasFDerivAt
        have hfeq := hfp.unique hfp'
        have hv := congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ => f (dt, ds)) hfeq
        simpa [equiv] using hv.symm
      · have hds_vec : (dt, ds) = dt • (1, 0) + ds • (0, 1) := by ext <;> simp
        have hlin : (fderiv ℝ phiFn (t₀, s₀) (dt, ds)).2 = dt • v₀' + ds • v₁ := by
          rw [hds_vec, map_add, map_smul, map_smul]; rfl
        dsimp only [equiv, ContinuousLinearEquiv.coe_coe]
        simp only [add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.inr_apply,
          ContinuousLinearMap.coe_snd', Prod.snd_add]
        erw [hlin]
        change dt • v₀' + ds • v₁ + L (0, dz) = dt • v₀' + L (ds, dz)
        rw [add_assoc, ← orthogEquiv_apply v₁ hv₁ ds dz]
    have hΨ_fd : HasFDerivAt Ψ ((ContinuousLinearEquiv.refl ℝ (ℝ × V₃) : (ℝ × V₃) ≃L[ℝ] (ℝ × V₃)) :
        (ℝ × V₃) →L[ℝ] (ℝ × V₃)) p₀ := by
      have hΦ_fd' : HasFDerivAt Φ (equiv : ((ℝ × ℝ) × ℂ) →L[ℝ] (ℝ × V₃)) (equiv.symm p₀) := by
        simpa [p₀] using hΦ_fd
      have hc := hΦ_fd'.comp p₀ equiv.symm.hasFDerivAt
      refine hc.congr_fderiv ?_
      ext y <;> simp
    let localDiff₀ := hΨ_cd.contDiffAt.toOpenPartialHomeomorph Ψ hΨ_fd (by simp)
    let U_inv : Set (ℝ × V₃) := (fun x => fderiv ℝ Ψ x) ⁻¹' { f | IsUnit f }
    have hU_inv : IsOpen U_inv :=
      Units.isOpen.preimage (hΨ_cd.continuous_fderiv (by simp))
    have hp₀_inv : p₀ ∈ U_inv := by
      show IsUnit (fderiv ℝ Ψ p₀)
      rw [hΨ_fd.fderiv]
      exact isUnit_one
    let localDiff := localDiff₀.restr U_inv
    have hloc_src : localDiff.source = localDiff₀.source ∩ U_inv := by
      simp [localDiff, hU_inv.interior_eq]
    have hp₀_src : p₀ ∈ localDiff.source := by
      rw [hloc_src]
      exact ⟨hΨ_cd.contDiffAt.mem_toOpenPartialHomeomorph_source hΨ_fd (by simp), hp₀_inv⟩
    let codChart := localDiff.symm
    have hcod_mem : codChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × V₃) ∞ (ℝ × V₃) := by
      refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
      · rw [contMDiffOn_iff_contDiffOn]
        intro y hy
        have hy' : y ∈ localDiff.target := hy
        let x := localDiff.symm y
        have hx_src : x ∈ localDiff.source := localDiff.map_target hy'
        have hx_inv : x ∈ U_inv := (hloc_src ▸ hx_src).2
        obtain ⟨u, hu⟩ := hx_inv
        let uinv : ((ℝ × V₃) →L[ℝ] (ℝ × V₃)) := ↑(u⁻¹)
        let ex : (ℝ × V₃) ≃L[ℝ] (ℝ × V₃) :=
          { toLinearMap := (u : (ℝ × V₃) →L[ℝ] (ℝ × V₃)).toLinearMap
            invFun := uinv
            left_inv := fun v => by
              change uinv ((u : (ℝ × V₃) →L[ℝ] (ℝ × V₃)) v) = v
              rw [← ContinuousLinearMap.mul_apply, ← Units.val_mul, inv_mul_cancel,
                Units.val_one, ContinuousLinearMap.one_apply]
            right_inv := fun v => by
              change (u : (ℝ × V₃) →L[ℝ] (ℝ × V₃)) (uinv v) = v
              rw [← ContinuousLinearMap.mul_apply, ← Units.val_mul, mul_inv_cancel,
                Units.val_one, ContinuousLinearMap.one_apply]
            continuous_toFun := (u : (ℝ × V₃) →L[ℝ] (ℝ × V₃)).continuous
            continuous_invFun := uinv.continuous }
        have hloc_eq : (localDiff : (ℝ × V₃) → (ℝ × V₃)) =ᶠ[nhds x] Ψ := by
          filter_upwards [localDiff.open_source.mem_nhds hx_src] with w hw
          rfl
        have hfd_loc : HasFDerivAt (localDiff : (ℝ × V₃) → (ℝ × V₃)) (ex : (ℝ × V₃) →L[ℝ] (ℝ × V₃))
            (localDiff.symm y) := by
          have hfd_Ψ : HasFDerivAt Ψ (ex : (ℝ × V₃) →L[ℝ] (ℝ × V₃)) x :=
            (hΨ_cd.differentiable (by simp)).differentiableAt.hasFDerivAt.congr_fderiv
              (by change fderiv ℝ Ψ x = (u : (ℝ × V₃) →L[ℝ] (ℝ × V₃)); exact hu.symm)
          exact hfd_Ψ.congr_of_eventuallyEq hloc_eq
        have hcd_loc : ContDiffAt ℝ ∞ (localDiff : (ℝ × V₃) → (ℝ × V₃)) (localDiff.symm y) :=
          hΨ_cd.contDiffAt.congr_of_eventuallyEq hloc_eq
        exact (localDiff.contDiffAt_symm hy' hfd_loc hcd_loc).contDiffWithinAt
      · rw [contMDiffOn_iff_contDiffOn]
        exact hΨ_cd.contDiffOn.congr (fun x _ => rfl)
    let U_dom : Set (ℝ × ℝ) := (fun q => equiv (q, 0)) ⁻¹' localDiff.source
    have hU_dom : IsOpen U_dom :=
      localDiff.open_source.preimage (equiv.continuous.comp (continuous_id.prodMk continuous_const))
    let domChart := (chartAt (ℝ × ℝ) z₀).restr (eZ ⁻¹' U_dom)
    have hdom_src : domChart.source = eZ ⁻¹' U_dom := by
      simp [domChart, chartAt, (hU_dom.preimage eZ.continuous).interior_eq]
    have hdom_tgt : domChart.target = U_dom := by
      ext q
      have hr : (chartAt (ℝ × ℝ) z₀) ((chartAt (ℝ × ℝ) z₀).symm q) = q :=
        (chartAt (ℝ × ℝ) z₀).right_inv (by simp [chartAt])
      have hsymm_eq : (chartAt (ℝ × ℝ) z₀).symm q = eZ.symm q := by
        apply eZ.injective
        exact hr.trans (eZ.apply_symm_apply q).symm
      rw [show domChart = (chartAt (ℝ × ℝ) z₀).restr (eZ ⁻¹' U_dom) from rfl,
        OpenPartialHomeomorph.restr_target, (hU_dom.preimage eZ.continuous).interior_eq]
      simp only [Set.mem_inter_iff, Set.mem_preimage, hsymm_eq, eZ.apply_symm_apply]
      rw [show (chartAt (ℝ × ℝ) z₀).target = Set.univ by simp [chartAt]]
      simp
    have hdom_mem : domChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℝ) ∞ ↥(Set.range phiFn) := by
      refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
      · exact (contMDiffOn_chart (x := z₀) (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞)).mono (by simp [domChart])
      · exact (contMDiffOn_chart_symm (x := z₀) (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞)).mono (by simp [domChart])
    have hz₀_dom : z₀ ∈ domChart.source := by
      rw [hdom_src]
      change equiv (eZ z₀, 0) ∈ localDiff.source
      simpa [← hq₀] using hp₀_src
    have hz₀_cod : z₀.1 ∈ codChart.source := by
      have hΨp : Ψ p₀ = z₀.1 := by
        dsimp [Ψ, p₀]; rw [equiv.symm_apply_apply]
        dsimp [Φ]; rw [show L (0, 0) = 0 from L.map_zero, Prod.mk_zero_zero, add_zero, hq₀]
        exact congrArg Subtype.val (eZ.symm_apply_apply z₀)
      rw [← hΨp]
      exact localDiff.map_source hp₀_src
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
      (continuous_subtype_val.continuousAt) equiv domChart codChart hz₀_dom hz₀_cod hdom_mem hcod_mem ?_
    intro q hq
    have hq' : q ∈ U_dom := by
      rw [← hdom_tgt]
      exact hq.2
    change codChart ((domChart.symm q).1) = equiv (q, 0)
    have hsymm_q : (domChart.symm q).1 = phiFn q := by
      have hr : (chartAt (ℝ × ℝ) z₀) ((chartAt (ℝ × ℝ) z₀).symm q) = q :=
        (chartAt (ℝ × ℝ) z₀).right_inv (by simp [chartAt])
      have hsymm_eq : domChart.symm q = eZ.symm q := by
        apply eZ.injective
        change (chartAt (ℝ × ℝ) z₀) ((chartAt (ℝ × ℝ) z₀).symm q) = eZ (eZ.symm q)
        exact hr.trans (eZ.apply_symm_apply q).symm
      rw [hsymm_eq]; rfl
    have hphi_q : phiFn q = localDiff (equiv (q, 0)) := by
      have h1 : localDiff (equiv (q, 0)) = Ψ (equiv (q, 0)) := rfl
      rw [h1]
      dsimp [Ψ]; rw [equiv.symm_apply_apply]
      dsimp [Φ]; rw [show L (0, 0) = 0 from L.map_zero, Prod.mk_zero_zero, add_zero]
    rw [hsymm_q, hphi_q]
    exact localDiff.left_inv hq'
  exact himm.isImmersion

lemma cmdiff_eZ :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (eZ : ↥(Set.range phiFn) → ℝ × ℝ) := by
  intro z
  rw [contMDiffAt_iff]
  refine ⟨eZ.continuous.continuousAt, ?_⟩
  exact contDiffWithinAt_id.congr
    (fun y _ => by
      simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.trans_apply,
        id_eq, Function.comp_apply, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
        OpenPartialHomeomorph.toFun_eq_coe]
      exact (chartAt (ℝ × ℝ) z).right_inv (by simp [chartAt]))
    (by
      simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.trans_apply,
        id_eq, Function.comp_apply, chartAt_self_eq,
        OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.toFun_eq_coe]
      exact (chartAt (ℝ × ℝ) z).right_inv (by simp [chartAt]))

lemma cmdiff_eZ_symm :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (eZ.symm : ℝ × ℝ → ↥(Set.range phiFn)) := by
  intro q
  rw [contMDiffAt_iff]
  refine ⟨eZ.symm.continuous.continuousAt, ?_⟩
  exact contDiffWithinAt_id.congr
    (fun y _ => by simp [extChartAt, chartAt, chartAt_self_eq])
    (by simp [extChartAt, chartAt, chartAt_self_eq])

lemma contMDiff_prod_to_self (A B : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] :
    ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, B)) 𝓘(ℝ, A × B) ∞ (id : A × B → A × B) := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_id, ?_⟩
  exact contDiffWithinAt_id.congr
    (fun y _ => by simp [extChartAt, chartAt, chartAt_self_eq])
    (by simp [extChartAt, chartAt, chartAt_self_eq])


lemma isSmoothFiberBundle_f : OMA.S_mo_304217.IsSmoothFiberBundle (ℝ × V₃) ℝ (Prod.fst : ℝ × V₃ → ℝ) := by
  have hf : ContMDiff 𝓘(ℝ, ℝ × V₃) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × V₃ → ℝ) := contDiff_fst.contMDiff
  refine ⟨hf, V₃, inferInstance, inferInstance, inferInstance,
    V₃, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fun y => ?_⟩
  let S : Opens (ℝ × V₃) := ⟨Prod.fst ⁻¹' (⊤ : Opens ℝ), hf.continuous.isOpen_preimage _ (⊤ : Opens ℝ).isOpen⟩
  let φ : S ≃ₘ⟮𝓘(ℝ, ℝ × V₃), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, V₃)⟯ ((⊤ : Opens ℝ) × V₃) :=
    { toFun := fun x => (⟨x.1.1, trivial⟩, x.1.2)
      invFun := fun p => ⟨(p.1.1, p.2), trivial⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      contMDiff_toFun := by
        have h1 : ContMDiff 𝓘(ℝ, ℝ × V₃) 𝓘(ℝ, ℝ) ∞ (fun x : S => (⟨x.1.1, trivial⟩ : (⊤ : Opens ℝ))) := by
          rw [ContMDiff.iff_comp_isImmersion (Manifold.IsImmersion.of_opens (⊤ : Opens ℝ))]
          exact ⟨Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _,
            contDiff_fst.contMDiff.comp (Manifold.IsImmersion.of_opens S).contMDiff⟩
        have h2 : ContMDiff 𝓘(ℝ, ℝ × V₃) 𝓘(ℝ, V₃) ∞ (fun x : S => x.1.2) :=
          contDiff_snd.contMDiff.comp (Manifold.IsImmersion.of_opens S).contMDiff
        exact h1.prodMk h2
      contMDiff_invFun := by
        rw [ContMDiff.iff_comp_isImmersion (Manifold.IsImmersion.of_opens S)]
        refine ⟨Continuous.subtype_mk (Continuous.prodMk
          (continuous_subtype_val.comp continuous_fst) continuous_snd) _, ?_⟩
        exact (contMDiff_prod_to_self ℝ V₃).comp
          (((Manifold.IsImmersion.of_opens (⊤ : Opens ℝ)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) }
  exact ⟨⊤, trivial, φ, fun x => rfl⟩

lemma isSmoothFiberBundle_fZ :
    OMA.S_mo_304217.IsSmoothFiberBundle (ℝ × ℝ) ℝ (fun z : ↥(Set.range phiFn) => z.1.1) := by
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun z : ↥(Set.range phiFn) => z.1.1) := by
    have heq : (fun z : ↥(Set.range phiFn) => z.1.1) = Prod.fst ∘ (eZ : ↥(Set.range phiFn) → ℝ × ℝ) :=
      funext fun z => by
        change z.1.1 = (eZ z).1
        have hz : (phiFn (eZ z)).1 = z.1.1 := congrArg (fun p : ℝ × V₃ => p.1) (congrArg Subtype.val (eZ.symm_apply_apply z))
        simpa [phiFn] using hz.symm
    rw [heq]
    exact contDiff_fst.contMDiff.comp cmdiff_eZ
  refine ⟨hf, ℝ, inferInstance, inferInstance, inferInstance,
    ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fun y => ?_⟩
  let S : Opens ↥(Set.range phiFn) :=
    ⟨(fun z : ↥(Set.range phiFn) => z.1.1) ⁻¹' (⊤ : Opens ℝ),
      hf.continuous.isOpen_preimage _ (⊤ : Opens ℝ).isOpen⟩
  refine ⟨⊤, trivial, ?_, fun z => ?_⟩
  · refine
      { toFun := fun z => (⟨(eZ z.1).1, trivial⟩, (eZ z.1).2)
        invFun := fun p => ⟨eZ.symm (p.1.1, p.2), trivial⟩
        left_inv := fun ⟨z, _⟩ => by apply Subtype.ext; simp [eZ.symm_apply_apply]
        right_inv := fun ⟨⟨t, _⟩, s⟩ => by simp [eZ.apply_symm_apply]
        contMDiff_toFun := ?_
        contMDiff_invFun := ?_ }
    · have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun z : S => (⟨(eZ z.1).1, trivial⟩ : (⊤ : Opens ℝ))) := by
        rw [ContMDiff.iff_comp_isImmersion (Manifold.IsImmersion.of_opens (⊤ : Opens ℝ))]
        refine ⟨Continuous.subtype_mk (continuous_fst.comp (eZ.continuous.comp continuous_subtype_val)) _, ?_⟩
        exact contDiff_fst.contMDiff.comp (cmdiff_eZ.comp (Manifold.IsImmersion.of_opens S).contMDiff)
      have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun z : S => (eZ z.1).2) :=
        contDiff_snd.contMDiff.comp (cmdiff_eZ.comp (Manifold.IsImmersion.of_opens S).contMDiff)
      exact h1.prodMk h2
    · rw [ContMDiff.iff_comp_isImmersion (Manifold.IsImmersion.of_opens S)]
      refine ⟨Continuous.subtype_mk (eZ.symm.continuous.comp
        (Continuous.prodMk (continuous_subtype_val.comp continuous_fst) continuous_snd)) _, ?_⟩
      exact cmdiff_eZ_symm.comp ((contMDiff_prod_to_self ℝ ℝ).comp
        (((Manifold.IsImmersion.of_opens (⊤ : Opens ℝ)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
  · change (eZ z.1).1 = z.1.1.1
    have hz : (phiFn (eZ z.1)).1 = z.1.1.1 :=
      congrArg (fun p : ℝ × V₃ => p.1) (congrArg Subtype.val (eZ.symm_apply_apply z.1))
    simpa [phiFn] using hz




lemma hfib0_iff (y : V₃) : ((0 : ℝ), y) ∈ Set.range phiFn ↔ y ∈ Set.range (gammaFn 0) := by
  constructor
  · rintro ⟨⟨t, s⟩, h⟩
    have ht : t = 0 := congrArg Prod.fst h
    subst ht
    exact ⟨s, congrArg Prod.snd h⟩
  · rintro ⟨s, h⟩
    exact ⟨(0, s), Prod.ext rfl h⟩

lemma hfib1_iff (y : V₃) : ((1 : ℝ), y) ∈ Set.range phiFn ↔ y ∈ Set.range gammaTilde := by
  constructor
  · rintro ⟨⟨t, s⟩, h⟩
    have ht : t = 1 := congrArg Prod.fst h
    subst ht
    refine ⟨s, ?_⟩
    have hs := congrArg Prod.snd h
    simpa [phiFn, gammaFn, smul_gFn] using hs
  · rintro ⟨s, h⟩
    refine ⟨(1, s), Prod.ext rfl ?_⟩
    simpa [phiFn, gammaFn, smul_gFn] using h

end ZManifold

end

end OMA.P_mo_304217

open scoped Manifold ContDiff

private lemma path_homotopic_homeo_cancel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : Y ≃ₜ X) {a : X} (p q : Path a a)
    (hq : (⟦(p.map e.symm.continuous).trans (q.map e.symm.continuous)⟧ :
        Path.Homotopic.Quotient (e.symm a) (e.symm a)) =
        ⟦(q.map e.symm.continuous).trans (p.map e.symm.continuous)⟧) :
    (⟦p.trans q⟧ : Path.Homotopic.Quotient a a) = ⟦q.trans p⟧ := by
  obtain ⟨H⟩ := Quotient.exact hq
  have hL : ∀ t : unitInterval,
      e (((p.map e.symm.continuous).trans (q.map e.symm.continuous)) t) = (p.trans q) t := fun t => by
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs <;> simp
  have hR : ∀ t : unitInterval,
      e (((q.map e.symm.continuous).trans (p.map e.symm.continuous)) t) = (q.trans p) t := fun t => by
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs <;> simp
  let H' : Path.Homotopy (p.trans q) (q.trans p) :=
    { toFun := fun z => e (H z)
      continuous_toFun := e.continuous.comp H.continuous
      map_zero_left := fun t => (congrArg e (H.map_zero_left t)).trans (hL t)
      map_one_left := fun t => (congrArg e (H.map_one_left t)).trans (hR t)
      prop' := fun t s hs => by
        have hp := congrArg e (H.prop' t s hs)
        rcases hs with rfl | rfl
        · exact hp.trans (by simp)
        · exact hp.trans (by simp) }
  exact Quotient.sound ⟨H'⟩

private noncomputable def fiberHomeo
    {EM EF M F : Type}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF]
    [TopologicalSpace M] [ChartedSpace EM M]
    [TopologicalSpace F] [ChartedSpace EF F]
    (f : M → ℝ) (hf : Continuous f) (y : ℝ) (U : TopologicalSpace.Opens ℝ) (hyU : y ∈ U)
    (φ : (⟨f ⁻¹' U, hf.isOpen_preimage U U.isOpen⟩ : TopologicalSpace.Opens M) ≃ₘ⟮𝓘(ℝ, EM),
        𝓘(ℝ, ℝ).prod 𝓘(ℝ, EF)⟯ (U × F))
    (hφ : ∀ x, (φ x).1.1 = f x.1) : ↥(f ⁻¹' {y}) ≃ₜ F where
  toFun x := (φ ⟨x.1, by change f x.1 ∈ U; rw [show f x.1 = y from x.2]; exact hyU⟩).2
  invFun b :=
    ⟨(φ.symm (⟨y, hyU⟩, b)).1, by
      have h := hφ (φ.symm (⟨y, hyU⟩, b))
      rw [φ.apply_symm_apply] at h
      exact h.symm⟩
  left_inv x := by
    apply Subtype.ext
    have hxU : f x.1 ∈ U := by rw [show f x.1 = y from x.2]; exact hyU
    have h1 : (φ ⟨x.1, hxU⟩).1 = ⟨y, hyU⟩ := by
      apply Subtype.ext
      exact (hφ ⟨x.1, hxU⟩).trans x.2
    have h2 : φ ⟨x.1, hxU⟩ = (⟨y, hyU⟩, (φ ⟨x.1, hxU⟩).2) := by
      ext <;> simp [h1]
    have h3 := congrArg (fun p => (φ.symm p).1) h2.symm
    rw [φ.symm_apply_apply] at h3
    exact h3
  right_inv b := congrArg Prod.snd (φ.apply_symm_apply (⟨y, hyU⟩, b))
  continuous_toFun := by
    refine continuous_snd.comp (φ.continuous.comp ?_)
    exact Continuous.subtype_mk continuous_subtype_val _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_subtype_val.comp (φ.symm.continuous.comp ?_)) _
    exact continuous_const.prodMk continuous_id

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304217.main) := by
  intro hmain
  let instCS : ChartedSpace (ℝ × ℝ) ↥(Set.range OMA.P_mo_304217.phiFn) :=
    OMA.P_mo_304217.eZ.isOpenEmbedding.singletonChartedSpace
  let instMan : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ ↥(Set.range OMA.P_mo_304217.phiFn) :=
    OMA.P_mo_304217.eZ.isOpenEmbedding.isManifold_singleton
  have hbundle :=
    @hmain (ℝ × OMA.P_mo_304217.V₃) ℝ (ℝ × ℝ) _ _ _ _ _ _ _ _ _
      (ℝ × OMA.P_mo_304217.V₃) ℝ _ _ _ _ _ _ _ _ _ _
      (Prod.fst : ℝ × OMA.P_mo_304217.V₃ → ℝ)
      (Set.range OMA.P_mo_304217.phiFn)
      OMA.P_mo_304217.isClosedEmbedding_phiFn.isClosed_range
      instCS instMan
      OMA.P_mo_304217.isSmoothFiberBundle_f
      OMA.P_mo_304217.smoothEmbedding_Z
      OMA.P_mo_304217.isSmoothFiberBundle_fZ
  obtain ⟨hf₀, EF, _, _, _, F, _, _, _, _, _, htriv⟩ := hbundle
  obtain ⟨U₀, h0U₀, φ₀, hφ₀⟩ := htriv 0
  obtain ⟨U₁, h1U₁, φ₁, hφ₁⟩ := htriv 1
  let MZ : TopologicalSpace.Opens (ℝ × OMA.P_mo_304217.V₃) :=
    ⟨(Set.range OMA.P_mo_304217.phiFn)ᶜ,
      OMA.P_mo_304217.isClosedEmbedding_phiFn.isClosed_range.isOpen_compl⟩
  let f₀ : MZ → ℝ := fun x => x.1.1
  let hF₀ : ↥(f₀ ⁻¹' {0}) ≃ₜ F := fiberHomeo f₀ hf₀.continuous 0 U₀ h0U₀ φ₀ hφ₀
  let hF₁ : ↥(f₀ ⁻¹' {1}) ≃ₜ F := fiberHomeo f₀ hf₀.continuous 1 U₁ h1U₁ φ₁ hφ₁
  let hfib0 : ↥(f₀ ⁻¹' {0}) ≃ₜ ↥((Set.range (OMA.P_mo_304217.gammaFn 0))ᶜ) :=
    { toFun := fun x => ⟨x.1.1.2, fun h => x.1.2 (by
        rw [show x.1.1 = (0, x.1.1.2) from Prod.ext x.2 rfl]
        exact (OMA.P_mo_304217.hfib0_iff _).mpr h)⟩
      invFun := fun y => ⟨⟨(0, y.1), fun h => y.2 ((OMA.P_mo_304217.hfib0_iff _).mp h)⟩, rfl⟩
      left_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext; ext
        · exact x.2.symm
        · rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        exact Continuous.subtype_mk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) _
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuous_const.prodMk continuous_subtype_val }
  let hfib1 : ↥(f₀ ⁻¹' {1}) ≃ₜ ↥((Set.range OMA.P_mo_304217.gammaTilde)ᶜ) :=
    { toFun := fun x => ⟨x.1.1.2, fun h => x.1.2 (by
        rw [show x.1.1 = (1, x.1.1.2) from Prod.ext x.2 rfl]
        exact (OMA.P_mo_304217.hfib1_iff _).mpr h)⟩
      invFun := fun y => ⟨⟨(1, y.1), fun h => y.2 ((OMA.P_mo_304217.hfib1_iff _).mp h)⟩, rfl⟩
      left_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext; ext
        · exact x.2.symm
        · rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        exact Continuous.subtype_mk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) _
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuous_const.prodMk continuous_subtype_val }
  let h₀₁ : (ℝ × {z : ℂ // z ≠ 0}) ≃ₜ OMA.P_mo_304217.S3K :=
    ((OMA.P_mo_304217.homeoX₀.symm.trans hfib0.symm).trans hF₀).trans
      (hF₁.symm.trans (hfib1.trans OMA.P_mo_304217.homeoS3K.symm))
  let x₀' := h₀₁.symm OMA.P_mo_304217.x₀
  let pA : Path x₀' x₀' := OMA.P_mo_304217.pathAlpha.map h₀₁.symm.continuous
  let pB : Path x₀' x₀' := OMA.P_mo_304217.pathBeta.map h₀₁.symm.continuous
  have hcomm := OMA.P_mo_304217.pi1_X0_comm x₀'
    (FundamentalGroup.fromPath ⟦pA⟧) (FundamentalGroup.fromPath ⟦pB⟧)
  have hq : (⟦pA.trans pB⟧ : Path.Homotopic.Quotient x₀' x₀') = ⟦pB.trans pA⟧ := by
    have h1 := congrArg FundamentalGroup.toPath hcomm
    have h2 : Path.Homotopic.Quotient.trans ⟦pA⟧ ⟦pB⟧ =
        Path.Homotopic.Quotient.trans ⟦pB⟧ ⟦pA⟧ := h1.symm
    exact (Path.Homotopic.Quotient.mk_trans pA pB).symm.trans
      (h2.trans (Path.Homotopic.Quotient.mk_trans pB pA))
  have hS3K_q := path_homotopic_homeo_cancel h₀₁
    OMA.P_mo_304217.pathAlpha OMA.P_mo_304217.pathBeta hq
  have hS3K_comm :
      (FundamentalGroup.fromPath ⟦OMA.P_mo_304217.pathAlpha⟧) *
        (FundamentalGroup.fromPath ⟦OMA.P_mo_304217.pathBeta⟧) =
      (FundamentalGroup.fromPath ⟦OMA.P_mo_304217.pathBeta⟧) *
        (FundamentalGroup.fromPath ⟦OMA.P_mo_304217.pathAlpha⟧) := by
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.trans
        ⟦OMA.P_mo_304217.pathBeta⟧ ⟦OMA.P_mo_304217.pathAlpha⟧) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.trans
        ⟦OMA.P_mo_304217.pathAlpha⟧ ⟦OMA.P_mo_304217.pathBeta⟧)
    simpa [Path.Homotopic.Quotient.mk_trans] using congrArg FundamentalGroup.fromPath hS3K_q.symm
  exact OMA.P_mo_304217.pi1_S3K_noncomm hS3K_comm
