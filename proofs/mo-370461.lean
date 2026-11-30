import OMAStatements.S_mo_370461
import Mathlib

namespace OMA.MO370461Proof

open MeasureTheory Filter Set Metric OMA.S_mo_370461
open scoped Topology

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The determinant of a continuous linear endomorphism of `E2` in the standard basis. -/
private lemma det_eq_matrix (A : E2 →L[ℝ] E2) :
    A.det = (A (EuclideanSpace.single 0 1)) 0 * (A (EuclideanSpace.single 1 1)) 1 -
      (A (EuclideanSpace.single 1 1)) 0 * (A (EuclideanSpace.single 0 1)) 1 := by
  let b := PiLp.basisFun 2 ℝ (Fin 2)
  have hdet : A.det = (LinearMap.toMatrix b b A.toLinearMap).det := by
    rw [ContinuousLinearMap.det, LinearMap.det_toMatrix]
  rw [hdet, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, b, PiLp.basisFun_apply, PiLp.basisFun_repr,
    EuclideanSpace.single]

private lemma abs_coord_le_norm (x : E2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  simpa only [Real.norm_eq_abs] using this

private lemma norm_single_eq_one (i : Fin 2) : ‖(EuclideanSpace.single i (1 : ℝ) : E2)‖ = 1 := by
  simp [EuclideanSpace.norm_single]

private lemma abs_det_le_two_mul_norm_sq (A : E2 →L[ℝ] E2) :
    |A.det| ≤ 2 * ‖A‖ ^ 2 := by
  rw [det_eq_matrix]
  have h00 : |(A (EuclideanSpace.single 0 1)) 0| ≤ ‖A‖ :=
    (abs_coord_le_norm _ 0).trans ((A.le_opNorm _).trans (by rw [norm_single_eq_one, mul_one]))
  have h01 : |(A (EuclideanSpace.single 1 1)) 0| ≤ ‖A‖ :=
    (abs_coord_le_norm _ 0).trans ((A.le_opNorm _).trans (by rw [norm_single_eq_one, mul_one]))
  have h10 : |(A (EuclideanSpace.single 0 1)) 1| ≤ ‖A‖ :=
    (abs_coord_le_norm _ 1).trans ((A.le_opNorm _).trans (by rw [norm_single_eq_one, mul_one]))
  have h11 : |(A (EuclideanSpace.single 1 1)) 1| ≤ ‖A‖ :=
    (abs_coord_le_norm _ 1).trans ((A.le_opNorm _).trans (by rw [norm_single_eq_one, mul_one]))
  have hsub := abs_sub ((A (EuclideanSpace.single 0 1)) 0 * (A (EuclideanSpace.single 1 1)) 1)
    ((A (EuclideanSpace.single 1 1)) 0 * (A (EuclideanSpace.single 0 1)) 1)
  rw [abs_mul, abs_mul] at hsub
  nlinarith [abs_nonneg ((A (EuclideanSpace.single 0 1)) 0),
    abs_nonneg ((A (EuclideanSpace.single 1 1)) 0),
    abs_nonneg ((A (EuclideanSpace.single 0 1)) 1),
    abs_nonneg ((A (EuclideanSpace.single 1 1)) 1)]

private lemma abs_det_sub_le (A B : E2 →L[ℝ] E2) :
    |A.det - B.det| ≤ 4 * ‖B‖ * ‖A - B‖ + 2 * ‖A - B‖ ^ 2 := by
  rw [det_eq_matrix A, det_eq_matrix B]
  set a00 := (A (EuclideanSpace.single 0 1)) 0
  set a01 := (A (EuclideanSpace.single 1 1)) 0
  set a10 := (A (EuclideanSpace.single 0 1)) 1
  set a11 := (A (EuclideanSpace.single 1 1)) 1
  set b00 := (B (EuclideanSpace.single 0 1)) 0
  set b01 := (B (EuclideanSpace.single 1 1)) 0
  set b10 := (B (EuclideanSpace.single 0 1)) 1
  set b11 := (B (EuclideanSpace.single 1 1)) 1
  have hb00 : |b00| ≤ ‖B‖ :=
    (abs_coord_le_norm _ 0).trans ((B.le_opNorm _).trans (by rw [norm_single_eq_one, mul_one]))
  have hb01 : |b01| ≤ ‖B‖ :=
    (abs_coord_le_norm _ 0).trans ((B.le_opNorm _).trans (by rw [norm_single_eq_one, mul_one]))
  have hb10 : |b10| ≤ ‖B‖ :=
    (abs_coord_le_norm _ 1).trans ((B.le_opNorm _).trans (by rw [norm_single_eq_one, mul_one]))
  have hb11 : |b11| ≤ ‖B‖ :=
    (abs_coord_le_norm _ 1).trans ((B.le_opNorm _).trans (by rw [norm_single_eq_one, mul_one]))
  have hd00 : |a00 - b00| ≤ ‖A - B‖ := by
    have : a00 - b00 = ((A - B) (EuclideanSpace.single 0 1)) 0 := rfl
    rw [this]
    exact (abs_coord_le_norm _ 0).trans (((A - B).le_opNorm _).trans (by rw [norm_single_eq_one, mul_one]))
  have hd01 : |a01 - b01| ≤ ‖A - B‖ := by
    have : a01 - b01 = ((A - B) (EuclideanSpace.single 1 1)) 0 := rfl
    rw [this]
    exact (abs_coord_le_norm _ 0).trans (((A - B).le_opNorm _).trans (by rw [norm_single_eq_one, mul_one]))
  have hd10 : |a10 - b10| ≤ ‖A - B‖ := by
    have : a10 - b10 = ((A - B) (EuclideanSpace.single 0 1)) 1 := rfl
    rw [this]
    exact (abs_coord_le_norm _ 1).trans (((A - B).le_opNorm _).trans (by rw [norm_single_eq_one, mul_one]))
  have hd11 : |a11 - b11| ≤ ‖A - B‖ := by
    have : a11 - b11 = ((A - B) (EuclideanSpace.single 1 1)) 1 := rfl
    rw [this]
    exact (abs_coord_le_norm _ 1).trans (((A - B).le_opNorm _).trans (by rw [norm_single_eq_one, mul_one]))
  have hrew : a00 * a11 - a01 * a10 - (b00 * b11 - b01 * b10) =
      (a00 - b00) * (a11 - b11) + (a00 - b00) * b11 + b00 * (a11 - b11) -
      ((a01 - b01) * (a10 - b10) + (a01 - b01) * b10 + b01 * (a10 - b10)) := by ring
  rw [hrew]
  have h1 := abs_sub ((a00 - b00) * (a11 - b11) + (a00 - b00) * b11 + b00 * (a11 - b11))
    ((a01 - b01) * (a10 - b10) + (a01 - b01) * b10 + b01 * (a10 - b10))
  have h2 := abs_add_le ((a00 - b00) * (a11 - b11) + (a00 - b00) * b11) (b00 * (a11 - b11))
  have h3 := abs_add_le ((a00 - b00) * (a11 - b11)) ((a00 - b00) * b11)
  have h4 := abs_add_le ((a01 - b01) * (a10 - b10) + (a01 - b01) * b10) (b01 * (a10 - b10))
  have h5 := abs_add_le ((a01 - b01) * (a10 - b10)) ((a01 - b01) * b10)
  simp only [abs_mul] at h2 h3 h4 h5
  nlinarith [abs_nonneg (a00 - b00), abs_nonneg (a01 - b01), abs_nonneg (a10 - b10),
    abs_nonneg (a11 - b11), abs_nonneg b00, abs_nonneg b01, abs_nonneg b10, abs_nonneg b11]

/-- The graph of a `C¹` function `γ : ℝ → ℝ` in `E2` has 2D Lebesgue measure zero. -/
private lemma volume_graph_eq_zero {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ) :
    volume {y : E2 | y 1 = γ (y 0)} = 0 := by
  let g : E2 → E2 := fun x =>
    EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (γ (x 0))
  have hsub : {y : E2 | y 1 = γ (y 0)} ⊆ g '' Set.univ := by
    intro y hy
    refine ⟨y, Set.mem_univ y, ?_⟩
    ext i
    fin_cases i
    · simp [g]
    · simp [g]; exact hy.symm
  have hdiff_γ : Differentiable ℝ γ := hγ.differentiable one_ne_zero
  let coord0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let s0 : ℝ →L[ℝ] E2 := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single 0 1)
  let s1 : ℝ →L[ℝ] E2 := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single 1 1)
  have hg_eq : g = fun x => s0 (coord0 x) + s1 (γ (coord0 x)) := by
    ext x i
    fin_cases i <;> simp [g, s0, s1, coord0, EuclideanSpace.single_apply]
  have hfderiv : ∀ x : E2, HasFDerivAt g
      (s0.comp coord0 + s1.comp ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (deriv γ (coord0 x))).comp coord0)) x := by
    intro x
    rw [hg_eq]
    have h0 : HasFDerivAt (fun y : E2 => s0 (coord0 y)) (s0.comp coord0) x :=
      (s0.hasFDerivAt).comp x coord0.hasFDerivAt
    have hγx : HasFDerivAt γ (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (deriv γ (coord0 x))) (coord0 x) :=
      (hdiff_γ (coord0 x)).hasDerivAt.hasFDerivAt
    have h1 : HasFDerivAt (fun y : E2 => s1 (γ (coord0 y)))
        (s1.comp ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (deriv γ (coord0 x))).comp coord0)) x :=
      s1.hasFDerivAt.comp x (hγx.comp x coord0.hasFDerivAt)
    exact h0.add h1
  have hdet0 : ∀ x : E2,
      (s0.comp coord0 + s1.comp ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (deriv γ (coord0 x))).comp coord0)).det = 0 := by
    intro x
    rw [det_eq_matrix]
    have hzero : coord0 (EuclideanSpace.single 1 1) = 0 := by
      simp [coord0, EuclideanSpace.single_apply]
    simp [hzero]
  have himg0 : volume (g '' Set.univ) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x _ => (hfderiv x).hasFDerivWithinAt) (fun x _ => hdet0 x)
  exact measure_mono_null hsub himg0

/-- A bounded open set in `ℝ²` with a `C¹` boundary has boundary of measure zero. -/
private lemma volume_frontier_eq_zero {Ω : Set E2} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (hc1 : HasC1Boundary Ω) :
    volume (frontier Ω) = 0 := by
  have hcomp : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hcov : ∀ p ∈ frontier Ω, ∃ U : Set E2, IsOpen U ∧ p ∈ U ∧ volume (frontier Ω ∩ U) = 0 := by
    intro p hp
    obtain ⟨U, L, γ, hUopen, hpU, hγ, hchar⟩ := hc1 p hp
    refine ⟨U, hUopen, hpU, ?_⟩
    have hsub : frontier Ω ∩ U ⊆ L.symm '' {y : E2 | y 1 = γ (y 0)} := by
      intro x ⟨hxfr, hxU⟩
      refine ⟨L x, ?_, L.symm_apply_apply x⟩
      have hcont_γ : Continuous γ := hγ.continuous
      have hnot_lt : ¬ γ ((L x) 0) < (L x) 1 := by
        intro hlt
        have hVopen : IsOpen {z ∈ U | γ ((L z) 0) < (L z) 1} :=
          hUopen.inter (isOpen_lt (hcont_γ.comp ((EuclideanSpace.proj 0).continuous.comp L.continuous))
            ((EuclideanSpace.proj 1).continuous.comp L.continuous))
        have hVsub : {z ∈ U | γ ((L z) 0) < (L z) 1} ⊆ Ω := fun z ⟨hzU, hzlt⟩ => (hchar z hzU).mpr hzlt
        have hxint : x ∈ interior Ω :=
          mem_interior.mpr ⟨_, hVsub, hVopen, ⟨hxU, hlt⟩⟩
        exact hxfr.2 hxint
      have hnot_gt : ¬ (L x) 1 < γ ((L x) 0) := by
        intro hgt
        have hVopen : IsOpen {z ∈ U | (L z) 1 < γ ((L z) 0)} :=
          hUopen.inter (isOpen_lt ((EuclideanSpace.proj 1).continuous.comp L.continuous)
            (hcont_γ.comp ((EuclideanSpace.proj 0).continuous.comp L.continuous)))
        have hVdisj : Disjoint {z ∈ U | (L z) 1 < γ ((L z) 0)} Ω := by
          rw [Set.disjoint_left]
          intro z ⟨hzU, hzgt⟩ hzΩ
          have := (hchar z hzU).mp hzΩ
          linarith
        have hxnotcl : x ∉ closure Ω := by
          rw [_root_.mem_closure_iff]
          push_neg
          exact ⟨_, hVopen, ⟨hxU, hgt⟩, hVdisj.inter_eq⟩
        exact hxnotcl hxfr.1
      change (L x) 1 = γ ((L x) 0)
      linarith
    have hnull : volume (L.symm '' {y : E2 | y 1 = γ (y 0)}) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        L.symm.toContinuousLinearEquiv.differentiable.differentiableOn
        (volume_graph_eq_zero hγ)
    exact measure_mono_null hsub hnull
  choose U hUopen hpU hUnull using hcov
  have hcover : frontier Ω ⊆ ⋃ p : frontier Ω, U p.1 p.2 := fun p hp =>
    Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hpU p hp⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun p : frontier Ω => U p.1 p.2)
    (fun p => hUopen p.1 p.2) hcover
  have hsub_fin : frontier Ω ⊆ ⋃ p ∈ t, frontier Ω ∩ U p.1 p.2 := by
    intro x hx
    have hx' := ht hx
    simp only [Set.mem_iUnion] at hx' ⊢
    rcases hx' with ⟨p, hp, hxU⟩
    exact ⟨p, hp, hx, hxU⟩
  refine measure_mono_null hsub_fin ?_
  have hunion : (⋃ p ∈ t, frontier Ω ∩ U p.1 p.2) =
      ⋃ p ∈ (t : Set (frontier Ω)), frontier Ω ∩ U p.1 p.2 := rfl
  rw [hunion, measure_biUnion_null_iff t.countable_toSet]
  intro p _
  exact hUnull p.1 p.2

/-- A `C¹` function on a compact closure of an open set has uniformly bounded `fderiv` on `Ω`. -/
private lemma exists_norm_fderiv_bound {Ω : Set E2} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {f : E2 → E2} (hfc1 : ContDiffOn ℝ 1 f (closure Ω)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ M := by
  have hcomp : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hloc : ∀ p ∈ closure Ω, ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ Ω ∩ ball p r, ‖fderiv ℝ f x‖ ≤ M := by
    intro p hp
    obtain ⟨U, hU_nhds, f', hft⟩ := hfc1 p hp 1 le_rfl
    rw [Set.insert_eq_of_mem hp] at hU_nhds
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU_nhds
    let e0 : (ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E2) E2) →L[ℝ] E2 :=
      (continuousMultilinearCurryFin0 ℝ E2 E2).toLinearIsometry.toContinuousLinearMap
    have hcont : ContinuousOn (fun y => ‖f' y 1‖) (closure Ω ∩ closedBall p (r / 2)) :=
      continuous_norm.comp_continuousOn ((hft.cont 1 le_rfl).mono (fun y ⟨hycl, hyb⟩ =>
        hball ⟨Metric.closedBall_subset_ball (by linarith) hyb, hycl⟩))
    have hcomp_loc : IsCompact (closure Ω ∩ closedBall p (r / 2)) :=
      (isCompact_closedBall p (r / 2)).inter_left isClosed_closure
    obtain ⟨M, hM⟩ := hcomp_loc.exists_bound_of_continuousOn hcont
    refine ⟨r / 2, by linarith, ‖e0‖ * max M 0, by positivity,
      fun x ⟨hxΩ, hxb⟩ => ?_⟩
    have hxU : x ∈ U := hball ⟨Metric.ball_subset_ball (by linarith) hxb, subset_closure hxΩ⟩
    have hhas_within : HasFDerivWithinAt f (e0.comp (f' x 1).curryLeft) U x := by
      have h0 := e0.hasFDerivAt.comp_hasFDerivWithinAt x (hft.fderivWithin 0 (by simp) x hxU)
      exact h0.congr (fun y hy => (hft.zero_eq y hy).symm) (hft.zero_eq x hxU).symm
    have hU_nhds_x : U ∈ 𝓝 x := by
      have h1 : Ω ∩ ball p r ⊆ U := fun y ⟨hyΩ, hyb⟩ => hball ⟨hyb, subset_closure hyΩ⟩
      exact Filter.mem_of_superset ((hopen.inter isOpen_ball).mem_nhds
        ⟨hxΩ, Metric.ball_subset_ball (by linarith) hxb⟩) h1
    have hhas : HasFDerivAt f (e0.comp (f' x 1).curryLeft) x :=
      hhas_within.hasFDerivAt hU_nhds_x
    rw [hhas.fderiv]
    have hxmem : x ∈ closure Ω ∩ closedBall p (r / 2) :=
      ⟨subset_closure hxΩ, Metric.ball_subset_closedBall hxb⟩
    have hbd : ‖f' x 1‖ ≤ max M 0 := by
      have h1 := hM x hxmem
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    calc ‖e0.comp (f' x 1).curryLeft‖
        ≤ ‖e0‖ * ‖(f' x 1).curryLeft‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖e0‖ * ‖f' x 1‖ := by rw [ContinuousMultilinearMap.curryLeft_norm]
      _ ≤ ‖e0‖ * max M 0 := mul_le_mul_of_nonneg_left hbd (ContinuousLinearMap.opNorm_nonneg e0)
  choose r hr M hM_nonneg hM_bd using hloc
  have hcover : closure Ω ⊆ ⋃ p : closure Ω, ball p.1 (r p.1 p.2) := fun p hp =>
    Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hr p hp)⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun p : closure Ω => ball p.1 (r p.1 p.2))
    (fun p => isOpen_ball) hcover
  refine ⟨∑ p ∈ t, M p.1 p.2, Finset.sum_nonneg (fun p _ => hM_nonneg p.1 p.2), fun x hxΩ => ?_⟩
  have hxcl : x ∈ ⋃ p ∈ t, ball p.1 (r p.1 p.2) := ht (subset_closure hxΩ)
  simp only [Set.mem_iUnion] at hxcl
  rcases hxcl with ⟨p, hp, hxb⟩
  calc ‖fderiv ℝ f x‖ ≤ M p.1 p.2 := hM_bd p.1 p.2 x ⟨hxΩ, hxb⟩
    _ ≤ ∑ q ∈ t, M q.1 q.2 := Finset.single_le_sum (fun q _ => hM_nonneg q.1 q.2) hp

private lemma continuousOn_fderiv_of_contDiffOn {Ω : Set E2} (hopen : IsOpen Ω)
    {f : E2 → E2} (hfc1 : ContDiffOn ℝ 1 f (closure Ω)) :
    ContinuousOn (fderiv ℝ f) Ω := by
  have h1 : ContDiffOn ℝ 1 f Ω := hfc1.mono subset_closure
  have h2 : ContinuousOn (fderivWithin ℝ f Ω) Ω :=
    h1.continuousOn_fderivWithin hopen.uniqueDiffOn le_rfl
  exact h2.congr fun x hx => (fderivWithin_of_isOpen hopen hx).symm

private lemma exists_norm_bound_on_open {Ω : Set E2} (hbdd : Bornology.IsBounded Ω)
    {f : E2 → E2} (hfc1 : ContDiffOn ℝ 1 f (closure Ω)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Ω, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hfc1.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun x hx => (hM x (subset_closure hx)).trans (le_max_left _ _)⟩

private lemma integrableOn_of_continuousOn_bounded {Ω : Set E2} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {g : E2 → ℝ} (hcont : ContinuousOn g Ω)
    {C : ℝ} (hbd : ∀ x ∈ Ω, ‖g x‖ ≤ C) : IntegrableOn g Ω volume := by
  have hmeas : AEStronglyMeasurable g (volume.restrict Ω) :=
    hcont.aestronglyMeasurable hopen.measurableSet
  have hfin : volume Ω < ⊤ := hbdd.measure_lt_top
  haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  exact Integrable.of_bound hmeas C
    ((ae_restrict_iff' hopen.measurableSet).mpr (Eventually.of_forall hbd))

private lemma real_le_add_sq_div {x δ : ℝ} (hδ : 0 < δ) : x ≤ δ + (1 / δ) * x ^ 2 := by
  have h3 : 0 ≤ δ ^ 2 - δ * x + x ^ 2 := by
    have : δ ^ 2 - δ * x + x ^ 2 = (x - δ / 2) ^ 2 + 3 / 4 * δ ^ 2 := by ring
    rw [this]; positivity
  have h4 : x * δ ≤ δ * δ + x ^ 2 := by linarith
  have h5 : x ≤ (δ * δ + x ^ 2) / δ := (le_div_iff₀ hδ).mpr h4
  calc x ≤ (δ * δ + x ^ 2) / δ := h5
    _ = δ + (1 / δ) * x ^ 2 := by field_simp

private lemma tendsto_L1_of_L2 {Ω : Set E2} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : ℕ → E2 → ℝ}
    (hg_nonneg : ∀ n, ∀ x ∈ Ω, 0 ≤ g n x)
    (hg_int : ∀ n, IntegrableOn (g n) Ω volume)
    (hg2_int : ∀ n, IntegrableOn (fun x => (g n x) ^ 2) Ω volume)
    (hL2 : Tendsto (fun n => ∫ x in Ω, (g n x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in Ω, g n x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set V : ℝ := (volume Ω).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  set δ : ℝ := ε / (2 * (V + 1))
  have hδ_pos : 0 < δ := by positivity
  have hL2_ev : ∀ᶠ n in atTop, ∫ x in Ω, (g n x) ^ 2 < ε * δ / 2 := by
    rw [Metric.tendsto_atTop] at hL2
    obtain ⟨N, hN⟩ := hL2 (ε * δ / 2) (by positivity)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans_lt h1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hL2_ev
  refine ⟨N, fun n hn => ?_⟩
  have hint_nonneg : 0 ≤ ∫ x in Ω, g n x :=
    setIntegral_nonneg hopen.measurableSet (hg_nonneg n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nonneg]
  have hfin : volume Ω < ⊤ := hbdd.measure_lt_top
  haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  have hpoint : ∀ x ∈ Ω, g n x ≤ δ + (1 / δ) * (g n x) ^ 2 := fun x _ => real_le_add_sq_div hδ_pos
  have hconst_int : IntegrableOn (fun _ : E2 => δ) Ω volume := integrableOn_const hfin.ne
  have hle : ∫ x in Ω, g n x ≤ ∫ x in Ω, (δ + (1 / δ) * (g n x) ^ 2) :=
    setIntegral_mono_on (hg_int n) (hconst_int.add ((hg2_int n).const_mul _))
      hopen.measurableSet hpoint
  have hcalc : ∫ x in Ω, (δ + (1 / δ) * (g n x) ^ 2) =
      δ * V + (1 / δ) * ∫ x in Ω, (g n x) ^ 2 := by
    rw [integral_add hconst_int ((hg2_int n).const_mul _),
      setIntegral_const, smul_eq_mul, mul_comm, integral_const_mul]
    rfl
  rw [hcalc] at hle
  have hterm1 : δ * V < ε / 2 := by
    have : δ * V = ε * V / (2 * (V + 1)) := by dsimp only [δ]; ring
    rw [this, div_lt_iff₀ (by positivity : 0 < 2 * (V + 1))]
    nlinarith
  have hterm2 : (1 / δ) * ∫ x in Ω, (g n x) ^ 2 < ε / 2 := by
    have hlt := hN n hn
    calc (1 / δ) * ∫ x in Ω, (g n x) ^ 2 < (1 / δ) * (ε * δ / 2) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε / 2 := by field_simp
  linarith

end OMA.MO370461Proof

open MeasureTheory Filter Set Metric OMA.S_mo_370461 OMA.MO370461Proof in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_370461.main := by
  intro Ω₁ Ω₂ hΩ₁_open hΩ₂_open _hΩ₁_conn _hΩ₂_conn hΩ₁_bdd hΩ₂_bdd _hΩ₁_bdry_ne _hΩ₂_bdry_ne
    hΩ₁_c1 hΩ₂_c1 f_n f hfn_c1 hfn_bij hfn_det hf_c1 hf_maps hconv_L2 hconv_grad
  -- Suppose for contradiction that `f '' closure Ω₁` misses a point of `closure Ω₂`.
  by_contra hnot_surj
  have hK_comp : IsCompact (f '' closure Ω₁) :=
    hΩ₁_bdd.isCompact_closure.image_of_continuousOn hf_c1.continuousOn
  have hK_closed : IsClosed (f '' closure Ω₁) := hK_comp.isClosed
  have hK_sub : f '' closure Ω₁ ⊆ closure Ω₂ := hf_maps.image_subset
  have hmiss : (Ω₂ \ (f '' closure Ω₁)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hcl_sub : closure Ω₂ ⊆ f '' closure Ω₁ := closure_minimal hemp hK_closed
    exact hnot_surj hcl_sub
  obtain ⟨y₀, hy₀_Ω₂, hy₀_notK⟩ := hmiss
  have hdiff_open : IsOpen (Ω₂ \ (f '' closure Ω₁)) := hΩ₂_open.sdiff hK_closed
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hdiff_open y₀ ⟨hy₀_Ω₂, hy₀_notK⟩
  -- Define the 1-Lipschitz bump function `φ(y) = max (r - ‖y - y₀‖) 0`.
  let φ : E2 → ℝ := fun y => max (r - ‖y - y₀‖) 0
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_nonneg : ∀ y, 0 ≤ φ y := fun y => le_max_right _ _
  have hφ_le_r : ∀ y, φ y ≤ r := fun y => max_le (by linarith [norm_nonneg (y - y₀)]) (le_of_lt hr_pos)
  have hφ_lip : ∀ y₁ y₂ : E2, |φ y₁ - φ y₂| ≤ ‖y₁ - y₂‖ := by
    intro y₁ y₂
    have h1 : |(r - ‖y₁ - y₀‖) - (r - ‖y₂ - y₀‖)| ≤ ‖y₁ - y₂‖ := by
      have : (r - ‖y₁ - y₀‖) - (r - ‖y₂ - y₀‖) = ‖y₂ - y₀‖ - ‖y₁ - y₀‖ := by ring
      rw [this]
      calc |‖y₂ - y₀‖ - ‖y₁ - y₀‖| ≤ ‖(y₂ - y₀) - (y₁ - y₀)‖ := abs_norm_sub_norm_le _ _
        _ = ‖y₂ - y₁‖ := by rw [sub_sub_sub_cancel_right]
        _ = ‖y₁ - y₂‖ := norm_sub_rev _ _
    have h2 : |max (r - ‖y₁ - y₀‖) 0 - max (r - ‖y₂ - y₀‖) 0| ≤
        |(r - ‖y₁ - y₀‖) - (r - ‖y₂ - y₀‖)| := abs_max_sub_max_le_abs _ _ 0
    exact h2.trans h1
  have hφ_zero_f : ∀ x ∈ Ω₁, φ (f x) = 0 := by
    intro x hx
    have hfx_K : f x ∈ f '' closure Ω₁ := ⟨x, subset_closure hx, rfl⟩
    have hnot_ball : f x ∉ ball y₀ r := fun hb => (hball_sub hb).2 hfx_K
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot_ball
    exact max_eq_right (by linarith)
  -- Step 1: `∫ y in Ω₂, φ y > 0`.
  have hpos_int : 0 < ∫ y in Ω₂, φ y := by
    have hφ_int : IntegrableOn φ Ω₂ volume :=
      integrableOn_of_continuousOn_bounded hΩ₂_open hΩ₂_bdd hφ_cont.continuousOn
        (fun y _ => by rw [Real.norm_of_nonneg (hφ_nonneg y)]; exact hφ_le_r y)
    have hhalf_sub : ball y₀ (r / 2) ⊆ Ω₂ :=
      (Metric.ball_subset_ball (by linarith)).trans (fun y hy => (hball_sub hy).1)
    have h1 : ∫ y in ball y₀ (r / 2), (r / 2 : ℝ) ≤ ∫ y in ball y₀ (r / 2), φ y := by
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        (hφ_int.mono_set hhalf_sub) measurableSet_ball fun y hy => ?_
      rw [Metric.mem_ball, dist_eq_norm] at hy
      exact le_max_of_le_left (by linarith)
    have h2 : ∫ y in ball y₀ (r / 2), φ y ≤ ∫ y in Ω₂, φ y :=
      setIntegral_mono_set hφ_int (Eventually.of_forall hφ_nonneg) (Eventually.of_forall hhalf_sub)
    have hvol_pos : 0 < (volume (ball y₀ (r / 2))).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume y₀ (by linarith)).ne' measure_ball_lt_top.ne
    have hconst : ∫ _y in ball y₀ (r / 2), (r / 2 : ℝ) = (volume (ball y₀ (r / 2))).toReal * (r / 2) := by
      rw [setIntegral_const, smul_eq_mul]; rfl
    rw [hconst] at h1
    have hprod_pos : 0 < (volume (ball y₀ (r / 2))).toReal * (r / 2) := by positivity
    linarith
  -- Step 2: Change of variables gives `∫ y in Ω₂, φ y = ∫ x in Ω₁, (fderiv ℝ (f_n n) x).det * φ (f_n n x)`.
  have hfr1_null : volume (frontier Ω₁) = 0 := volume_frontier_eq_zero hΩ₁_open hΩ₁_bdd hΩ₁_c1
  have hfr2_null : volume (frontier Ω₂) = 0 := volume_frontier_eq_zero hΩ₂_open hΩ₂_bdd hΩ₂_c1
  have hcov_eq : ∀ n : ℕ, ∫ y in Ω₂, φ y = ∫ x in Ω₁, (fderiv ℝ (f_n n) x).det * φ (f_n n x) := by
    intro n
    have hdiff_fr : DifferentiableOn ℝ (f_n n) (frontier Ω₁) :=
      ((hfn_c1 n).differentiableOn one_ne_zero).mono frontier_subset_closure
    have himg_fr_null : volume (f_n n '' frontier Ω₁) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff_fr hfr1_null
    have hcl_eq : f_n n '' Ω₁ ∪ f_n n '' frontier Ω₁ = closure Ω₂ := by
      have h1 : Ω₁ ∪ frontier Ω₁ = closure Ω₁ := by
        ext x
        simp only [Set.mem_union, frontier, Set.mem_diff, hΩ₁_open.interior_eq]
        exact ⟨fun h => h.elim (fun hx => subset_closure hx) And.left,
          fun hx => (Classical.em (x ∈ Ω₁)).elim Or.inl fun h => Or.inr ⟨hx, h⟩⟩
      rw [← Set.image_union, h1, (hfn_bij n).image_eq]
    have hae_eq : (f_n n '' Ω₁ : Set E2) =ᵐ[volume] Ω₂ := by
      have h1 : (f_n n '' Ω₁ : Set E2) =ᵐ[volume] closure Ω₂ := by
        rw [ae_eq_set]
        refine ⟨?_, ?_⟩
        · have hsub : f_n n '' Ω₁ ⊆ closure Ω₂ := by rw [← hcl_eq]; exact Set.subset_union_left
          rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
        · have hsub : closure Ω₂ \ (f_n n '' Ω₁) ⊆ f_n n '' frontier Ω₁ := by
            intro y ⟨hycl, hynot⟩
            rw [← hcl_eq] at hycl
            exact hycl.resolve_left hynot
          exact measure_mono_null hsub himg_fr_null
      have h2 : (Ω₂ : Set E2) =ᵐ[volume] closure Ω₂ := by
        rw [ae_eq_set]
        refine ⟨?_, ?_⟩
        · rw [Set.sdiff_eq_empty.mpr subset_closure, measure_empty]
        · have hsub : closure Ω₂ \ Ω₂ ⊆ frontier Ω₂ := by
            intro y ⟨hycl, hynot⟩
            exact ⟨hycl, by rwa [hΩ₂_open.interior_eq]⟩
          exact measure_mono_null hsub hfr2_null
      exact h1.trans h2.symm
    have hhas : ∀ x ∈ Ω₁, HasFDerivWithinAt (f_n n) (fderiv ℝ (f_n n) x) Ω₁ x := by
      intro x hx
      have hd : DifferentiableWithinAt ℝ (f_n n) (closure Ω₁) x :=
        ((hfn_c1 n).differentiableOn one_ne_zero) x (subset_closure hx)
      exact (hd.differentiableAt (Filter.mem_of_superset (hΩ₁_open.mem_nhds hx) subset_closure)).hasFDerivAt.hasFDerivWithinAt
    have hinj : Set.InjOn (f_n n) Ω₁ := (hfn_bij n).injOn.mono subset_closure
    rw [← setIntegral_congr_set hae_eq]
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hΩ₁_open.measurableSet hhas hinj φ]
    refine setIntegral_congr_fun hΩ₁_open.measurableSet fun x hx => ?_
    rw [smul_eq_mul, abs_of_pos (hfn_det n x hx)]
  -- Step 3: Show `∫ x in Ω₁, (fderiv ℝ (f_n n) x).det * φ (f_n n x) → 0`.
  obtain ⟨Mf, hMf_nonneg, hMf_bd⟩ := exists_norm_fderiv_bound hΩ₁_open hΩ₁_bdd hf_c1
  have hcont_df : ContinuousOn (fderiv ℝ f) Ω₁ := continuousOn_fderiv_of_contDiffOn hΩ₁_open hf_c1
  have hcont_f : ContinuousOn f Ω₁ := hf_c1.continuousOn.mono subset_closure
  obtain ⟨Bf, _, hBf_bd⟩ := exists_norm_bound_on_open hΩ₁_bdd hf_c1
  have hL1_f : Tendsto (fun n => ∫ x in Ω₁, ‖f_n n x - f x‖) atTop (𝓝 0) := by
    refine tendsto_L1_of_L2 hΩ₁_open hΩ₁_bdd (fun _ _ _ => norm_nonneg _) ?_ ?_ hconv_L2
    · intro n
      obtain ⟨Bn, _, hBn_bd⟩ := exists_norm_bound_on_open hΩ₁_bdd (hfn_c1 n)
      refine integrableOn_of_continuousOn_bounded hΩ₁_open hΩ₁_bdd
        (((hfn_c1 n).continuousOn.mono subset_closure).sub hcont_f).norm
        (fun x hx => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          calc ‖f_n n x - f x‖ ≤ ‖f_n n x‖ + ‖f x‖ := norm_sub_le _ _
            _ ≤ Bn + Bf := add_le_add (hBn_bd x hx) (hBf_bd x hx))
    · intro n
      obtain ⟨Bn, _, hBn_bd⟩ := exists_norm_bound_on_open hΩ₁_bdd (hfn_c1 n)
      refine integrableOn_of_continuousOn_bounded hΩ₁_open hΩ₁_bdd
        ((((hfn_c1 n).continuousOn.mono subset_closure).sub hcont_f).norm.pow 2)
        (fun x hx => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 : ‖f_n n x - f x‖ ≤ Bn + Bf := (norm_sub_le _ _).trans (add_le_add (hBn_bd x hx) (hBf_bd x hx))
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
  have hL1_df : Tendsto (fun n => ∫ x in Ω₁, ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖) atTop (𝓝 0) := by
    refine tendsto_L1_of_L2 hΩ₁_open hΩ₁_bdd (fun _ _ _ => norm_nonneg _) ?_ ?_ hconv_grad
    · intro n
      obtain ⟨Mn, _, hMn_bd⟩ := exists_norm_fderiv_bound hΩ₁_open hΩ₁_bdd (hfn_c1 n)
      refine integrableOn_of_continuousOn_bounded hΩ₁_open hΩ₁_bdd
        ((continuousOn_fderiv_of_contDiffOn hΩ₁_open (hfn_c1 n)).sub hcont_df).norm
        (fun x hx => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (add_le_add (hMn_bd x hx) (hMf_bd x hx)))
    · intro n
      obtain ⟨Mn, _, hMn_bd⟩ := exists_norm_fderiv_bound hΩ₁_open hΩ₁_bdd (hfn_c1 n)
      refine integrableOn_of_continuousOn_bounded hΩ₁_open hΩ₁_bdd
        (((continuousOn_fderiv_of_contDiffOn hΩ₁_open (hfn_c1 n)).sub hcont_df).norm.pow 2)
        (fun x hx => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 : ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ≤ Mn + Mf :=
            (norm_sub_le _ _).trans (add_le_add (hMn_bd x hx) (hMf_bd x hx))
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
  have htend0 : Tendsto (fun n => ∫ x in Ω₁, (fderiv ℝ (f_n n) x).det * φ (f_n n x)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n =>
        4 * r * Mf * (∫ x in Ω₁, ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖) +
        2 * r * (∫ x in Ω₁, ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2) +
        2 * Mf ^ 2 * (∫ x in Ω₁, ‖f_n n x - f x‖)) atTop (𝓝 0) := by
      have h1 := hL1_df.const_mul (4 * r * Mf)
      have h2 := hconv_grad.const_mul (2 * r)
      have h3 := hL1_f.const_mul (2 * Mf ^ 2)
      simpa using (h1.add h2).add h3
    refine squeeze_zero (fun n => setIntegral_nonneg hΩ₁_open.measurableSet fun x hx =>
      mul_nonneg (le_of_lt (hfn_det n x hx)) (hφ_nonneg _)) (fun n => ?_) hupper
    obtain ⟨Mn, hMn_nonneg, hMn_bd⟩ := exists_norm_fderiv_bound hΩ₁_open hΩ₁_bdd (hfn_c1 n)
    obtain ⟨Bn, _, hBn_bd⟩ := exists_norm_bound_on_open hΩ₁_bdd (hfn_c1 n)
    have hcont_dfn := continuousOn_fderiv_of_contDiffOn hΩ₁_open (hfn_c1 n)
    have hcont_fn : ContinuousOn (f_n n) Ω₁ := (hfn_c1 n).continuousOn.mono subset_closure
    have hint_lhs : IntegrableOn (fun x => (fderiv ℝ (f_n n) x).det * φ (f_n n x)) Ω₁ volume := by
      refine integrableOn_of_continuousOn_bounded (C := 2 * Mn ^ 2 * r) hΩ₁_open hΩ₁_bdd
        ((ContinuousLinearMap.continuous_det.comp_continuousOn hcont_dfn).mul
          (hφ_cont.comp_continuousOn hcont_fn))
        (fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nonneg _)]
      have hdet_bd : |(fderiv ℝ (f_n n) x).det| ≤ 2 * Mn ^ 2 :=
        (abs_det_le_two_mul_norm_sq _).trans (by nlinarith [hMn_bd x hx, norm_nonneg (fderiv ℝ (f_n n) x)])
      exact mul_le_mul hdet_bd (hφ_le_r _) (hφ_nonneg _) (by positivity)
    have hint1 : IntegrableOn (fun x => ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖) Ω₁ volume :=
      integrableOn_of_continuousOn_bounded hΩ₁_open hΩ₁_bdd (hcont_dfn.sub hcont_df).norm
        (fun x hx => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (add_le_add (hMn_bd x hx) (hMf_bd x hx)))
    have hint2 : IntegrableOn (fun x => ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2) Ω₁ volume :=
      integrableOn_of_continuousOn_bounded hΩ₁_open hΩ₁_bdd ((hcont_dfn.sub hcont_df).norm.pow 2)
        (fun x hx => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (add_le_add (hMn_bd x hx) (hMf_bd x hx))) 2)
    have hint3 : IntegrableOn (fun x => ‖f_n n x - f x‖) Ω₁ volume :=
      integrableOn_of_continuousOn_bounded hΩ₁_open hΩ₁_bdd (hcont_fn.sub hcont_f).norm
        (fun x hx => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (add_le_add (hBn_bd x hx) (hBf_bd x hx)))
    have hpt : ∀ x ∈ Ω₁, (fderiv ℝ (f_n n) x).det * φ (f_n n x) ≤
        4 * r * Mf * ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ +
        2 * r * ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2 +
        2 * Mf ^ 2 * ‖f_n n x - f x‖ := by
      intro x hx
      have hsplit : (fderiv ℝ (f_n n) x).det * φ (f_n n x) =
          ((fderiv ℝ (f_n n) x).det - (fderiv ℝ f x).det) * φ (f_n n x) +
          (fderiv ℝ f x).det * (φ (f_n n x) - φ (f x)) := by
        rw [hφ_zero_f x hx, sub_zero]; ring
      rw [hsplit]
      have hdet_sub := abs_det_sub_le (fderiv ℝ (f_n n) x) (fderiv ℝ f x)
      have hdet_f : |(fderiv ℝ f x).det| ≤ 2 * Mf ^ 2 :=
        (abs_det_le_two_mul_norm_sq _).trans (by nlinarith [hMf_bd x hx, norm_nonneg (fderiv ℝ f x)])
      have ht1 : ((fderiv ℝ (f_n n) x).det - (fderiv ℝ f x).det) * φ (f_n n x) ≤
          (4 * Mf * ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ + 2 * ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2) * r := by
        have h1 : ((fderiv ℝ (f_n n) x).det - (fderiv ℝ f x).det) * φ (f_n n x) ≤
            |(fderiv ℝ (f_n n) x).det - (fderiv ℝ f x).det| * φ (f_n n x) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (hφ_nonneg _)
        have h2 : |(fderiv ℝ (f_n n) x).det - (fderiv ℝ f x).det| ≤
            4 * Mf * ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ + 2 * ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2 := by
          have := hMf_bd x hx
          nlinarith [norm_nonneg (fderiv ℝ (f_n n) x - fderiv ℝ f x)]
        exact h1.trans (mul_le_mul h2 (hφ_le_r _) (hφ_nonneg _) (by positivity))
      have ht2 : (fderiv ℝ f x).det * (φ (f_n n x) - φ (f x)) ≤ 2 * Mf ^ 2 * ‖f_n n x - f x‖ := by
        calc (fderiv ℝ f x).det * (φ (f_n n x) - φ (f x))
            ≤ |(fderiv ℝ f x).det * (φ (f_n n x) - φ (f x))| := le_abs_self _
          _ = |(fderiv ℝ f x).det| * |φ (f_n n x) - φ (f x)| := abs_mul _ _
          _ ≤ (2 * Mf ^ 2) * ‖f_n n x - f x‖ :=
              mul_le_mul hdet_f (hφ_lip _ _) (abs_nonneg _) (by positivity)
      linarith
    have hint1' : IntegrableOn (fun x => 4 * r * Mf * ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖) Ω₁ volume :=
      hint1.const_mul (4 * r * Mf)
    have hint2' : IntegrableOn (fun x => 2 * r * ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2) Ω₁ volume :=
      hint2.const_mul (2 * r)
    have hint3' : IntegrableOn (fun x => 2 * Mf ^ 2 * ‖f_n n x - f x‖) Ω₁ volume :=
      hint3.const_mul (2 * Mf ^ 2)
    have hint12 : IntegrableOn (fun x => 4 * r * Mf * ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ +
        2 * r * ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2) Ω₁ volume := hint1'.add hint2'
    have hint123 : IntegrableOn (fun x => 4 * r * Mf * ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ +
        2 * r * ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2 +
        2 * Mf ^ 2 * ‖f_n n x - f x‖) Ω₁ volume := hint12.add hint3'
    calc ∫ x in Ω₁, (fderiv ℝ (f_n n) x).det * φ (f_n n x)
        ≤ ∫ x in Ω₁, (4 * r * Mf * ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ +
            2 * r * ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2 +
            2 * Mf ^ 2 * ‖f_n n x - f x‖) :=
          setIntegral_mono_on hint_lhs hint123 hΩ₁_open.measurableSet hpt
      _ = _ := by
          rw [integral_add hint12 hint3', integral_add hint1' hint2',
            integral_const_mul, integral_const_mul, integral_const_mul]
  -- Step 4: Constant sequence `∫ y in Ω₂, φ y` tends to `0`, contradicting `hpos_int`.
  have hconst_tend : Tendsto (fun _ : ℕ => ∫ y in Ω₂, φ y) atTop (𝓝 0) := by
    simpa only [← hcov_eq] using htend0
  have heq0 : ∫ y in Ω₂, φ y = 0 := tendsto_nhds_unique tendsto_const_nhds hconst_tend
  linarith
