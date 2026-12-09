import OMAStatements.S_mo_482083
import Mathlib

namespace OMAProof_mo_482083

open OMA.S_mo_482083
open scoped RealInnerProductSpace Cardinal Topology

/-! ### Section 1: Euclidean coordinate helpers and ellipsoid metrics -/

private def zCoord {n : ℕ} (x : Euc (n + 1)) : ℝ :=
  x (Fin.last n)

private def wInner {n : ℕ} (u v : Euc (n + 1)) : ℝ :=
  ∑ i : Fin n, u i.castSucc * v i.castSucc

private def wNormSq {n : ℕ} (x : Euc (n + 1)) : ℝ :=
  ∑ i : Fin n, (x i.castSucc) ^ 2

private lemma inner_eq_sum {m : ℕ} (u v : Euc m) :
    ⟪u, v⟫ = ∑ i : Fin m, u i * v i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

private lemma norm_sq_eq_sum {m : ℕ} (x : Euc m) :
    ‖x‖ ^ 2 = ∑ i : Fin m, (x i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

private lemma inner_split {n : ℕ} (u v : Euc (n + 1)) :
    ⟪u, v⟫ = wInner u v + zCoord u * zCoord v := by
  rw [inner_eq_sum, Fin.sum_univ_castSucc]
  rfl

private lemma norm_sq_split {n : ℕ} (x : Euc (n + 1)) :
    ‖x‖ ^ 2 = wNormSq x + (zCoord x) ^ 2 := by
  rw [norm_sq_eq_sum, Fin.sum_univ_castSucc]
  rfl

private lemma wNormSq_eq_wInner {n : ℕ} (x : Euc (n + 1)) :
    wNormSq x = wInner x x := by
  unfold wNormSq wInner
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma wNormSq_nonneg {n : ℕ} (x : Euc (n + 1)) : 0 ≤ wNormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma wNormSq_eq_one_sub {n : ℕ} {x : Euc (n + 1)} (hx : ‖x‖ = 1) :
    wNormSq x = 1 - (zCoord x) ^ 2 := by
  have h := norm_sq_split x
  rw [hx, one_pow] at h
  linarith

private lemma abs_zCoord_le_one {n : ℕ} {x : Euc (n + 1)} (hx : ‖x‖ = 1) :
    |zCoord x| ≤ 1 := by
  have h1 : (zCoord x) ^ 2 ≤ 1 := by
    have := wNormSq_nonneg x
    have := wNormSq_eq_one_sub hx
    linarith
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma zCoord_mem_Icc {n : ℕ} {x : Euc (n + 1)} (hx : ‖x‖ = 1) :
    zCoord x ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_zCoord_le_one hx)

private lemma wInner_tangent {n : ℕ} {x v : Euc (n + 1)} (hv : IsTangent x v) :
    wInner x v = -(zCoord x * zCoord v) := by
  have h := inner_split x v
  change ⟪x, v⟫ = 0 at hv
  linarith

private lemma wInner_sq_le {n : ℕ} (u v : Euc (n + 1)) :
    (wInner u v) ^ 2 ≤ wNormSq u * wNormSq v := by
  simpa only [wInner, wNormSq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin n => u i.castSucc) (fun i : Fin n => v i.castSucc)

private noncomputable def projTan {n : ℕ} (x v : Euc (n + 1)) : Euc (n + 1) :=
  v - ⟪x, v⟫ • x

private lemma projTan_isTangent {n : ℕ} {x : Euc (n + 1)} (hx : ‖x‖ = 1)
    (v : Euc (n + 1)) : IsTangent x (projTan x v) := by
  change ⟪x, v - ⟪x, v⟫ • x⟫ = 0
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx]
  ring

private lemma projTan_eq_self {n : ℕ} {x v : Euc (n + 1)} (hv : IsTangent x v) :
    projTan x v = v := by
  unfold projTan
  change ⟪x, v⟫ = 0 at hv
  rw [hv, zero_smul, sub_zero]

private noncomputable def evalExt {n : ℕ} (g : SmoothRiemannianMetric n)
    (x u v : Euc (n + 1)) : ℝ :=
  if hx : ‖x‖ = 1 then
    g.eval ⟨x, hx⟩ ⟨projTan x u, projTan_isTangent hx u⟩
      ⟨projTan x v, projTan_isTangent hx v⟩
  else 0

private lemma evalExt_eq_eval {n : ℕ} (g : SmoothRiemannianMetric n)
    (x : UnitSphere n) (u v : TangentVec x) :
    evalExt g x.1 u.1 v.1 = g.eval x u v := by
  unfold evalExt
  rw [dif_pos x.2]
  congr 1
  · exact Subtype.ext (projTan_eq_self u.2)
  · exact Subtype.ext (projTan_eq_self v.2)

private lemma evalExt_self_nonneg {n : ℕ} (g : SmoothRiemannianMetric n)
    (x u : Euc (n + 1)) : 0 ≤ evalExt g x u u := by
  unfold evalExt
  split_ifs with hx
  · by_cases h0 : projTan x u = 0
    · rcases g.smooth with ⟨U, B, _, hU, _, hB⟩
      rw [hB ⟨x, hx⟩ ⟨projTan x u, projTan_isTangent hx u⟩
        ⟨projTan x u, projTan_isTangent hx u⟩]
      simp [h0]
    · exact le_of_lt (g.pos_def ⟨x, hx⟩ ⟨projTan x u, projTan_isTangent hx u⟩ h0)
  · exact le_rfl

private def scaleFactor {n : ℕ} (A B : ℝ) (i : Fin (n + 1)) : ℝ :=
  if i = Fin.last n then B else A

private def diagFn {n : ℕ} (A B : ℝ) (x : Euc (n + 1)) : Euc (n + 1) :=
  WithLp.toLp 2 fun i => scaleFactor A B i * x i

private lemma diagFn_add {n : ℕ} (A B : ℝ) (x y : Euc (n + 1)) :
    diagFn A B (x + y) = diagFn A B x + diagFn A B y := by
  ext i
  change scaleFactor A B i * (x i + y i) = scaleFactor A B i * x i + scaleFactor A B i * y i
  ring

private lemma diagFn_smul {n : ℕ} (A B c : ℝ) (x : Euc (n + 1)) :
    diagFn A B (c • x) = c • diagFn A B x := by
  ext i
  change scaleFactor A B i * (c * x i) = c * (scaleFactor A B i * x i)
  ring

private noncomputable def diagCLM (n : ℕ) (A B : ℝ) : Euc (n + 1) →L[ℝ] Euc (n + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := diagFn A B
      map_add' := diagFn_add A B
      map_smul' := diagFn_smul A B }

private lemma diagCLM_apply_castSucc {n : ℕ} (A B : ℝ) (x : Euc (n + 1)) (i : Fin n) :
    diagCLM n A B x i.castSucc = A * x i.castSucc := by
  change scaleFactor A B i.castSucc * x i.castSucc = A * x i.castSucc
  simp [scaleFactor, Fin.castSucc_ne_last]

private lemma diagCLM_apply_last {n : ℕ} (A B : ℝ) (x : Euc (n + 1)) :
    diagCLM n A B x (Fin.last n) = B * x (Fin.last n) := by
  change scaleFactor A B (Fin.last n) * x (Fin.last n) = B * x (Fin.last n)
  simp [scaleFactor]

private lemma inner_diagCLM {n : ℕ} (A B : ℝ) (u v : Euc (n + 1)) :
    ⟪diagCLM n A B u, diagCLM n A B v⟫ = A ^ 2 * wInner u v + B ^ 2 * zCoord u * zCoord v := by
  rw [inner_split]
  simp only [wInner, zCoord, diagCLM_apply_castSucc, diagCLM_apply_last, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · ring

private lemma diagCLM_comp_inv {n : ℕ} {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (x : Euc (n + 1)) : diagCLM n A⁻¹ B⁻¹ (diagCLM n A B x) = x := by
  ext i
  by_cases hi : i = Fin.last n
  · subst hi
    rw [diagCLM_apply_last, diagCLM_apply_last]
    field_simp [hB]
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    rw [diagCLM_apply_castSucc, diagCLM_apply_castSucc]
    field_simp [hA]

private lemma diagCLM_inv_comp {n : ℕ} {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (x : Euc (n + 1)) : diagCLM n A B (diagCLM n A⁻¹ B⁻¹ x) = x := by
  simpa [inv_inv] using diagCLM_comp_inv (inv_ne_zero hA) (inv_ne_zero hB) x

private noncomputable def diagCLE (n : ℕ) {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) :
    Euc (n + 1) ≃L[ℝ] Euc (n + 1) :=
  ContinuousLinearEquiv.equivOfInverse (diagCLM n A B) (diagCLM n A⁻¹ B⁻¹)
    (diagCLM_comp_inv hA hB) (diagCLM_inv_comp hA hB)

private lemma inner_diagCLM_inv_left {n : ℕ} {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (x v : Euc (n + 1)) :
    ⟪diagCLM n A⁻¹ B⁻¹ x, diagCLM n A B v⟫ = ⟪x, v⟫ := by
  rw [inner_split, inner_split]
  simp only [wInner, zCoord, diagCLM_apply_castSucc, diagCLM_apply_last]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hA]
  · field_simp [hB]

private noncomputable def ellipsoidBilin (n : ℕ) (A B : ℝ) :
    Euc (n + 1) →L[ℝ] Euc (n + 1) →L[ℝ] ℝ :=
  ((innerSL ℝ).comp (diagCLM n A B)).flip.comp (diagCLM n A B)

private lemma ellipsoidBilin_apply {n : ℕ} (A B : ℝ) (u v : Euc (n + 1)) :
    ellipsoidBilin n A B u v = ⟪diagCLM n A B u, diagCLM n A B v⟫ := by
  simp [ellipsoidBilin, real_inner_comm]

private lemma ellipsoidMetric_symm {n : ℕ} (A B : ℝ)
    (x : UnitSphere n) (u v : TangentVec x) :
    ⟪diagCLM n A B u.1, diagCLM n A B v.1⟫ = ⟪diagCLM n A B v.1, diagCLM n A B u.1⟫ :=
  real_inner_comm _ _

private lemma ellipsoidMetric_pos_def {n : ℕ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (x : UnitSphere n) (u : TangentVec x) (hu : u.1 ≠ 0) :
    0 < ⟪diagCLM n A B u.1, diagCLM n A B u.1⟫ := by
  rw [real_inner_self_eq_norm_sq]
  have hne : diagCLM n A B u.1 ≠ 0 := by
    intro h
    apply hu
    have := congrArg (diagCLM n A⁻¹ B⁻¹) h
    rw [diagCLM_comp_inv hA.ne' hB.ne', map_zero] at this
    exact this
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

private lemma ellipsoidMetric_smooth {n : ℕ} (A B : ℝ) :
    ∃ (U : Set (Euc (n + 1)))
      (BM : Euc (n + 1) → Euc (n + 1) →L[ℝ] Euc (n + 1) →L[ℝ] ℝ),
      IsOpen U ∧ UnitSphereSet n ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) BM U ∧
      ∀ (x : UnitSphere n) (u v : TangentVec x),
        ⟪diagCLM n A B u.1, diagCLM n A B v.1⟫ = BM x.1 u.1 v.1 :=
  ⟨Set.univ, fun _ => ellipsoidBilin n A B, isOpen_univ, Set.subset_univ _,
    contDiffOn_const, fun _ u v => (ellipsoidBilin_apply A B u.1 v.1).symm⟩

private noncomputable def ellipsoidMetric (n : ℕ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    SmoothRiemannianMetric n where
  eval := fun _ u v => ⟪diagCLM n A B u.1, diagCLM n A B v.1⟫
  symm := ellipsoidMetric_symm A B
  pos_def := ellipsoidMetric_pos_def hA hB
  smooth := ellipsoidMetric_smooth A B

private lemma frontier_closedBall_zero_one (n : ℕ) :
    frontier (Metric.closedBall (0 : Euc (n + 1)) 1) = UnitSphereSet n := by
  rw [frontier, Metric.isClosed_closedBall.closure_eq]
  ext x
  simp only [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, UnitSphereSet,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hle, hnotint⟩
    by_contra hne
    have hlt : ‖x‖ < 1 := lt_of_le_of_ne hle hne
    apply hnotint
    have hsub : Metric.ball (0 : Euc (n + 1)) 1 ⊆ interior (Metric.closedBall 0 1) :=
      interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
    exact hsub (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
  · intro hx
    refine ⟨hx.le, fun hint => ?_⟩
    obtain ⟨ε, hε, hball0⟩ := Metric.isOpen_iff.mp isOpen_interior x hint
    have hball := hball0.trans interior_subset
    have hmem : (1 + ε / 2) • x ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : (1 + ε / 2) • x - x = (ε / 2) • x := by
        rw [add_smul, one_smul, add_sub_cancel_left]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), hx, mul_one]
      linarith
    have hle := hball hmem
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith),
      hx, mul_one] at hle
    linarith

private lemma ellipsoid_euc_embedding (n : ℕ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    IsSmoothIsometricEmbeddingEuc (ellipsoidMetric n hA hB) (diagCLM n A B) ∧
    IsConvexHypersurfaceEuc (diagCLM n A B) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ⟨Set.univ, isOpen_univ, Set.subset_univ _, (diagCLM n A B).contDiff.contDiffOn⟩
  · exact (diagCLE n hA.ne' hB.ne').injective.injOn
  · intro x u v
    simp [ellipsoidMetric, ContinuousLinearMap.fderiv]
  · let e := diagCLE n hA.ne' hB.ne'
    refine ⟨e '' Metric.closedBall 0 1, ?_, ?_, ?_, ?_⟩
    · exact (convex_closedBall (0 : Euc (n + 1)) 1).linear_image e.toLinearMap
    · exact (isCompact_closedBall (0 : Euc (n + 1)) 1).image e.continuous
    · refine ⟨0, ?_⟩
      have h0 : (0 : Euc (n + 1)) ∈ Metric.ball (0 : Euc (n + 1)) 1 :=
        Metric.mem_ball_self zero_lt_one
      have hsub : e '' Metric.ball 0 1 ⊆ interior (e '' Metric.closedBall 0 1) :=
        interior_maximal (Set.image_mono Metric.ball_subset_closedBall)
          (e.toHomeomorph.isOpenMap _ Metric.isOpen_ball)
      have he0 : e 0 = 0 := map_zero e
      exact hsub ⟨0, h0, he0⟩
    · change frontier (e.toHomeomorph '' Metric.closedBall 0 1) = _
      rw [← e.toHomeomorph.image_frontier, frontier_closedBall_zero_one]
      rfl
  · intro x
    refine ⟨diagCLM n A⁻¹ B⁻¹ x.1, ?_, ?_, ?_⟩
    · intro h0
      have h1 := inner_diagCLM_inv_left hA.ne' hB.ne' x.1 x.1
      rw [h0, inner_zero_left, real_inner_self_eq_norm_sq, x.2] at h1
      norm_num at h1
    · intro u
      rw [ContinuousLinearMap.fderiv, inner_diagCLM_inv_left hA.ne' hB.ne']
      exact u.2
    · intro y hy
      rw [← map_sub, inner_diagCLM_inv_left hA.ne' hB.ne', inner_sub_right,
        real_inner_self_eq_norm_sq, x.2, one_pow]
      have hne : y.1 - x.1 ≠ 0 := sub_ne_zero.mpr (fun h => hy (Subtype.ext h))
      have hsq : 0 < ‖y.1 - x.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      rw [norm_sub_sq_real, y.2, x.2, real_inner_comm x.1 y.1] at hsq
      linarith

/-! ### Section 2: Spherical embedding and strict spherical convexity -/

private def D_fn (a z : ℝ) : ℝ :=
  1 - a ^ 2 * (1 - z ^ 2)

private noncomputable def S_fn (a b z : ℝ) : ℝ :=
  Real.sqrt (b ^ 2 * D_fn a z - a ^ 4 * z ^ 2)

private noncomputable def g_fn (a b z : ℝ) : ℝ :=
  S_fn a b z / D_fn a z

private noncomputable def Theta_fn (a b z : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..z, g_fn a b t

private lemma D_fn_ge {a : ℝ} (ha : a = 1 / 20) (z : ℝ) :
    399 / 400 ≤ D_fn a z := by
  subst ha; unfold D_fn; nlinarith [sq_nonneg z]

private lemma D_fn_pos {a : ℝ} (ha : a = 1 / 20) (z : ℝ) : 0 < D_fn a z :=
  lt_of_lt_of_le (by norm_num) (D_fn_ge ha z)

private lemma D_fn_le_one {a z : ℝ} (ha : a = 1 / 20) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    D_fn a z ≤ 1 := by
  subst ha; unfold D_fn
  have : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  nlinarith

private lemma rad_eq (a b z : ℝ) :
    b ^ 2 * D_fn a z - a ^ 4 * z ^ 2 =
      b ^ 2 * (1 - a ^ 2) + a ^ 2 * (b ^ 2 - a ^ 2) * z ^ 2 := by
  unfold D_fn; ring

private lemma rad_pos {a b : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b) (z : ℝ) :
    0 < b ^ 2 * D_fn a z - a ^ 4 * z ^ 2 := by
  rw [rad_eq]
  subst ha
  have h1 : 0 < b ^ 2 * (1 - (1 / 20 : ℝ) ^ 2) := by nlinarith
  have h2 : 0 ≤ (1 / 20 : ℝ) ^ 2 * (b ^ 2 - (1 / 20 : ℝ) ^ 2) * z ^ 2 := by
    have : 0 ≤ b ^ 2 - (1 / 20 : ℝ) ^ 2 := by nlinarith
    positivity
  linarith

private lemma S_fn_pos {a b : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b) (z : ℝ) :
    0 < S_fn a b z :=
  Real.sqrt_pos.mpr (rad_pos ha hb1 z)

private lemma S_fn_sq {a b : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b) (z : ℝ) :
    (S_fn a b z) ^ 2 = b ^ 2 * D_fn a z - a ^ 4 * z ^ 2 :=
  Real.sq_sqrt (rad_pos ha hb1 z).le

private lemma g_fn_pos {a b : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b) (z : ℝ) :
    0 < g_fn a b z :=
  div_pos (S_fn_pos ha hb1 z) (D_fn_pos ha z)

private lemma g_fn_le {a b z : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b) (hb2 : b ≤ 1 / 10)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    g_fn a b z ≤ 1 / 8 := by
  unfold g_fn
  have hD : 399 / 400 ≤ D_fn a z := D_fn_ge ha z
  have hD1 : D_fn a z ≤ 1 := D_fn_le_one ha hz
  have hS : S_fn a b z ≤ 1 / 10 := by
    have hsq : (S_fn a b z) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
      rw [S_fn_sq ha hb1 z]
      subst ha
      nlinarith [sq_nonneg z]
    have hS0 : 0 ≤ S_fn a b z := (S_fn_pos ha hb1 z).le
    nlinarith
  rw [div_le_iff₀ (D_fn_pos ha z)]
  linarith

private lemma contDiff_D_fn (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (D_fn a) := by
  unfold D_fn
  fun_prop

private lemma contDiff_S_fn {a b : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b) :
    ContDiff ℝ (⊤ : ℕ∞) (S_fn a b) := by
  unfold S_fn
  refine ContDiff.sqrt ?_ (fun z => (rad_pos ha hb1 z).ne')
  have hD := contDiff_D_fn a
  fun_prop

private lemma contDiff_g_fn {a b : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b) :
    ContDiff ℝ (⊤ : ℕ∞) (g_fn a b) :=
  (contDiff_S_fn ha hb1).div (contDiff_D_fn a) (fun z => (D_fn_pos ha z).ne')

private lemma hasDerivAt_Theta_fn {a b : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b) (z : ℝ) :
    HasDerivAt (Theta_fn a b) (g_fn a b z) z := by
  have hc : Continuous (g_fn a b) := (contDiff_g_fn ha hb1).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 z)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma contDiff_Theta_fn {a b : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b) :
    ContDiff ℝ (⊤ : ℕ∞) (Theta_fn a b) := by
  rw [contDiff_infty]
  intro k
  cases k with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun z => (hasDerivAt_Theta_fn ha hb1 z).continuousAt
  | succ k =>
    simp only [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun z => (hasDerivAt_Theta_fn ha hb1 z).differentiableAt, fun h => by simp at h, ?_⟩
    have hder : deriv (Theta_fn a b) = g_fn a b :=
      funext fun z => (hasDerivAt_Theta_fn ha hb1 z).deriv
    rw [hder]
    exact (contDiff_g_fn ha hb1).of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))

private lemma Theta_fn_zero (a b : ℝ) : Theta_fn a b 0 = 0 :=
  intervalIntegral.integral_same

private lemma strictMono_Theta_fn {a b : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b) :
    StrictMono (Theta_fn a b) :=
  strictMono_of_deriv_pos fun z => by
    rw [(hasDerivAt_Theta_fn ha hb1 z).deriv]
    exact g_fn_pos ha hb1 z

private lemma abs_Theta_fn_le {a b z : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b) (hb2 : b ≤ 1 / 10)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    |Theta_fn a b z| ≤ 1 / 8 := by
  have hc : Continuous (g_fn a b) := (contDiff_g_fn ha hb1).continuous
  by_cases h0 : 0 ≤ z
  · have hpos : 0 ≤ Theta_fn a b z := by
      rw [← Theta_fn_zero a b]
      exact (strictMono_Theta_fn ha hb1).monotone h0
    rw [abs_of_nonneg hpos]
    calc Theta_fn a b z = ∫ t in (0 : ℝ)..z, g_fn a b t := rfl
      _ ≤ ∫ _ in (0 : ℝ)..z, (1 / 8 : ℝ) := by
          refine intervalIntegral.integral_mono_on h0 (hc.intervalIntegrable _ _)
            intervalIntegrable_const fun t ht =>
              g_fn_le ha hb1 hb2 ⟨by linarith [ht.1], by linarith [ht.2, hz.2]⟩
      _ = z * (1 / 8) := by simp
      _ ≤ 1 / 8 := by nlinarith [hz.2]
  · push Not at h0
    have hneg : Theta_fn a b z ≤ 0 := by
      rw [← Theta_fn_zero a b]
      exact (strictMono_Theta_fn ha hb1).monotone h0.le
    rw [abs_of_nonpos hneg]
    have hsw : -Theta_fn a b z = ∫ t in z..(0 : ℝ), g_fn a b t := by
      unfold Theta_fn
      rw [intervalIntegral.integral_symm, neg_neg]
    rw [hsw]
    calc ∫ t in z..(0 : ℝ), g_fn a b t
        ≤ ∫ _ in z..(0 : ℝ), (1 / 8 : ℝ) := by
          refine intervalIntegral.integral_mono_on h0.le (hc.intervalIntegrable _ _)
            intervalIntegrable_const fun t ht =>
              g_fn_le ha hb1 hb2 ⟨by linarith [ht.1, hz.1], by linarith [ht.2]⟩
      _ = (0 - z) * (1 / 8) := by simp
      _ ≤ 1 / 8 := by nlinarith [hz.1]

private lemma cos_Theta_ge_half {a b z : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b) (hb2 : b ≤ 1 / 10)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    (1 / 2 : ℝ) ≤ Real.cos (Theta_fn a b z) := by
  have habs := abs_Theta_fn_le ha hb1 hb2 hz
  have h1 : 1 - (Theta_fn a b z) ^ 2 / 2 ≤ Real.cos (Theta_fn a b z) :=
    Real.one_sub_sq_div_two_le_cos
  have h2 : (Theta_fn a b z) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (Theta_fn a b z)]
  linarith

private lemma cos_Theta_pos {a b z : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b) (hb2 : b ≤ 1 / 10)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    0 < Real.cos (Theta_fn a b z) :=
  lt_of_lt_of_le (by norm_num) (cos_Theta_ge_half ha hb1 hb2 hz)

private lemma z_mul_tan_Theta_nonneg {a b z : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b)
    (hb2 : b ≤ 1 / 10) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ z * Real.tan (Theta_fn a b z) := by
  have hcos := cos_Theta_pos ha hb1 hb2 hz
  have habs := abs_Theta_fn_le ha hb1 hb2 hz
  have hpi : (1 / 8 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  rw [Real.tan_eq_sin_div_cos]
  by_cases h0 : 0 ≤ z
  · have hth : 0 ≤ Theta_fn a b z := by
      rw [← Theta_fn_zero a b]
      exact (strictMono_Theta_fn ha hb1).monotone h0
    have hsin : 0 ≤ Real.sin (Theta_fn a b z) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hth (by linarith [abs_le.mp habs, Real.pi_gt_three])
    exact mul_nonneg h0 (div_nonneg hsin hcos.le)
  · push Not at h0
    have hth : Theta_fn a b z ≤ 0 := by
      rw [← Theta_fn_zero a b]
      exact (strictMono_Theta_fn ha hb1).monotone h0.le
    have hsin : Real.sin (Theta_fn a b z) ≤ 0 := by
      have hpos := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hth)
        (by linarith [(abs_le.mp habs).1, Real.pi_gt_three])
      rw [Real.sin_neg] at hpos
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos h0.le (div_nonpos_of_nonpos_of_nonneg hsin hcos.le)

/-- The unit-sphere embedding `G_unit : ℝ^{n+1} → ℝ^{n+2}` defined cleanly on `wNormSq x < 1/a²`. -/
private noncomputable def G_unit {n : ℕ} (a b : ℝ) (x : Euc (n + 1)) : Euc (n + 2) :=
  WithLp.toLp 2 fun k : Fin (n + 2) =>
    if hk : k.val < n then
      a * x ⟨k.val, Nat.lt_succ_of_lt hk⟩
    else if k.val = n then
      Real.sqrt (1 - a ^ 2 * wNormSq x) * Real.cos (Theta_fn a b (zCoord x))
    else
      Real.sqrt (1 - a ^ 2 * wNormSq x) * Real.sin (Theta_fn a b (zCoord x))

private noncomputable def G_sph {n : ℕ} (r a b : ℝ) (x : Euc (n + 1)) : Euc (n + 2) :=
  r • G_unit a b x

private def G_domain (n : ℕ) (a : ℝ) : Set (Euc (n + 1)) :=
  {x : Euc (n + 1) | a ^ 2 * wNormSq x < 1}

private lemma G_unit_apply_w {n : ℕ} (a b : ℝ) (x : Euc (n + 1)) (i : Fin n) :
    G_unit a b x i.castSucc.castSucc = a * x i.castSucc := by
  change (if hk : i.val < n then _ else _) = _
  simp only [i.isLt, dite_true]
  rfl

private lemma G_unit_apply_n {n : ℕ} (a b : ℝ) (x : Euc (n + 1)) :
    G_unit a b x (Fin.last n).castSucc =
      Real.sqrt (1 - a ^ 2 * wNormSq x) * Real.cos (Theta_fn a b (zCoord x)) := by
  change (if hk : n < n then _ else if n = n then _ else _) = _
  simp

private lemma G_unit_apply_last {n : ℕ} (a b : ℝ) (x : Euc (n + 1)) :
    G_unit a b x (Fin.last (n + 1)) =
      Real.sqrt (1 - a ^ 2 * wNormSq x) * Real.sin (Theta_fn a b (zCoord x)) := by
  change (if hk : n + 1 < n then _ else if n + 1 = n then _ else _) = _
  simp

private lemma inner_split_n2 {n : ℕ} (u v : Euc (n + 2)) :
    ⟪u, v⟫ = (∑ i : Fin n, u i.castSucc.castSucc * v i.castSucc.castSucc) +
      u (Fin.last n).castSucc * v (Fin.last n).castSucc +
      u (Fin.last (n + 1)) * v (Fin.last (n + 1)) := by
  rw [inner_eq_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]

private lemma norm_sq_split_n2 {n : ℕ} (u : Euc (n + 2)) :
    ‖u‖ ^ 2 = (∑ i : Fin n, (u i.castSucc.castSucc) ^ 2) +
      (u (Fin.last n).castSucc) ^ 2 + (u (Fin.last (n + 1))) ^ 2 := by
  rw [norm_sq_eq_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]

private lemma norm_G_unit_eq_one {n : ℕ} {a b : ℝ} (ha : a = 1 / 20)
    (x : UnitSphere n) : ‖G_unit a b x.1‖ = 1 := by
  have h1 : ‖G_unit a b x.1‖ ^ 2 = 1 := by
    rw [norm_sq_split_n2]
    simp only [G_unit_apply_w, G_unit_apply_n, G_unit_apply_last]
    have hsum : ∑ i : Fin n, (a * x.1 i.castSucc) ^ 2 = a ^ 2 * wNormSq x.1 := by
      unfold wNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum]
    have hD : 0 ≤ 1 - a ^ 2 * wNormSq x.1 := by
      rw [wNormSq_eq_one_sub x.2]
      exact (D_fn_pos ha (zCoord x.1)).le
    have htrig :
        (Real.sqrt (1 - a ^ 2 * wNormSq x.1) * Real.cos (Theta_fn a b (zCoord x.1))) ^ 2 +
        (Real.sqrt (1 - a ^ 2 * wNormSq x.1) * Real.sin (Theta_fn a b (zCoord x.1))) ^ 2 =
        1 - a ^ 2 * wNormSq x.1 := by
      have hc := Real.cos_sq_add_sin_sq (Theta_fn a b (zCoord x.1))
      calc _ = (Real.sqrt (1 - a ^ 2 * wNormSq x.1)) ^ 2 *
              (Real.cos (Theta_fn a b (zCoord x.1)) ^ 2 +
                Real.sin (Theta_fn a b (zCoord x.1)) ^ 2) := by ring
        _ = (1 - a ^ 2 * wNormSq x.1) * 1 := by rw [Real.sq_sqrt hD, hc]
        _ = 1 - a ^ 2 * wNormSq x.1 := mul_one _
    linarith
  nlinarith [norm_nonneg (G_unit a b x.1)]

private lemma contDiff_wNormSq (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (wNormSq (n := n)) := by
  unfold wNormSq
  refine ContDiff.sum fun i _ => ?_
  have hproj : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc (n + 1) => x i.castSucc) :=
    ((ContinuousLinearMap.proj i.castSucc).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).toContinuousLinearMap).contDiff
  exact hproj.pow 2

private lemma contDiff_zCoord (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (zCoord (n := n)) :=
  ((ContinuousLinearMap.proj (Fin.last n)).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).toContinuousLinearMap).contDiff

private lemma isOpen_G_domain (n : ℕ) (a : ℝ) : IsOpen (G_domain n a) := by
  unfold G_domain
  exact isOpen_lt ((contDiff_wNormSq n).continuous.const_mul (a ^ 2)) continuous_const

private lemma sphere_subset_G_domain (n : ℕ) {a : ℝ} (ha : a = 1 / 20) :
    UnitSphereSet n ⊆ G_domain n a := by
  intro x hx
  change a ^ 2 * wNormSq x < 1
  rw [wNormSq_eq_one_sub hx]
  have hD := D_fn_pos ha (zCoord x)
  unfold D_fn at hD
  linarith

private lemma contDiffOn_G_unit (n : ℕ) {a b : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b) :
    ContDiffOn ℝ (⊤ : ℕ∞) (G_unit (n := n) a b) (G_domain n a) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 2) => ℝ)
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => e (G_unit a b x)) (G_domain n a) := by
    rw [contDiffOn_pi]
    intro k
    by_cases hk : k.val < n
    · have hfn : (fun x : Euc (n + 1) => (e (G_unit a b x)) k) =
          fun x => a * x ⟨k.val, by omega⟩ := by
        ext x
        change (if h : k.val < n then _ else _) = _
        simp [hk]
      rw [hfn]
      have hproj : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc (n + 1) => x ⟨k.val, by omega⟩) :=
        ((ContinuousLinearMap.proj ⟨k.val, by omega⟩).comp
          (PiLp.continuousLinearEquiv 2 ℝ
            (fun _ : Fin (n + 1) => ℝ)).toContinuousLinearMap).contDiff
      exact (contDiff_const.mul hproj).contDiffOn
    · by_cases hkn : k.val = n
      · have hfn : (fun x : Euc (n + 1) => (e (G_unit a b x)) k) =
            fun x => Real.sqrt (1 - a ^ 2 * wNormSq x) *
              Real.cos (Theta_fn a b (zCoord x)) := by
          ext x
          change (if h : k.val < n then _ else if k.val = n then _ else _) = _
          simp [hkn]
        rw [hfn]
        have hsqrt : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun x : Euc (n + 1) => Real.sqrt (1 - a ^ 2 * wNormSq x)) (G_domain n a) :=
          ((contDiff_const.sub (contDiff_const.mul (contDiff_wNormSq n))).contDiffOn).sqrt
            fun x hx => sub_ne_zero.mpr (ne_of_gt hx)
        have hcos : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun x : Euc (n + 1) => Real.cos (Theta_fn a b (zCoord x))) (G_domain n a) :=
          (Real.contDiff_cos.comp ((contDiff_Theta_fn ha hb1).comp (contDiff_zCoord n))).contDiffOn
        exact hsqrt.mul hcos
      · have hfn : (fun x : Euc (n + 1) => (e (G_unit a b x)) k) =
            fun x => Real.sqrt (1 - a ^ 2 * wNormSq x) *
              Real.sin (Theta_fn a b (zCoord x)) := by
          ext x
          change (if h : k.val < n then _ else if k.val = n then _ else _) = _
          simp [hk, hkn]
        rw [hfn]
        have hsqrt : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun x : Euc (n + 1) => Real.sqrt (1 - a ^ 2 * wNormSq x)) (G_domain n a) :=
          ((contDiff_const.sub (contDiff_const.mul (contDiff_wNormSq n))).contDiffOn).sqrt
            fun x hx => sub_ne_zero.mpr (ne_of_gt hx)
        have hsin : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun x : Euc (n + 1) => Real.sin (Theta_fn a b (zCoord x))) (G_domain n a) :=
          (Real.contDiff_sin.comp ((contDiff_Theta_fn ha hb1).comp (contDiff_zCoord n))).contDiffOn
        exact hsqrt.mul hsin
  have hret := e.symm.toContinuousLinearMap.contDiff.comp_contDiffOn hcomp
  have hfun : (fun x => e.symm (e (G_unit a b x))) = G_unit a b := by
    ext x k; simp
  simpa [Function.comp_def, hfun] using hret

private lemma hasFDerivAt_wNormSq {n : ℕ} (x : Euc (n + 1)) :
    HasFDerivAt (wNormSq (n := n))
      (LinearMap.toContinuousLinearMap
        { toFun := fun v => 2 * wInner x v
          map_add' := fun u v => by
            unfold wInner
            rw [← mul_add, ← Finset.sum_add_distrib]
            congr 1; refine Finset.sum_congr rfl fun i _ => ?_
            change x i.castSucc * (u i.castSucc + v i.castSucc) = _
            ring
          map_smul' := fun c u => by
            change 2 * (∑ i : Fin n, x.ofLp i.castSucc * (c * u.ofLp i.castSucc)) =
              c * (2 * (∑ i : Fin n, x.ofLp i.castSucc * u.ofLp i.castSucc))
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring }) x := by
  have hsum : HasFDerivAt (fun y : Euc (n + 1) => ∑ i : Fin n, (y i.castSucc) ^ 2)
      (∑ i : Fin n, (2 * x i.castSucc) •
        ((ContinuousLinearMap.proj i.castSucc).comp
          (PiLp.continuousLinearEquiv 2 ℝ
            (fun _ : Fin (n + 1) => ℝ)).toContinuousLinearMap)) x := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have hp : HasFDerivAt (fun y : Euc (n + 1) => y i.castSucc)
        ((ContinuousLinearMap.proj i.castSucc).comp
          (PiLp.continuousLinearEquiv 2 ℝ
            (fun _ : Fin (n + 1) => ℝ)).toContinuousLinearMap) x :=
      ((ContinuousLinearMap.proj i.castSucc).comp
        (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin (n + 1) => ℝ)).toContinuousLinearMap).hasFDerivAt
    have hpow := hp.pow 2
    refine hpow.congr_fderiv ?_
    ext v; simp
  refine hsum.congr_fderiv ?_
  ext v
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, wInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change 2 * x.ofLp i.castSucc * v.ofLp i.castSucc = 2 * (x.ofLp i.castSucc * v.ofLp i.castSucc)
  ring

private lemma fderiv_G_unit_coords {n : ℕ} {a b : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b)
    (x : UnitSphere n) (u : TangentVec x) :
    (∀ i : Fin n, fderiv ℝ (G_unit a b) x.1 u.1 i.castSucc.castSucc = a * u.1 i.castSucc) ∧
    fderiv ℝ (G_unit a b) x.1 u.1 (Fin.last n).castSucc =
      (a ^ 2 * zCoord x.1 * zCoord u.1 / Real.sqrt (D_fn a (zCoord x.1))) *
        Real.cos (Theta_fn a b (zCoord x.1)) -
      Real.sqrt (D_fn a (zCoord x.1)) * g_fn a b (zCoord x.1) * zCoord u.1 *
        Real.sin (Theta_fn a b (zCoord x.1)) ∧
    fderiv ℝ (G_unit a b) x.1 u.1 (Fin.last (n + 1)) =
      (a ^ 2 * zCoord x.1 * zCoord u.1 / Real.sqrt (D_fn a (zCoord x.1))) *
        Real.sin (Theta_fn a b (zCoord x.1)) +
      Real.sqrt (D_fn a (zCoord x.1)) * g_fn a b (zCoord x.1) * zCoord u.1 *
        Real.cos (Theta_fn a b (zCoord x.1)) := by
  have hDiff : DifferentiableAt ℝ (G_unit a b) x.1 :=
    ((contDiffOn_G_unit n ha hb1).differentiableOn (by simp)).differentiableAt
      ((isOpen_G_domain n a).mem_nhds (sphere_subset_G_domain n ha x.2))
  have hcoord : ∀ k : Fin (n + 2),
      fderiv ℝ (G_unit a b) x.1 u.1 k =
        fderiv ℝ (fun y : Euc (n + 1) => G_unit a b y k) x.1 u.1 := by
    intro k
    let pk : Euc (n + 2) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj k).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 2) => ℝ)).toContinuousLinearMap
    have h1 := (pk.hasFDerivAt.comp x.1 hDiff.hasFDerivAt).fderiv
    have h2 := congrArg (fun L : Euc (n + 1) →L[ℝ] ℝ => L u.1) h1
    exact h2.symm
  have hH_eq : 1 - a ^ 2 * wNormSq x.1 = D_fn a (zCoord x.1) := by
    rw [wNormSq_eq_one_sub x.2]; rfl
  have hDpos : 0 < D_fn a (zCoord x.1) := D_fn_pos ha (zCoord x.1)
  have hH_fderiv : HasFDerivAt (fun y : Euc (n + 1) => Real.sqrt (1 - a ^ 2 * wNormSq y))
      ((1 / (2 * Real.sqrt (D_fn a (zCoord x.1)))) •
        (-(a ^ 2) • fderiv ℝ wNormSq x.1)) x.1 := by
    have hrad : HasFDerivAt (fun y : Euc (n + 1) => 1 - a ^ 2 * wNormSq y)
        (-(a ^ 2) • fderiv ℝ wNormSq x.1) x.1 := by
      have hw := hasFDerivAt_wNormSq x.1
      have h1 := (hasFDerivAt_const (1 : ℝ) x.1).sub (hw.const_mul (a ^ 2))
      rw [hw.fderiv]
      refine h1.congr_fderiv ?_
      ext v; simp [neg_smul]
    have hsq := (Real.hasDerivAt_sqrt (by rw [hH_eq]; exact hDpos.ne')).comp_hasFDerivAt x.1 hrad
    rw [hH_eq] at hsq
    refine hsq.congr_fderiv ?_
    ext v; simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  have hH_val : fderiv ℝ (fun y : Euc (n + 1) => Real.sqrt (1 - a ^ 2 * wNormSq y)) x.1 u.1 =
      a ^ 2 * zCoord x.1 * zCoord u.1 / Real.sqrt (D_fn a (zCoord x.1)) := by
    rw [hH_fderiv.fderiv]
    simp only [smul_apply, smul_eq_mul]
    rw [(hasFDerivAt_wNormSq x.1).fderiv]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [wInner_tangent u.2]
    have hsqne : Real.sqrt (D_fn a (zCoord x.1)) ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
    field_simp [hsqne]
  have hz_fderiv : HasFDerivAt (zCoord (n := n))
      ((ContinuousLinearMap.proj (Fin.last n)).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).toContinuousLinearMap) x.1 :=
    ((ContinuousLinearMap.proj (Fin.last n)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).toContinuousLinearMap).hasFDerivAt
  have hTh_fderiv : HasFDerivAt (fun y : Euc (n + 1) => Theta_fn a b (zCoord y))
      (g_fn a b (zCoord x.1) •
        ((ContinuousLinearMap.proj (Fin.last n)).comp
          (PiLp.continuousLinearEquiv 2 ℝ
            (fun _ : Fin (n + 1) => ℝ)).toContinuousLinearMap)) x.1 :=
    (hasDerivAt_Theta_fn ha hb1 (zCoord x.1)).comp_hasFDerivAt x.1 hz_fderiv
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [hcoord]
    have hfn : (fun y : Euc (n + 1) => G_unit a b y i.castSucc.castSucc) =
        fun y => a * y i.castSucc := funext fun y => G_unit_apply_w a b y i
    rw [hfn]
    have hp : HasFDerivAt (fun y : Euc (n + 1) => a * y i.castSucc)
        (a • ((ContinuousLinearMap.proj i.castSucc).comp
          (PiLp.continuousLinearEquiv 2 ℝ
            (fun _ : Fin (n + 1) => ℝ)).toContinuousLinearMap)) x.1 :=
      (((ContinuousLinearMap.proj i.castSucc).comp
        (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin (n + 1) => ℝ)).toContinuousLinearMap).hasFDerivAt).const_mul a
    rw [hp.fderiv]
    simp [smul_eq_mul]
  · rw [hcoord]
    have hfn : (fun y : Euc (n + 1) => G_unit a b y (Fin.last n).castSucc) =
        fun y => Real.sqrt (1 - a ^ 2 * wNormSq y) *
          Real.cos (Theta_fn a b (zCoord y)) := funext fun y => G_unit_apply_n a b y
    rw [hfn]
    have hcos := (Real.hasDerivAt_cos (Theta_fn a b (zCoord x.1))).comp_hasFDerivAt x.1 hTh_fderiv
    have hmul := hH_fderiv.mul hcos
    change fderiv ℝ ((fun y : Euc (n + 1) => Real.sqrt (1 - a ^ 2 * wNormSq y)) *
      (Real.cos ∘ fun y : Euc (n + 1) => Theta_fn a b (zCoord y))) x.1 u.1 = _
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, Function.comp_apply, ContinuousLinearMap.proj_apply]
    have hv := hH_val
    rw [hH_fderiv.fderiv] at hv
    simp only [smul_apply, smul_eq_mul] at hv
    rw [hH_eq, hv]
    have hu_last : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).toContinuousLinearMap
        u.1 (Fin.last n) = u.1.ofLp (Fin.last n) := rfl
    rw [hu_last]
    simp only [zCoord]
    ring
  · rw [hcoord]
    have hfn : (fun y : Euc (n + 1) => G_unit a b y (Fin.last (n + 1))) =
        fun y => Real.sqrt (1 - a ^ 2 * wNormSq y) *
          Real.sin (Theta_fn a b (zCoord y)) := funext fun y => G_unit_apply_last a b y
    rw [hfn]
    have hsin := (Real.hasDerivAt_sin (Theta_fn a b (zCoord x.1))).comp_hasFDerivAt x.1 hTh_fderiv
    have hmul := hH_fderiv.mul hsin
    change fderiv ℝ ((fun y : Euc (n + 1) => Real.sqrt (1 - a ^ 2 * wNormSq y)) *
      (Real.sin ∘ fun y : Euc (n + 1) => Theta_fn a b (zCoord y))) x.1 u.1 = _
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, Function.comp_apply, ContinuousLinearMap.proj_apply]
    have hv := hH_val
    rw [hH_fderiv.fderiv] at hv
    simp only [smul_apply, smul_eq_mul] at hv
    rw [hH_eq, hv]
    have hu_last : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).toContinuousLinearMap
        u.1 (Fin.last n) = u.1.ofLp (Fin.last n) := rfl
    rw [hu_last]
    simp only [zCoord]
    ring

private lemma inner_fderiv_G_unit {n : ℕ} {a b : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b)
    (x : UnitSphere n) (u v : TangentVec x) :
    ⟪fderiv ℝ (G_unit a b) x.1 u.1, fderiv ℝ (G_unit a b) x.1 v.1⟫ =
      a ^ 2 * wInner u.1 v.1 + b ^ 2 * zCoord u.1 * zCoord v.1 := by
  obtain ⟨huw, hun, hul⟩ := fderiv_G_unit_coords ha hb1 x u
  obtain ⟨hvw, hvn, hvl⟩ := fderiv_G_unit_coords ha hb1 x v
  rw [inner_split_n2, hun, hul, hvn, hvl]
  have hsum :
      ∑ i : Fin n,
          fderiv ℝ (G_unit a b) x.1 u.1 i.castSucc.castSucc *
            fderiv ℝ (G_unit a b) x.1 v.1 i.castSucc.castSucc =
        a ^ 2 * wInner u.1 v.1 := by
    unfold wInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [huw i, hvw i]; ring
  rw [hsum]
  set z := zCoord x.1
  set H := Real.sqrt (D_fn a z)
  set c := Real.cos (Theta_fn a b z)
  set s := Real.sin (Theta_fn a b z)
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hDpos : 0 < D_fn a z := D_fn_pos ha z
  have hH2 : H ^ 2 = D_fn a z := Real.sq_sqrt hDpos.le
  have hcoeff :
      (a ^ 2 * z / H) ^ 2 + (H * g_fn a b z) ^ 2 = b ^ 2 := by
    have hHne : H ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
    have hDne : D_fn a z ≠ 0 := hDpos.ne'
    unfold g_fn
    have hS2 := S_fn_sq ha hb1 z
    have h1 : (a ^ 2 * z / H) ^ 2 = a ^ 4 * z ^ 2 / D_fn a z := by
      rw [div_pow, hH2]; ring
    have h2 : (H * (S_fn a b z / D_fn a z)) ^ 2 = (S_fn a b z) ^ 2 / D_fn a z := by
      rw [mul_pow, div_pow, hH2]
      field_simp [hDne]
    rw [h1, h2, ← add_div, hS2]
    field_simp [hDne]
    ring
  calc a ^ 2 * wInner u.1 v.1 +
        ((a ^ 2 * z * zCoord u.1 / H) * c - H * g_fn a b z * zCoord u.1 * s) *
          ((a ^ 2 * z * zCoord v.1 / H) * c - H * g_fn a b z * zCoord v.1 * s) +
        ((a ^ 2 * z * zCoord u.1 / H) * s + H * g_fn a b z * zCoord u.1 * c) *
          ((a ^ 2 * z * zCoord v.1 / H) * s + H * g_fn a b z * zCoord v.1 * c)
      = a ^ 2 * wInner u.1 v.1 +
          ((a ^ 2 * z / H) ^ 2 + (H * g_fn a b z) ^ 2) * (c ^ 2 + s ^ 2) *
            (zCoord u.1 * zCoord v.1) := by ring
    _ = a ^ 2 * wInner u.1 v.1 + b ^ 2 * zCoord u.1 * zCoord v.1 := by
        rw [hcoeff, hcs]; ring

/-! #### Gnomonic concavity for strict spherical convexity -/

private noncomputable def Phi_fn (a b z : ℝ) : ℝ :=
  a ^ 2 * (1 - z ^ 2) / (D_fn a z * (Real.cos (Theta_fn a b z)) ^ 2)

private noncomputable def T_fn (a b z : ℝ) : ℝ :=
  Real.tan (Theta_fn a b z)

private noncomputable def q_fn (a b z : ℝ) : ℝ :=
  2 * ((1 / D_fn a z - 1) * T_fn a b z - a ^ 2 * z / (D_fn a z * S_fn a b z))

private lemma one_div_D_sub_one (a z : ℝ) (hD : D_fn a z ≠ 0) :
    1 / D_fn a z - 1 = a ^ 2 * (1 - z ^ 2) / D_fn a z := by
  unfold D_fn at hD ⊢
  field_simp [hD]
  ring

private lemma hasDerivAt_D_fn (a z : ℝ) :
    HasDerivAt (D_fn a) (2 * a ^ 2 * z) z := by
  unfold D_fn
  have h1 : HasDerivAt (fun t : ℝ => 1 - a ^ 2 * (1 - t ^ 2))
      (0 - a ^ 2 * (0 - 2 * z)) z := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
      simpa using hasDerivAt_pow 2 z
    exact (hasDerivAt_const z (1 : ℝ)).sub
      (((hasDerivAt_const z (1 : ℝ)).sub hsq).const_mul (a ^ 2))
  exact h1.congr_deriv (by ring)

private lemma hasDerivAt_S_fn {a b : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b) (z : ℝ) :
    HasDerivAt (S_fn a b) (a ^ 2 * (b ^ 2 - a ^ 2) * z / S_fn a b z) z := by
  unfold S_fn
  have hr : HasDerivAt (fun t => b ^ 2 * D_fn a t - a ^ 4 * t ^ 2)
      (2 * a ^ 2 * (b ^ 2 - a ^ 2) * z) z := by
    have h1 := ((hasDerivAt_D_fn a z).const_mul (b ^ 2)).sub
      ((hasDerivAt_pow 2 z).const_mul (a ^ 4))
    exact h1.congr_deriv (by ring)
  have hsq := (Real.hasDerivAt_sqrt (rad_pos ha hb1 z).ne').comp z hr
  refine hsq.congr_deriv ?_
  have hSne : S_fn a b z ≠ 0 := (S_fn_pos ha hb1 z).ne'
  unfold S_fn at hSne
  field_simp [hSne]

private lemma hasDerivAt_T_fn {a b z : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b)
    (hb2 : b ≤ 1 / 10) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt (T_fn a b) (g_fn a b z / (Real.cos (Theta_fn a b z)) ^ 2) z := by
  unfold T_fn
  have htan := (Real.hasDerivAt_tan (cos_Theta_pos ha hb1 hb2 hz).ne').comp z
    (hasDerivAt_Theta_fn ha hb1 z)
  exact htan.congr_deriv (by ring)

private lemma hasDerivAt_Phi_fn {a b z : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b)
    (hb2 : b ≤ 1 / 10) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt (Phi_fn a b)
      (q_fn a b z * (g_fn a b z / (Real.cos (Theta_fn a b z)) ^ 2)) z := by
  have hDne : D_fn a z ≠ 0 := (D_fn_pos ha z).ne'
  have hcne : Real.cos (Theta_fn a b z) ≠ 0 := (cos_Theta_pos ha hb1 hb2 hz).ne'
  have hSne : S_fn a b z ≠ 0 := (S_fn_pos ha hb1 z).ne'
  have hPhi_eq : Phi_fn a b =
      fun t => (1 / D_fn a t - 1) * (1 / (Real.cos (Theta_fn a b t)) ^ 2) := by
    ext t
    unfold Phi_fn
    rw [one_div_D_sub_one a t (D_fn_pos ha t).ne']
    ring
  rw [hPhi_eq]
  have h1 : HasDerivAt (fun t => 1 / D_fn a t - 1) (-(2 * a ^ 2 * z) / (D_fn a z) ^ 2) z := by
    have hd := (hasDerivAt_const z (1 : ℝ)).div (hasDerivAt_D_fn a z) hDne
    have hsub := hd.sub (hasDerivAt_const z (1 : ℝ))
    exact hsub.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t => 1 / (Real.cos (Theta_fn a b t)) ^ 2)
      (2 * Real.tan (Theta_fn a b z) * g_fn a b z / (Real.cos (Theta_fn a b z)) ^ 2) z := by
    have hcos : HasDerivAt (fun t => Real.cos (Theta_fn a b t))
        (-Real.sin (Theta_fn a b z) * g_fn a b z) z :=
      (Real.hasDerivAt_cos (Theta_fn a b z)).comp z (hasDerivAt_Theta_fn ha hb1 z)
    have hsq := hcos.pow 2
    have hdiv := (hasDerivAt_const z (1 : ℝ)).div hsq (pow_ne_zero 2 hcne)
    refine hdiv.congr_deriv ?_
    simp only [Pi.pow_apply]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcne]
    ring
  have hmul := h1.mul h2
  refine hmul.congr_deriv ?_
  unfold q_fn g_fn T_fn
  field_simp [hDne, hcne, hSne]
  ring

private lemma hasDerivAt_q_fn {a b z : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b)
    (hb2 : b ≤ 1 / 10) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt (q_fn a b)
      (2 * (-(2 * a ^ 2 * z) / (D_fn a z) ^ 2 * T_fn a b z +
        (1 / D_fn a z - 1) * (g_fn a b z / (Real.cos (Theta_fn a b z)) ^ 2) -
        a ^ 2 * (D_fn a z * (S_fn a b z) ^ 2 - 2 * a ^ 2 * z ^ 2 * (S_fn a b z) ^ 2 -
          a ^ 2 * (b ^ 2 - a ^ 2) * z ^ 2 * D_fn a z) /
          ((D_fn a z) ^ 2 * (S_fn a b z) ^ 3))) z := by
  have hDne : D_fn a z ≠ 0 := (D_fn_pos ha z).ne'
  have hSne : S_fn a b z ≠ 0 := (S_fn_pos ha hb1 z).ne'
  unfold q_fn
  have h1 : HasDerivAt (fun t => 1 / D_fn a t - 1) (-(2 * a ^ 2 * z) / (D_fn a z) ^ 2) z := by
    have hd := (hasDerivAt_const z (1 : ℝ)).div (hasDerivAt_D_fn a z) hDne
    exact (hd.sub (hasDerivAt_const z (1 : ℝ))).congr_deriv (by ring)
  have h2 := h1.mul (hasDerivAt_T_fn ha hb1 hb2 hz)
  have hDS : HasDerivAt (fun t => D_fn a t * S_fn a b t)
      (2 * a ^ 2 * z * S_fn a b z + D_fn a z * (a ^ 2 * (b ^ 2 - a ^ 2) * z / S_fn a b z)) z :=
    (hasDerivAt_D_fn a z).mul (hasDerivAt_S_fn ha hb1 z)
  have h3 := ((hasDerivAt_id z).const_mul (a ^ 2)).div hDS (mul_ne_zero hDne hSne)
  have h4 := (h2.sub h3).const_mul 2
  refine h4.congr_deriv ?_
  simp only [id_eq]
  field_simp [hDne, hSne]
  ring

private lemma deriv_q_fn_neg {a b z : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b)
    (hb2 : b ≤ 1 / 10) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    deriv (q_fn a b) z < 0 := by
  rw [(hasDerivAt_q_fn ha hb1 hb2 hz).deriv]
  have hDpos : 0 < D_fn a z := D_fn_pos ha z
  have hSpos : 0 < S_fn a b z := S_fn_pos ha hb1 z
  have hDge : 399 / 400 ≤ D_fn a z := D_fn_ge ha z
  have hDle : D_fn a z ≤ 1 := D_fn_le_one ha hz
  have hztan : 0 ≤ z * T_fn a b z := z_mul_tan_Theta_nonneg ha hb1 hb2 hz
  have hcos : (1 / 2 : ℝ) ≤ Real.cos (Theta_fn a b z) := cos_Theta_ge_half ha hb1 hb2 hz
  have hcsq : (1 / 4 : ℝ) ≤ (Real.cos (Theta_fn a b z)) ^ 2 := by nlinarith
  have hz2 : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  have hS2 := S_fn_sq ha hb1 z
  have hS2_le : (S_fn a b z) ^ 2 ≤ 1 / 100 := by
    rw [hS2]; subst ha; nlinarith [sq_nonneg z]
  have hS2_ge : (398 / 400 : ℝ) * b ^ 2 ≤ (S_fn a b z) ^ 2 := by
    rw [hS2]; subst ha; nlinarith [sq_nonneg z]
  have hterm1 : -(2 * a ^ 2 * z) / (D_fn a z) ^ 2 * T_fn a b z ≤ 0 := by
    have : -(2 * a ^ 2 * z) / (D_fn a z) ^ 2 * T_fn a b z =
        -(2 * a ^ 2 * (z * T_fn a b z) / (D_fn a z) ^ 2) := by ring
    rw [this]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg (by positivity) hztan) (sq_nonneg _))
  have hterm2 :
      (1 / D_fn a z - 1) * (g_fn a b z / (Real.cos (Theta_fn a b z)) ^ 2) ≤
        4 * a ^ 2 * S_fn a b z / (D_fn a z) ^ 2 := by
    rw [one_div_D_sub_one a z hDpos.ne']
    unfold g_fn
    have h1mz : 1 - z ^ 2 ≤ 1 := by linarith [sq_nonneg z]
    have h1mz0 : 0 ≤ 1 - z ^ 2 := by linarith
    have hinv : 1 / (Real.cos (Theta_fn a b z)) ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hLHS : a ^ 2 * (1 - z ^ 2) / D_fn a z *
        (S_fn a b z / D_fn a z / (Real.cos (Theta_fn a b z)) ^ 2) =
        (a ^ 2 * S_fn a b z / (D_fn a z) ^ 2) *
          ((1 - z ^ 2) * (1 / (Real.cos (Theta_fn a b z)) ^ 2)) := by ring
    rw [hLHS]
    have hprod : (1 - z ^ 2) * (1 / (Real.cos (Theta_fn a b z)) ^ 2) ≤ 4 := by nlinarith
    have hfac : 0 ≤ a ^ 2 * S_fn a b z / (D_fn a z) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hprod hfac
    linarith [show (a ^ 2 * S_fn a b z / (D_fn a z) ^ 2) * 4 =
      4 * a ^ 2 * S_fn a b z / (D_fn a z) ^ 2 by ring]
  have hnum :
      4 * (S_fn a b z) ^ 4 <
        D_fn a z * (S_fn a b z) ^ 2 - 2 * a ^ 2 * z ^ 2 * (S_fn a b z) ^ 2 -
          a ^ 2 * (b ^ 2 - a ^ 2) * z ^ 2 * D_fn a z := by
    have hS4 : 4 * (S_fn a b z) ^ 4 ≤ (4 / 100 : ℝ) * (S_fn a b z) ^ 2 := by
      have : (S_fn a b z) ^ 4 = (S_fn a b z) ^ 2 * (S_fn a b z) ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg (S_fn a b z)]
    have ha2 : a ^ 2 = 1 / 400 := by subst ha; norm_num
    rw [ha2]
    have hS2pos : 0 < (S_fn a b z) ^ 2 := sq_pos_of_pos hSpos
    have hb2a2 : 0 ≤ b ^ 2 - (1 / 400 : ℝ) := by subst ha; nlinarith
    have hb2_le : b ^ 2 ≤ (400 / 398 : ℝ) * (S_fn a b z) ^ 2 := by linarith
    have ht1 : 2 * (1 / 400 : ℝ) * z ^ 2 * (S_fn a b z) ^ 2 ≤
        (2 / 400 : ℝ) * (S_fn a b z) ^ 2 := by nlinarith
    have ht2 : (1 / 400 : ℝ) * (b ^ 2 - 1 / 400) * z ^ 2 * D_fn a z ≤
        (1 / 400 : ℝ) * b ^ 2 := by
      have hzd : z ^ 2 * D_fn a z ≤ 1 := by nlinarith [sq_nonneg z]
      have hba : (b ^ 2 - 1 / 400) * (z ^ 2 * D_fn a z) ≤ b ^ 2 - 1 / 400 := by nlinarith
      linarith
    have ht3 : (399 / 400 : ℝ) * (S_fn a b z) ^ 2 ≤ D_fn a z * (S_fn a b z) ^ 2 := by nlinarith
    linarith
  have hterm3 :
      4 * a ^ 2 * S_fn a b z / (D_fn a z) ^ 2 <
        a ^ 2 * (D_fn a z * (S_fn a b z) ^ 2 - 2 * a ^ 2 * z ^ 2 * (S_fn a b z) ^ 2 -
          a ^ 2 * (b ^ 2 - a ^ 2) * z ^ 2 * D_fn a z) /
          ((D_fn a z) ^ 2 * (S_fn a b z) ^ 3) := by
    have hden : 0 < (D_fn a z) ^ 2 * (S_fn a b z) ^ 3 := by positivity
    have hLHS : 4 * a ^ 2 * S_fn a b z / (D_fn a z) ^ 2 =
        a ^ 2 * (4 * (S_fn a b z) ^ 4) / ((D_fn a z) ^ 2 * (S_fn a b z) ^ 3) := by
      field_simp [hDpos.ne', hSpos.ne']
    rw [hLHS]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hnum (by subst ha; norm_num)) hden
  linarith

private lemma strictAntiOn_q_fn {a b : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b) (hb2 : b ≤ 1 / 10) :
    StrictAntiOn (q_fn a b) (Set.Icc (-1 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (-1) 1) ?_ ?_
  · exact fun z hz => (hasDerivAt_q_fn ha hb1 hb2 hz).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Icc] at hz
    exact deriv_q_fn_neg ha hb1 hb2 (Set.Ioo_subset_Icc_self hz)

private lemma Phi_strict_concave_T {a b z z' : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b)
    (hb2 : b ≤ 1 / 10) (hz : z ∈ Set.Icc (-1 : ℝ) 1) (hz' : z' ∈ Set.Icc (-1 : ℝ) 1)
    (hne : z' ≠ z) :
    Phi_fn a b z' - Phi_fn a b z - q_fn a b z * (T_fn a b z' - T_fn a b z) < 0 := by
  set F : ℝ → ℝ := fun t => Phi_fn a b t - Phi_fn a b z - q_fn a b z * (T_fn a b t - T_fn a b z)
  have hF_deriv : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt F ((q_fn a b t - q_fn a b z) *
        (g_fn a b t / (Real.cos (Theta_fn a b t)) ^ 2)) t := by
    intro t ht
    have h1 := (hasDerivAt_Phi_fn ha hb1 hb2 ht).sub (hasDerivAt_const t (Phi_fn a b z))
    have h2 := ((hasDerivAt_T_fn ha hb1 hb2 ht).sub
      (hasDerivAt_const t (T_fn a b z))).const_mul (q_fn a b z)
    exact (h1.sub h2).congr_deriv (by ring)
  have hF0 : F z = 0 := by simp [F]
  have hAnti := strictAntiOn_q_fn ha hb1 hb2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : StrictMonoOn F (Set.Icc z' z) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc z' z) ?_ ?_
      · intro t ht
        have htm : t ∈ Set.Icc (-1 : ℝ) 1 :=
          ⟨by linarith [ht.1, hz'.1], by linarith [ht.2, hz.2]⟩
        exact (hF_deriv t htm).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have htm : t ∈ Set.Icc (-1 : ℝ) 1 :=
          ⟨by linarith [ht.1, hz'.1], by linarith [ht.2, hz.2]⟩
        rw [(hF_deriv t htm).deriv]
        exact mul_pos (sub_pos.mpr (hAnti htm hz ht.2))
          (div_pos (g_fn_pos ha hb1 t) (sq_pos_of_pos (cos_Theta_pos ha hb1 hb2 htm)))
    have h := hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    rw [hF0] at h; exact h
  · have hanti : StrictAntiOn F (Set.Icc z z') := by
      refine strictAntiOn_of_deriv_neg (convex_Icc z z') ?_ ?_
      · intro t ht
        have htm : t ∈ Set.Icc (-1 : ℝ) 1 :=
          ⟨by linarith [ht.1, hz.1], by linarith [ht.2, hz'.2]⟩
        exact (hF_deriv t htm).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have htm : t ∈ Set.Icc (-1 : ℝ) 1 :=
          ⟨by linarith [ht.1, hz.1], by linarith [ht.2, hz'.2]⟩
        rw [(hF_deriv t htm).deriv]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr (hAnti hz htm ht.1))
          (div_pos (g_fn_pos ha hb1 t) (sq_pos_of_pos (cos_Theta_pos ha hb1 hb2 htm)))
    have h := hanti ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
    rw [hF0] at h; exact h

private lemma injOn_G_unit (n : ℕ) {a b : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b) (hb2 : b ≤ 1 / 10) :
    Set.InjOn (G_unit (n := n) a b) (UnitSphereSet n) := by
  intro x hx y hy hxy
  have hxi : ∀ i : Fin n, x i.castSucc = y i.castSucc := by
    intro i
    have hi := congrArg (fun v : Euc (n + 2) => v i.castSucc.castSucc) hxy
    rw [G_unit_apply_w, G_unit_apply_w] at hi
    have ha0 : a ≠ 0 := by subst ha; norm_num
    exact mul_left_cancel₀ ha0 hi
  have hw : wNormSq x = wNormSq y := by
    unfold wNormSq
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hxi i]
  have hHpos : 0 < Real.sqrt (1 - a ^ 2 * wNormSq x) := by
    rw [wNormSq_eq_one_sub hx]
    exact Real.sqrt_pos.mpr (D_fn_pos ha (zCoord x))
  have hsin := congrArg (fun v : Euc (n + 2) => v (Fin.last (n + 1))) hxy
  rw [G_unit_apply_last, G_unit_apply_last, ← hw] at hsin
  have hsin' : Real.sin (Theta_fn a b (zCoord x)) = Real.sin (Theta_fn a b (zCoord y)) :=
    mul_left_cancel₀ hHpos.ne' hsin
  have hxth := abs_Theta_fn_le ha hb1 hb2 (zCoord_mem_Icc hx)
  have hyth := abs_Theta_fn_le ha hb1 hb2 (zCoord_mem_Icc hy)
  have hpi : (1 / 8 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hth_eq : Theta_fn a b (zCoord x) = Theta_fn a b (zCoord y) :=
    Real.injOn_sin
      ⟨by linarith [(abs_le.mp hxth).1], by linarith [(abs_le.mp hxth).2]⟩
      ⟨by linarith [(abs_le.mp hyth).1], by linarith [(abs_le.mp hyth).2]⟩ hsin'
  have hz_eq : zCoord x = zCoord y := (strictMono_Theta_fn ha hb1).injective hth_eq
  ext k
  by_cases hk : k = Fin.last n
  · subst hk; exact hz_eq
  · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hk
    exact hxi i

private noncomputable def sphNormal {n : ℕ} (a b : ℝ) (x : Euc (n + 1)) : Euc (n + 2) :=
  WithLp.toLp 2 fun k : Fin (n + 2) =>
    if hk : k.val < n then
      2 * (a / (Real.sqrt (D_fn a (zCoord x)) * Real.cos (Theta_fn a b (zCoord x)))) *
        x ⟨k.val, Nat.lt_succ_of_lt hk⟩
    else if k.val = n then
      -(2 * Phi_fn a b (zCoord x) - q_fn a b (zCoord x) * T_fn a b (zCoord x))
    else
      -q_fn a b (zCoord x)

private lemma inner_sphNormal_G_unit {n : ℕ} {a b : ℝ} (ha : a = 1 / 20) (hb1 : a ≤ b)
    (hb2 : b ≤ 1 / 10) (x y : UnitSphere n) :
    ⟪sphNormal a b x.1, G_unit a b y.1⟫ =
      Real.sqrt (D_fn a (zCoord y.1)) * Real.cos (Theta_fn a b (zCoord y.1)) *
        (-(∑ i : Fin n,
            (a * y.1 i.castSucc /
                (Real.sqrt (D_fn a (zCoord y.1)) * Real.cos (Theta_fn a b (zCoord y.1))) -
              a * x.1 i.castSucc /
                (Real.sqrt (D_fn a (zCoord x.1)) * Real.cos (Theta_fn a b (zCoord x.1)))) ^ 2) +
          (Phi_fn a b (zCoord y.1) - Phi_fn a b (zCoord x.1) -
            q_fn a b (zCoord x.1) * (T_fn a b (zCoord y.1) - T_fn a b (zCoord x.1)))) := by
  have hDx := D_fn_pos ha (zCoord x.1)
  have hDy := D_fn_pos ha (zCoord y.1)
  have hcx := cos_Theta_pos ha hb1 hb2 (zCoord_mem_Icc x.2)
  have hcy := cos_Theta_pos ha hb1 hb2 (zCoord_mem_Icc y.2)
  have hHx : Real.sqrt (D_fn a (zCoord x.1)) ≠ 0 := (Real.sqrt_pos.mpr hDx).ne'
  have hHy : Real.sqrt (D_fn a (zCoord y.1)) ≠ 0 := (Real.sqrt_pos.mpr hDy).ne'
  have hHy_eq : 1 - a ^ 2 * wNormSq y.1 = D_fn a (zCoord y.1) := by
    rw [wNormSq_eq_one_sub y.2]; rfl
  rw [inner_split_n2]
  simp only [G_unit_apply_w, G_unit_apply_n, G_unit_apply_last, hHy_eq]
  have hnu_w : ∀ i : Fin n, sphNormal a b x.1 i.castSucc.castSucc =
      2 * (a / (Real.sqrt (D_fn a (zCoord x.1)) * Real.cos (Theta_fn a b (zCoord x.1)))) *
        x.1 i.castSucc := by
    intro i
    change (if hk : i.val < n then _ else _) = _
    simp only [i.isLt, dite_true]
    rfl
  have hnu_n : sphNormal a b x.1 (Fin.last n).castSucc =
      -(2 * Phi_fn a b (zCoord x.1) - q_fn a b (zCoord x.1) * T_fn a b (zCoord x.1)) := by
    change (if hk : n < n then _ else if n = n then _ else _) = _
    simp
  have hnu_l : sphNormal a b x.1 (Fin.last (n + 1)) = -q_fn a b (zCoord x.1) := by
    change (if hk : n + 1 < n then _ else if n + 1 = n then _ else _) = _
    simp
  rw [hnu_n, hnu_l]
  set Hx := Real.sqrt (D_fn a (zCoord x.1))
  set Hy := Real.sqrt (D_fn a (zCoord y.1))
  set cx := Real.cos (Theta_fn a b (zCoord x.1))
  set cy := Real.cos (Theta_fn a b (zCoord y.1))
  set sy := Real.sin (Theta_fn a b (zCoord y.1))
  have hPhiX :
      ∑ i : Fin n, (a * x.1 i.castSucc / (Hx * cx)) ^ 2 = Phi_fn a b (zCoord x.1) := by
    unfold Phi_fn
    have hw := wNormSq_eq_one_sub x.2
    rw [← hw]; unfold wNormSq
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hH2 : Hx ^ 2 = D_fn a (zCoord x.1) := Real.sq_sqrt hDx.le
    rw [div_pow, mul_pow, mul_pow, hH2]
  have hPhiY :
      ∑ i : Fin n, (a * y.1 i.castSucc / (Hy * cy)) ^ 2 = Phi_fn a b (zCoord y.1) := by
    unfold Phi_fn
    have hw := wNormSq_eq_one_sub y.2
    rw [← hw]; unfold wNormSq
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hH2 : Hy ^ 2 = D_fn a (zCoord y.1) := Real.sq_sqrt hDy.le
    rw [div_pow, mul_pow, mul_pow, hH2]
  have hsum_diff :
      ∑ i : Fin n,
          (a * y.1 i.castSucc / (Hy * cy) - a * x.1 i.castSucc / (Hx * cx)) ^ 2 =
        Phi_fn a b (zCoord y.1) + Phi_fn a b (zCoord x.1) -
          2 * ∑ i : Fin n,
            (a * x.1 i.castSucc / (Hx * cx)) * (a * y.1 i.castSucc / (Hy * cy)) := by
    rw [← hPhiY, ← hPhiX, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hsum_lhs :
      ∑ i : Fin n, sphNormal a b x.1 i.castSucc.castSucc * (a * y.1 i.castSucc) =
        Hy * cy * (2 * ∑ i : Fin n,
          (a * x.1 i.castSucc / (Hx * cx)) * (a * y.1 i.castSucc / (Hy * cy))) := by
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hnu_w i]
    field_simp [hHx, hHy, hcx.ne', hcy.ne']
  rw [hsum_diff, hsum_lhs]
  have hTy : T_fn a b (zCoord y.1) = sy / cy := Real.tan_eq_sin_div_cos _
  rw [hTy]
  field_simp [hcy.ne']
  ring

private lemma sphereCurve_hasDerivAt {n : ℕ} (x : UnitSphere n) (u : TangentVec x) :
    HasDerivAt (fun t : ℝ => (1 / ‖x.1 + t • u.1‖) • (x.1 + t • u.1)) u.1 0 := by
  have hnorm : HasDerivAt (fun t : ℝ => ‖x.1 + t • u.1‖ ^ 2) 0 0 := by
    have hfn : (fun t : ℝ => ‖x.1 + t • u.1‖ ^ 2) = fun t => 1 + t ^ 2 * ‖u.1‖ ^ 2 := by
      ext t
      rw [norm_add_sq_real, x.2, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      change 1 ^ 2 + 2 * (t * ⟪x.1, u.1⟫) + t ^ 2 * ‖u.1‖ ^ 2 = _
      have hu : ⟪x.1, u.1⟫ = 0 := u.2
      rw [hu]; ring
    rw [hfn]
    have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖u.1‖ ^ 2))
    exact hd.congr_deriv (by ring)
  have hinv : HasDerivAt (fun t : ℝ => 1 / ‖x.1 + t • u.1‖) 0 0 := by
    have heq : (fun t : ℝ => 1 / ‖x.1 + t • u.1‖) =
        fun t => 1 / Real.sqrt (‖x.1 + t • u.1‖ ^ 2) := by
      ext t; rw [Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    have hsq := (Real.hasDerivAt_sqrt (by simp [x.2])).comp 0 hnorm
    have hdiv := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hsq (by simp [x.2])
    exact hdiv.congr_deriv (by ring)
  have hlin : HasDerivAt (fun t : ℝ => x.1 + t • u.1) u.1 0 :=
    ((hasDerivAt_const (0 : ℝ) x.1).add ((hasDerivAt_id (0 : ℝ)).smul_const u.1)).congr_deriv
      (by simp)
  exact (hinv.smul hlin).congr_deriv (by simp [x.2])

private lemma ellipsoid_sph_embedding (n : ℕ) {r a b : ℝ} (hr : 0 < r)
    (ha : a = 1 / 20) (hb1 : a ≤ b) (hb2 : b ≤ 1 / 10)
    (hA : 0 < r * a) (hB : 0 < r * b) :
    IsSmoothIsometricEmbeddingSphere r (ellipsoidMetric n hA hB) (G_sph r a b) ∧
    IsConvexHypersurfaceSphere (G_sph (n := n) r a b) := by
  have ha0 : 0 < a := by rw [ha]; norm_num
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hb1
  have hGdiff : ∀ x : UnitSphere n, DifferentiableAt ℝ (G_unit a b) x.1 := fun x =>
    ((contDiffOn_G_unit n ha hb1).differentiableOn (by simp)).differentiableAt
      ((isOpen_G_domain n a).mem_nhds (sphere_subset_G_domain n ha x.2))
  have hfderiv_sph : ∀ (x : UnitSphere n) (v : Euc (n + 1)),
      fderiv ℝ (G_sph r a b) x.1 v = r • fderiv ℝ (G_unit a b) x.1 v := by
    intro x v
    have h := ((hGdiff x).hasFDerivAt.const_smul r).fderiv
    exact congrArg (fun L : Euc (n + 1) →L[ℝ] Euc (n + 2) => L v) h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨G_domain n a, isOpen_G_domain n a, sphere_subset_G_domain n ha, ?_⟩
    show ContDiffOn ℝ (⊤ : ℕ∞) (fun x => r • G_unit a b x) (G_domain n a)
    exact (contDiffOn_const (c := r)).smul (contDiffOn_G_unit n ha hb1)
  · intro x
    unfold G_sph
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_G_unit_eq_one ha x, mul_one]
  · intro x hx y hy hxy
    have h1 : G_unit a b x = G_unit a b y := smul_right_injective _ hr.ne' hxy
    exact injOn_G_unit n ha hb1 hb2 hx hy h1
  · intro x u v
    rw [hfderiv_sph, hfderiv_sph, inner_smul_left, inner_smul_right,
      inner_fderiv_G_unit ha hb1 x u v]
    change _ = ⟪diagCLM n (r * a) (r * b) u.1, diagCLM n (r * a) (r * b) v.1⟫
    rw [inner_diagCLM]
    simp only [conj_trivial]
    ring
  · refine ⟨EuclideanSpace.single (Fin.last n).castSucc 1, ?_, ?_⟩
    · simp
    · intro x
      rw [EuclideanSpace.inner_single_left]
      simp only [conj_trivial, one_mul]
      unfold G_sph
      change 0 < r * G_unit a b x.1 (Fin.last n).castSucc
      rw [G_unit_apply_n, wNormSq_eq_one_sub x.2]
      exact mul_pos hr (mul_pos (Real.sqrt_pos.mpr (D_fn_pos ha (zCoord x.1)))
        (cos_Theta_pos ha hb1 hb2 (zCoord_mem_Icc x.2)))
  · intro x
    refine ⟨sphNormal a b x.1, ?_, ?_, ?_, ?_⟩
    · intro h0
      by_cases hz : zCoord x.1 = 0
      · have hsum : wNormSq x.1 = 1 := by rw [wNormSq_eq_one_sub x.2, hz]; ring
        have hex : ∃ i : Fin n, x.1 i.castSucc ≠ 0 := by
          by_contra hall; push Not at hall
          have : wNormSq x.1 = 0 := Finset.sum_eq_zero fun i _ => by simp [hall i]
          linarith
        rcases hex with ⟨i, hi⟩
        have hcoord := congrArg (fun v : Euc (n + 2) => v i.castSucc.castSucc) h0
        change (if hk : i.val < n then _ else _) = 0 at hcoord
        simp only [i.isLt, dite_true] at hcoord
        have hcoord' : 2 * (a / (Real.sqrt (D_fn a (zCoord x.1)) *
            Real.cos (Theta_fn a b (zCoord x.1)))) * x.1 i.castSucc = 0 := hcoord
        have hpos : 0 < 2 * (a / (Real.sqrt (D_fn a (zCoord x.1)) *
            Real.cos (Theta_fn a b (zCoord x.1)))) :=
          mul_pos two_pos (div_pos ha0 (mul_pos (Real.sqrt_pos.mpr (D_fn_pos ha _))
            (cos_Theta_pos ha hb1 hb2 (zCoord_mem_Icc x.2))))
        exact hi ((mul_eq_zero.mp hcoord').resolve_left hpos.ne')
      · have hcoord := congrArg (fun v : Euc (n + 2) => v (Fin.last (n + 1))) h0
        change (if hk : n + 1 < n then _ else if n + 1 = n then _ else _) = 0 at hcoord
        simp only [show ¬ (n + 1 < n) by omega, show ¬ (n + 1 = n) by omega, dite_false,
          ite_false, neg_eq_zero] at hcoord
        have hq0 : q_fn a b 0 = 0 := by
          unfold q_fn T_fn
          rw [Theta_fn_zero, Real.tan_zero]; ring
        have hanti := strictAntiOn_q_fn ha hb1 hb2
        rcases lt_or_gt_of_ne hz with hlt | hgt
        · linarith [hanti (zCoord_mem_Icc x.2) ⟨by norm_num, by norm_num⟩ hlt]
        · linarith [hanti ⟨by norm_num, by norm_num⟩ (zCoord_mem_Icc x.2) hgt]
    · unfold G_sph
      rw [inner_smul_right, inner_sphNormal_G_unit ha hb1 hb2 x x]
      simp
    · intro u
      have hmax : IsLocalMax
          (fun t : ℝ => ⟪sphNormal a b x.1,
            G_sph r a b ((1 / ‖x.1 + t • u.1‖) • (x.1 + t • u.1))⟫) 0 := by
        refine Filter.Eventually.of_forall fun t => ?_
        have hpos : 0 < ‖x.1 + t • u.1‖ := by
          have hsq : ‖x.1 + t • u.1‖ ^ 2 = 1 + t ^ 2 * ‖u.1‖ ^ 2 := by
            rw [norm_add_sq_real, x.2, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
              sq_abs]
            change 1 ^ 2 + 2 * (t * ⟪x.1, u.1⟫) + t ^ 2 * ‖u.1‖ ^ 2 = _
            have hu : ⟪x.1, u.1⟫ = 0 := u.2
            rw [hu]; ring
          have : 0 < ‖x.1 + t • u.1‖ ^ 2 := by rw [hsq]; positivity
          exact norm_pos_iff.mpr fun h => by
            rw [h, norm_zero, zero_pow two_ne_zero] at this; linarith
        have hy : ‖(1 / ‖x.1 + t • u.1‖) • (x.1 + t • u.1)‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hpos.ne']
        have h0 : ⟪sphNormal a b x.1,
            G_sph r a b ((1 / ‖x.1 + (0 : ℝ) • u.1‖) • (x.1 + (0 : ℝ) • u.1))⟫ = 0 := by
          simp only [zero_smul, add_zero, x.2, div_one, one_smul]
          unfold G_sph
          rw [inner_smul_right, inner_sphNormal_G_unit ha hb1 hb2 x x]; simp
        dsimp only
        rw [h0]
        unfold G_sph
        rw [inner_smul_right, inner_sphNormal_G_unit ha hb1 hb2 x ⟨_, hy⟩]
        set y : UnitSphere n := ⟨_, hy⟩
        have hfac : 0 < Real.sqrt (D_fn a (zCoord y.1)) *
            Real.cos (Theta_fn a b (zCoord y.1)) :=
          mul_pos (Real.sqrt_pos.mpr (D_fn_pos ha _))
            (cos_Theta_pos ha hb1 hb2 (zCoord_mem_Icc y.2))
        have hsum_le : -(∑ i : Fin n,
            (a * y.1 i.castSucc /
                (Real.sqrt (D_fn a (zCoord y.1)) * Real.cos (Theta_fn a b (zCoord y.1))) -
              a * x.1 i.castSucc /
                (Real.sqrt (D_fn a (zCoord x.1)) *
                  Real.cos (Theta_fn a b (zCoord x.1)))) ^ 2) ≤ 0 :=
          neg_nonpos.mpr (Finset.sum_nonneg fun i _ => sq_nonneg _)
        have hphi_le :
            Phi_fn a b (zCoord y.1) - Phi_fn a b (zCoord x.1) -
              q_fn a b (zCoord x.1) * (T_fn a b (zCoord y.1) - T_fn a b (zCoord x.1)) ≤ 0 := by
          by_cases hzy : zCoord y.1 = zCoord x.1
          · simp [hzy]
          · exact (Phi_strict_concave_T ha hb1 hb2 (zCoord_mem_Icc x.2)
              (zCoord_mem_Icc y.2) hzy).le
        exact mul_nonpos_of_nonneg_of_nonpos hr.le
          (mul_nonpos_of_nonneg_of_nonpos hfac.le (by linarith))
      have hd1 : HasDerivAt (fun t : ℝ => G_sph r a b ((1 / ‖x.1 + t • u.1‖) • (x.1 + t • u.1)))
          (fderiv ℝ (G_sph r a b) x.1 u.1) 0 := by
        have hGs0 : HasFDerivAt (G_sph r a b) (fderiv ℝ (G_sph r a b) x.1) x.1 :=
          ((hGdiff x).const_smul r).hasFDerivAt
        have hGs : HasFDerivAt (G_sph r a b) (fderiv ℝ (G_sph r a b) x.1)
            ((1 / ‖x.1 + (0 : ℝ) • u.1‖) • (x.1 + (0 : ℝ) • u.1)) := by
          rwa [zero_smul, add_zero, x.2, div_one, one_smul]
        exact hGs.comp_hasDerivAt 0 (sphereCurve_hasDerivAt x u)
      have hd2 : HasDerivAt
          (fun t : ℝ => ⟪sphNormal a b x.1,
            G_sph r a b ((1 / ‖x.1 + t • u.1‖) • (x.1 + t • u.1))⟫)
          ⟪sphNormal a b x.1, fderiv ℝ (G_sph r a b) x.1 u.1⟫ 0 :=
        (innerSL ℝ (sphNormal a b x.1)).hasFDerivAt.comp_hasDerivAt 0 hd1
      exact hmax.hasDerivAt_eq_zero hd2
    · intro y hy
      unfold G_sph
      rw [inner_smul_right, inner_sphNormal_G_unit ha hb1 hb2 x y]
      have hfac : 0 < Real.sqrt (D_fn a (zCoord y.1)) *
          Real.cos (Theta_fn a b (zCoord y.1)) :=
        mul_pos (Real.sqrt_pos.mpr (D_fn_pos ha _))
          (cos_Theta_pos ha hb1 hb2 (zCoord_mem_Icc y.2))
      by_cases hzy : zCoord y.1 = zCoord x.1
      · have hphi0 :
            Phi_fn a b (zCoord y.1) - Phi_fn a b (zCoord x.1) -
              q_fn a b (zCoord x.1) * (T_fn a b (zCoord y.1) - T_fn a b (zCoord x.1)) = 0 := by
          simp [hzy]
        rw [hphi0, add_zero]
        have hex : ∃ i : Fin n, y.1 i.castSucc ≠ x.1 i.castSucc := by
          by_contra hall; push Not at hall
          apply hy; apply Subtype.ext; ext k
          by_cases hk : k = Fin.last n
          · subst hk; exact hzy
          · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hk; exact hall i
        rcases hex with ⟨i, hi⟩
        have hpos_sum : 0 < ∑ j : Fin n,
            (a * y.1 j.castSucc /
                (Real.sqrt (D_fn a (zCoord y.1)) * Real.cos (Theta_fn a b (zCoord y.1))) -
              a * x.1 j.castSucc /
                (Real.sqrt (D_fn a (zCoord x.1)) * Real.cos (Theta_fn a b (zCoord x.1)))) ^ 2 := by
          refine Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩
          rw [hzy]
          refine sq_pos_of_ne_zero ?_
          have hden : Real.sqrt (D_fn a (zCoord x.1)) *
              Real.cos (Theta_fn a b (zCoord x.1)) ≠ 0 :=
            (mul_pos (Real.sqrt_pos.mpr (D_fn_pos ha _))
              (cos_Theta_pos ha hb1 hb2 (zCoord_mem_Icc x.2))).ne'
          intro hsub
          have heq : a * y.1 i.castSucc / (Real.sqrt (D_fn a (zCoord x.1)) *
              Real.cos (Theta_fn a b (zCoord x.1))) =
              a * x.1 i.castSucc / (Real.sqrt (D_fn a (zCoord x.1)) *
                Real.cos (Theta_fn a b (zCoord x.1))) := sub_eq_zero.mp hsub
          have heq2 : a * y.1 i.castSucc = a * x.1 i.castSucc := by
            have := congrArg (· * (Real.sqrt (D_fn a (zCoord x.1)) *
              Real.cos (Theta_fn a b (zCoord x.1)))) heq
            simpa [div_mul_cancel₀ _ hden] using this
          exact hi (mul_left_cancel₀ ha0.ne' heq2)
        exact mul_neg_of_pos_of_neg hr (mul_neg_of_pos_of_neg hfac (neg_lt_zero.mpr hpos_sum))
      · have hphi_lt := Phi_strict_concave_T ha hb1 hb2 (zCoord_mem_Icc x.2)
          (zCoord_mem_Icc y.2) hzy
        have hsum_le : -(∑ i : Fin n,
            (a * y.1 i.castSucc /
                (Real.sqrt (D_fn a (zCoord y.1)) * Real.cos (Theta_fn a b (zCoord y.1))) -
              a * x.1 i.castSucc /
                (Real.sqrt (D_fn a (zCoord x.1)) *
                  Real.cos (Theta_fn a b (zCoord x.1)))) ^ 2) ≤ 0 :=
          neg_nonpos.mpr (Finset.sum_nonneg fun i _ => sq_nonneg _)
        exact mul_neg_of_pos_of_neg hr (mul_neg_of_pos_of_neg hfac (by linarith))

/-! ### Section 3: Intrinsic path distance, diameter, and isometry invariance -/

private structure C1Seg (n : ℕ) where
  γ : ℝ → Euc (n + 1)
  hSmooth : ∃ V : Set ℝ, IsOpen V ∧ Set.Icc (0 : ℝ) 1 ⊆ V ∧ ContDiffOn ℝ 1 γ V
  hSphere : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ = 1

private lemma C1Seg.deriv_isTangent {n : ℕ} (s : C1Seg n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : IsTangent (s.γ t) (deriv s.γ t) := by
  rcases s.hSmooth with ⟨V, hV, hsub, hC⟩
  have hDiff : DifferentiableAt ℝ s.γ t :=
    (hC.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds (hsub ht))
  have hd1 : HasDerivAt (fun u => ‖s.γ u‖ ^ 2) (2 * ⟪s.γ t, deriv s.γ t⟫) t := by
    have h := hDiff.hasDerivAt.inner ℝ hDiff.hasDerivAt
    have heq : (fun u => ⟪s.γ u, s.γ u⟫) = fun u => ‖s.γ u‖ ^ 2 :=
      funext fun u => real_inner_self_eq_norm_sq (s.γ u)
    rw [heq] at h
    refine h.congr_deriv ?_
    rw [real_inner_comm (deriv s.γ t) (s.γ t)]; ring
  have hd2 : HasDerivWithinAt (fun u => ‖s.γ u‖ ^ 2) 0 (Set.Icc (0 : ℝ) 1) t := by
    have hc : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0 (Set.Icc (0 : ℝ) 1) t :=
      hasDerivWithinAt_const t _ 1
    refine hc.congr (fun u hu => ?_) (by rw [s.hSphere t ht]; norm_num)
    rw [s.hSphere u hu]; norm_num
  have heq0 : 2 * ⟪s.γ t, deriv s.γ t⟫ = 0 :=
    (hd1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)).symm.trans
      (hd2.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht))
  change ⟪s.γ t, deriv s.γ t⟫ = 0
  linarith

private noncomputable def segLength {n : ℕ} (g : SmoothRiemannianMetric n) (s : C1Seg n) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (evalExt g (s.γ t) (deriv s.γ t) (deriv s.γ t))

private lemma segLength_nonneg {n : ℕ} (g : SmoothRiemannianMetric n) (s : C1Seg n) :
    0 ≤ segLength g s :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _

private inductive C1Path (n : ℕ) : UnitSphere n → UnitSphere n → Type where
  | refl (p : UnitSphere n) : C1Path n p p
  | cons {p q r : UnitSphere n} (s : C1Seg n)
      (h0 : s.γ 0 = p.1) (h1 : s.γ 1 = q.1) (rest : C1Path n q r) : C1Path n p r

private noncomputable def pathLength {n : ℕ} (g : SmoothRiemannianMetric n) :
    ∀ {p q : UnitSphere n}, C1Path n p q → ℝ
  | _, _, C1Path.refl _ => 0
  | _, _, C1Path.cons s _ _ rest => segLength g s + pathLength g rest

private lemma pathLength_nonneg {n : ℕ} (g : SmoothRiemannianMetric n)
    {p q : UnitSphere n} (P : C1Path n p q) : 0 ≤ pathLength g P := by
  induction P with
  | refl _ => exact le_rfl
  | cons s _ _ rest ih => exact add_nonneg (segLength_nonneg g s) ih

private def C1Path.append {n : ℕ} {p q r : UnitSphere n} :
    C1Path n p q → C1Path n q r → C1Path n p r
  | C1Path.refl _, Q => Q
  | C1Path.cons s h0 h1 rest, Q => C1Path.cons s h0 h1 (rest.append Q)

private lemma pathLength_append {n : ℕ} (g : SmoothRiemannianMetric n)
    {p q r : UnitSphere n} (P : C1Path n p q) (Q : C1Path n q r) :
    pathLength g (P.append Q) = pathLength g P + pathLength g Q := by
  induction P with
  | refl _ => simp [C1Path.append, pathLength]
  | cons s h0 h1 rest ih => simp [C1Path.append, pathLength, ih, add_assoc]

private noncomputable def riemDist {n : ℕ} (g : SmoothRiemannianMetric n)
    (p q : UnitSphere n) : ℝ :=
  sInf {L : ℝ | ∃ P : C1Path n p q, pathLength g P = L}

private noncomputable def maxDistFrom {n : ℕ} (g : SmoothRiemannianMetric n)
    (p : UnitSphere n) : ℝ :=
  sSup (Set.range fun q : UnitSphere n => riemDist g p q)

private noncomputable def riemDiam {n : ℕ} (g : SmoothRiemannianMetric n) : ℝ :=
  sSup (Set.range fun pq : UnitSphere n × UnitSphere n => riemDist g pq.1 pq.2)

private lemma riemDist_le_pathLength {n : ℕ} (g : SmoothRiemannianMetric n)
    {p q : UnitSphere n} (P : C1Path n p q) :
    riemDist g p q ≤ pathLength g P :=
  csInf_le ⟨0, by rintro _ ⟨Q, rfl⟩; exact pathLength_nonneg g Q⟩ ⟨P, rfl⟩

private lemma mapSeg_smooth {n : ℕ} {U : Set (Euc (n + 1))} {Ψ : Euc (n + 1) → Euc (n + 1)}
    (hU : IsOpen U) (hsubU : UnitSphereSet n ⊆ U) (hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ U)
    (s : C1Seg n) :
    ∃ V' : Set ℝ, IsOpen V' ∧ Set.Icc (0 : ℝ) 1 ⊆ V' ∧ ContDiffOn ℝ 1 (Ψ ∘ s.γ) V' := by
  rcases s.hSmooth with ⟨V, hV, hsubV, hC⟩
  refine ⟨V ∩ s.γ ⁻¹' U, hC.continuousOn.isOpen_inter_preimage hV hU, ?_, ?_⟩
  · intro t ht
    exact ⟨hsubV ht, hsubU (s.hSphere t ht)⟩
  · exact (hΨ.of_le (by simp)).comp (hC.mono Set.inter_subset_left)
      (fun t ht => ht.2)

private lemma mapSeg_sphere {n : ℕ} {Ψ : Euc (n + 1) → Euc (n + 1)}
    {ψ : UnitSphere n ≃ UnitSphere n} (hΨeq : ∀ x : UnitSphere n, Ψ x.1 = (ψ x).1)
    (s : C1Seg n) : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(Ψ ∘ s.γ) t‖ = 1 := by
  intro t ht
  change ‖Ψ (s.γ t)‖ = 1
  rw [hΨeq ⟨s.γ t, s.hSphere t ht⟩]
  exact (ψ ⟨s.γ t, s.hSphere t ht⟩).2

private def mapSeg {n : ℕ} {U : Set (Euc (n + 1))} {Ψ : Euc (n + 1) → Euc (n + 1)}
    {ψ : UnitSphere n ≃ UnitSphere n}
    (hU : IsOpen U) (hsubU : UnitSphereSet n ⊆ U) (hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ U)
    (hΨeq : ∀ x : UnitSphere n, Ψ x.1 = (ψ x).1) (s : C1Seg n) : C1Seg n where
  γ := Ψ ∘ s.γ
  hSmooth := mapSeg_smooth hU hsubU hΨ s
  hSphere := mapSeg_sphere hΨeq s

private lemma segLength_mapSeg {n : ℕ} {g₁ g₂ : SmoothRiemannianMetric n}
    {ψ : UnitSphere n ≃ UnitSphere n}
    {U : Set (Euc (n + 1))} {Ψ : Euc (n + 1) → Euc (n + 1)}
    (hU : IsOpen U) (hsubU : UnitSphereSet n ⊆ U) (hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ U)
    (hΨeq : ∀ x : UnitSphere n, Ψ x.1 = (ψ x).1)
    (hiso : ∀ (x : UnitSphere n) (u v : TangentVec x),
      ∃ (du dv : TangentVec (ψ x)),
        du.1 = fderiv ℝ Ψ x.1 u.1 ∧ dv.1 = fderiv ℝ Ψ x.1 v.1 ∧
        g₂.eval (ψ x) du dv = g₁.eval x u v)
    (s : C1Seg n) :
    segLength g₂ (mapSeg hU hsubU hΨ hΨeq s) = segLength g₁ s := by
  unfold segLength
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  rcases s.hSmooth with ⟨V, hV, hsubV, hC⟩
  have hDiffγ : DifferentiableAt ℝ s.γ t :=
    (hC.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds (hsubV ht))
  have hDiffΨ : DifferentiableAt ℝ Ψ (s.γ t) :=
    (hΨ.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds (hsubU (s.hSphere t ht)))
  have hder : deriv (Ψ ∘ s.γ) t = fderiv ℝ Ψ (s.γ t) (deriv s.γ t) :=
    (hDiffΨ.hasFDerivAt.comp_hasDerivAt t hDiffγ.hasDerivAt).deriv
  set x : UnitSphere n := ⟨s.γ t, s.hSphere t ht⟩
  set u : TangentVec x := ⟨deriv s.γ t, s.deriv_isTangent ht⟩
  rcases hiso x u u with ⟨du, dv, hdu, hdv, heval⟩
  have hduv : du = dv := Subtype.ext (hdu.trans hdv.symm)
  subst hduv
  change Real.sqrt (evalExt g₂ (Ψ x.1) (deriv (Ψ ∘ s.γ) t) (deriv (Ψ ∘ s.γ) t)) =
    Real.sqrt (evalExt g₁ x.1 u.1 u.1)
  rw [hder, hΨeq x, ← hdu, evalExt_eq_eval g₂ (ψ x) du du, evalExt_eq_eval g₁ x u u, heval]

private lemma mapPath_h0 {n : ℕ} {Ψ : Euc (n + 1) → Euc (n + 1)}
    {ψ : UnitSphere n ≃ UnitSphere n} (hΨeq : ∀ x : UnitSphere n, Ψ x.1 = (ψ x).1)
    {p : UnitSphere n} {s : C1Seg n} (h0 : s.γ 0 = p.1) : (Ψ ∘ s.γ) 0 = (ψ p).1 := by
  change Ψ (s.γ 0) = (ψ p).1; rw [h0, hΨeq]

private lemma mapPath_h1 {n : ℕ} {Ψ : Euc (n + 1) → Euc (n + 1)}
    {ψ : UnitSphere n ≃ UnitSphere n} (hΨeq : ∀ x : UnitSphere n, Ψ x.1 = (ψ x).1)
    {q : UnitSphere n} {s : C1Seg n} (h1 : s.γ 1 = q.1) : (Ψ ∘ s.γ) 1 = (ψ q).1 := by
  change Ψ (s.γ 1) = (ψ q).1; rw [h1, hΨeq]

private def mapPath {n : ℕ} {U : Set (Euc (n + 1))} {Ψ : Euc (n + 1) → Euc (n + 1)}
    {ψ : UnitSphere n ≃ UnitSphere n}
    (hU : IsOpen U) (hsubU : UnitSphereSet n ⊆ U) (hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ U)
    (hΨeq : ∀ x : UnitSphere n, Ψ x.1 = (ψ x).1) :
    ∀ {p q : UnitSphere n}, C1Path n p q → C1Path n (ψ p) (ψ q)
  | _, _, C1Path.refl p => C1Path.refl (ψ p)
  | _, _, C1Path.cons s h0 h1 rest =>
    C1Path.cons (mapSeg hU hsubU hΨ hΨeq s) (mapPath_h0 hΨeq h0) (mapPath_h1 hΨeq h1)
      (mapPath hU hsubU hΨ hΨeq rest)

private lemma pathLength_mapPath {n : ℕ} {g₁ g₂ : SmoothRiemannianMetric n}
    {ψ : UnitSphere n ≃ UnitSphere n}
    {U : Set (Euc (n + 1))} {Ψ : Euc (n + 1) → Euc (n + 1)}
    (hU : IsOpen U) (hsubU : UnitSphereSet n ⊆ U) (hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ U)
    (hΨeq : ∀ x : UnitSphere n, Ψ x.1 = (ψ x).1)
    (hiso : ∀ (x : UnitSphere n) (u v : TangentVec x),
      ∃ (du dv : TangentVec (ψ x)),
        du.1 = fderiv ℝ Ψ x.1 u.1 ∧ dv.1 = fderiv ℝ Ψ x.1 v.1 ∧
        g₂.eval (ψ x) du dv = g₁.eval x u v)
    {p q : UnitSphere n} (P : C1Path n p q) :
    pathLength g₂ (mapPath hU hsubU hΨ hΨeq P) = pathLength g₁ P := by
  induction P with
  | refl _ => rfl
  | cons s h0 h1 rest ih =>
    simp only [mapPath, pathLength, segLength_mapSeg hU hsubU hΨ hΨeq hiso s, ih]

private lemma isSmoothIsometry_symm {n : ℕ} {g₁ g₂ : SmoothRiemannianMetric n}
    {ψ : UnitSphere n ≃ UnitSphere n} (h : IsSmoothIsometry g₁ g₂ ψ) :
    IsSmoothIsometry g₂ g₁ ψ.symm := by
  rcases h with ⟨U, V, Ψ, Φ, hU, hV, hsubU, hsubV, hΨ, hΦ, hΨeq, hΦeq, hiso⟩
  refine ⟨V, U, Φ, Ψ, hV, hU, hsubV, hsubU, hΦ, hΨ, hΦeq, ?_, ?_⟩
  · intro x; simpa using hΨeq x
  · intro y w₁ w₂
    have hDiffΦ : DifferentiableAt ℝ Φ y.1 :=
      (hΦ.differentiableOn (by simp)).differentiableAt (hV.mem_nhds (hsubV y.2))
    have hDiffΨ : DifferentiableAt ℝ Ψ (ψ.symm y).1 :=
      (hΨ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hsubU (ψ.symm y).2))
    have htan : ∀ w : TangentVec y,
        IsTangent (ψ.symm y).1 (fderiv ℝ Φ y.1 w.1) ∧
          fderiv ℝ Ψ (ψ.symm y).1 (fderiv ℝ Φ y.1 w.1) = w.1 := by
      intro w
      let c : ℝ → Euc (n + 1) := fun t => (1 / ‖y.1 + t • w.1‖) • (y.1 + t • w.1)
      have hc : HasDerivAt c w.1 0 := sphereCurve_hasDerivAt y w
      have hc_sph : ∀ t : ℝ, ‖c t‖ = 1 := by
        intro t
        have hsq : ‖y.1 + t • w.1‖ ^ 2 = 1 + t ^ 2 * ‖w.1‖ ^ 2 := by
          rw [norm_add_sq_real, y.2, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
            sq_abs]
          change 1 ^ 2 + 2 * (t * ⟪y.1, w.1⟫) + t ^ 2 * ‖w.1‖ ^ 2 = _
          have hw : ⟪y.1, w.1⟫ = 0 := w.2
          rw [hw]; ring
        have hpos : 0 < ‖y.1 + t • w.1‖ :=
          norm_pos_iff.mpr fun h0 => by
            rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
            nlinarith [sq_nonneg t, sq_nonneg ‖w.1‖]
        change ‖(1 / ‖y.1 + t • w.1‖) • (y.1 + t • w.1)‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hpos.ne']
      have hc0 : c 0 = y.1 := by simp [c, y.2]
      have hdΦ : HasDerivAt (Φ ∘ c) (fderiv ℝ Φ y.1 w.1) 0 := by
        have hDiffΦ' : HasFDerivAt Φ (fderiv ℝ Φ y.1) (c 0) := by
          rw [hc0]; exact hDiffΦ.hasFDerivAt
        exact hDiffΦ'.comp_hasDerivAt 0 hc
      have hnormΦ : ∀ t : ℝ, ‖(Φ ∘ c) t‖ ^ 2 = 1 := by
        intro t
        change ‖Φ (c t)‖ ^ 2 = 1
        rw [hΦeq ⟨c t, hc_sph t⟩, (ψ.symm ⟨c t, hc_sph t⟩).2]; norm_num
      have hΦ0 : (Φ ∘ c) 0 = (ψ.symm y).1 := by
        change Φ (c 0) = _; rw [hc0, hΦeq]
      have htan1 : IsTangent (ψ.symm y).1 (fderiv ℝ Φ y.1 w.1) := by
        have hd_n := hdΦ.inner ℝ hdΦ
        have heq : (fun t => ⟪(Φ ∘ c) t, (Φ ∘ c) t⟫) = fun _ => (1 : ℝ) :=
          funext fun t => by rw [real_inner_self_eq_norm_sq, hnormΦ t]
        rw [heq] at hd_n
        have h0 := hd_n.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
        change ⟪(ψ.symm y).1, fderiv ℝ Φ y.1 w.1⟫ = 0
        rw [hΦ0, real_inner_comm (ψ.symm y).1 (fderiv ℝ Φ y.1 w.1)] at h0
        linarith
      have hid : ∀ t : ℝ, (Ψ ∘ (Φ ∘ c)) t = c t := by
        intro t
        change Ψ (Φ (c t)) = c t
        rw [hΦeq ⟨c t, hc_sph t⟩, hΨeq, ψ.apply_symm_apply]
      have hDiffΨ' : HasFDerivAt Ψ (fderiv ℝ Ψ (ψ.symm y).1) ((Φ ∘ c) 0) := by
        rw [hΦ0]; exact hDiffΨ.hasFDerivAt
      have hcomp := hDiffΨ'.comp_hasDerivAt (0 : ℝ) hdΦ
      have hcomp' : HasDerivAt c (fderiv ℝ Ψ (ψ.symm y).1 (fderiv ℝ Φ y.1 w.1)) 0 := by
        have hfun : Ψ ∘ (Φ ∘ c) = c := funext hid
        rwa [hfun] at hcomp
      exact ⟨htan1, hcomp'.unique hc⟩
    obtain ⟨ht1, hi1⟩ := htan w₁
    obtain ⟨ht2, hi2⟩ := htan w₂
    set u₁ : TangentVec (ψ.symm y) := ⟨fderiv ℝ Φ y.1 w₁.1, ht1⟩
    set u₂ : TangentVec (ψ.symm y) := ⟨fderiv ℝ Φ y.1 w₂.1, ht2⟩
    rcases hiso (ψ.symm y) u₁ u₂ with ⟨du₁, du₂, hdu₁, hdu₂, hev⟩
    refine ⟨u₁, u₂, rfl, rfl, ?_⟩
    rw [← hev]
    have hcast : ∀ (z : UnitSphere n) (hz : z = y) (a b : TangentVec z),
        a.1 = w₁.1 → b.1 = w₂.1 → g₂.eval z a b = g₂.eval y w₁ w₂ := by
      rintro z rfl a b ha1 hb1
      congr 1
      · exact Subtype.ext ha1
      · exact Subtype.ext hb1
    exact hcast (ψ (ψ.symm y)) (ψ.apply_symm_apply y) du₁ du₂ (hdu₁.trans hi1) (hdu₂.trans hi2)

private lemma pathLength_cast {n : ℕ} (g : SmoothRiemannianMetric n)
    {p p' q q' : UnitSphere n} (hp : p = p') (hq : q = q') (P : C1Path n p q) :
    ∃ P' : C1Path n p' q', pathLength g P' = pathLength g P := by
  subst hp; subst hq; exact ⟨P, rfl⟩

private lemma riemDist_isometry {n : ℕ} {g₁ g₂ : SmoothRiemannianMetric n}
    {ψ : UnitSphere n ≃ UnitSphere n} (h : IsSmoothIsometry g₁ g₂ ψ)
    (p q : UnitSphere n) :
    riemDist g₂ (ψ p) (ψ q) = riemDist g₁ p q := by
  unfold riemDist
  congr 1
  ext L
  constructor
  · rintro ⟨Q, rfl⟩
    rcases isSmoothIsometry_symm h with ⟨V, _, Φ, _, hV, _, hsubV, _, hΦ, _, hΦeq, _, hiso'⟩
    obtain ⟨P, hPlen⟩ := pathLength_cast g₁ (ψ.symm_apply_apply p) (ψ.symm_apply_apply q)
      (mapPath hV hsubV hΦ hΦeq Q)
    exact ⟨P, hPlen.trans (pathLength_mapPath hV hsubV hΦ hΦeq hiso' Q)⟩
  · rintro ⟨P, rfl⟩
    rcases h with ⟨U, _, Ψ, _, hU, _, hsubU, _, hΨ, _, hΨeq, _, hiso⟩
    exact ⟨mapPath hU hsubU hΨ hΨeq P, pathLength_mapPath hU hsubU hΨ hΨeq hiso P⟩

private lemma maxDistFrom_isometry {n : ℕ} {g₁ g₂ : SmoothRiemannianMetric n}
    {ψ : UnitSphere n ≃ UnitSphere n} (h : IsSmoothIsometry g₁ g₂ ψ)
    (p : UnitSphere n) :
    maxDistFrom g₂ (ψ p) = maxDistFrom g₁ p := by
  unfold maxDistFrom
  congr 1
  ext L
  simp only [Set.mem_range]
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨ψ.symm q, ?_⟩
    have := riemDist_isometry h p (ψ.symm q)
    simpa using this.symm
  · rintro ⟨q, rfl⟩
    exact ⟨ψ q, riemDist_isometry h p q⟩

private lemma riemDiam_isometry {n : ℕ} {g₁ g₂ : SmoothRiemannianMetric n}
    (h : AreIsometric g₁ g₂) : riemDiam g₂ = riemDiam g₁ := by
  rcases h with ⟨ψ, hψ⟩
  unfold riemDiam
  congr 1
  ext L
  simp only [Set.mem_range]
  constructor
  · rintro ⟨⟨p, q⟩, rfl⟩
    refine ⟨(ψ.symm p, ψ.symm q), ?_⟩
    have := riemDist_isometry hψ (ψ.symm p) (ψ.symm q)
    simpa using this.symm
  · rintro ⟨⟨p, q⟩, rfl⟩
    exact ⟨(ψ p, ψ q), riemDist_isometry hψ p q⟩

/-! ### Section 4: Exact diameter and non-triviality of prolate ellipsoids -/

private noncomputable def merSpeed (A B u : ℝ) : ℝ :=
  Real.sqrt (A ^ 2 * (Real.cos u) ^ 2 + B ^ 2 * (Real.sin u) ^ 2)

private noncomputable def merLen (A B u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, merSpeed A B s

private noncomputable def L_mer (A B : ℝ) : ℝ :=
  merLen A B Real.pi

private lemma merSpeed_continuous (A B : ℝ) : Continuous (merSpeed A B) := by
  unfold merSpeed; fun_prop

private lemma merSpeed_ge_A {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (u : ℝ) :
    A ≤ merSpeed A B u := by
  unfold merSpeed
  have h1 : A ^ 2 ≤ A ^ 2 * (Real.cos u) ^ 2 + B ^ 2 * (Real.sin u) ^ 2 := by
    have hc := Real.cos_sq_add_sin_sq u
    have hAB2 : A ^ 2 ≤ B ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hAB2 (sq_nonneg (Real.sin u))
    nlinarith
  calc A = Real.sqrt (A ^ 2) := (Real.sqrt_sq hA.le).symm
    _ ≤ Real.sqrt (A ^ 2 * (Real.cos u) ^ 2 + B ^ 2 * (Real.sin u) ^ 2) := Real.sqrt_le_sqrt h1

private lemma merSpeed_le_B {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (u : ℝ) :
    merSpeed A B u ≤ B := by
  unfold merSpeed
  have hB : 0 < B := lt_of_lt_of_le hA hAB
  have h1 : A ^ 2 * (Real.cos u) ^ 2 + B ^ 2 * (Real.sin u) ^ 2 ≤ B ^ 2 := by
    have hc := Real.cos_sq_add_sin_sq u
    have hAB2 : A ^ 2 ≤ B ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hAB2 (sq_nonneg (Real.cos u))
    nlinarith
  calc Real.sqrt (A ^ 2 * (Real.cos u) ^ 2 + B ^ 2 * (Real.sin u) ^ 2)
      ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt h1
    _ = B := Real.sqrt_sq hB.le

private lemma merLen_pi_div_two (A B : ℝ) :
    merLen A B (Real.pi / 2) = L_mer A B / 2 := by
  unfold L_mer merLen
  have hsplit : (∫ s in (0 : ℝ)..Real.pi, merSpeed A B s) =
      (∫ s in (0 : ℝ)..(Real.pi / 2), merSpeed A B s) +
        (∫ s in (Real.pi / 2)..Real.pi, merSpeed A B s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((merSpeed_continuous A B).intervalIntegrable _ _)
      ((merSpeed_continuous A B).intervalIntegrable _ _)).symm
  have hsym : (∫ s in (Real.pi / 2)..Real.pi, merSpeed A B s) =
      ∫ s in (0 : ℝ)..(Real.pi / 2), merSpeed A B s := by
    have hcomp := intervalIntegral.integral_comp_sub_left (f := merSpeed A B) (a := 0)
      (b := Real.pi / 2) Real.pi
    have heq : (fun s => merSpeed A B (Real.pi - s)) = merSpeed A B := by
      ext s; unfold merSpeed; rw [Real.cos_pi_sub, Real.sin_pi_sub]; ring_nf
    rw [heq] at hcomp
    have hsub : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [hsub, sub_zero] at hcomp
    exact hcomp.symm
  linarith

private lemma L_mer_gt_pi_A {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    Real.pi * A < L_mer A B := by
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.pi_pos continuousOn_const (merSpeed_continuous A B).continuousOn
    (fun s _ => merSpeed_ge_A hA hAB.le s)
    ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by
      unfold merSpeed
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [Real.sqrt_sq (lt_trans hA hAB).le, hAB]⟩
  simpa [L_mer, merLen] using h

private lemma L_mer_strictMono_B {A B₁ B₂ : ℝ} (_hA : 0 < A) (hB1 : 0 < B₁) (h12 : B₁ < B₂) :
    L_mer A B₁ < L_mer A B₂ := by
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.pi_pos (merSpeed_continuous A B₁).continuousOn (merSpeed_continuous A B₂).continuousOn
    (fun s _ => Real.sqrt_le_sqrt (by
      have hB2 : B₁ ^ 2 ≤ B₂ ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hB2 (sq_nonneg (Real.sin s))
      linarith))
    ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by
      unfold merSpeed
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [Real.sqrt_sq hB1.le, Real.sqrt_sq (lt_trans hB1 h12).le, h12]⟩

private lemma norm_northPole (n : ℕ) :
    ‖EuclideanSpace.single (Fin.last n) (1 : ℝ)‖ = 1 := by
  simp

private lemma norm_southPole (n : ℕ) :
    ‖EuclideanSpace.single (Fin.last n) (-1 : ℝ)‖ = 1 := by
  simp

private lemma norm_eqPoint (n : ℕ) (hn : 0 < n) :
    ‖EuclideanSpace.single (⟨0, Nat.lt_succ_of_lt hn⟩ : Fin (n + 1)) (1 : ℝ)‖ = 1 := by
  simp

private noncomputable def northPole (n : ℕ) : UnitSphere n :=
  ⟨EuclideanSpace.single (Fin.last n) 1, norm_northPole n⟩

private noncomputable def southPole (n : ℕ) : UnitSphere n :=
  ⟨EuclideanSpace.single (Fin.last n) (-1), norm_southPole n⟩

private noncomputable def eqPoint (n : ℕ) (hn : 0 < n) : UnitSphere n :=
  ⟨EuclideanSpace.single ⟨0, Nat.lt_succ_of_lt hn⟩ 1, norm_eqPoint n hn⟩

private lemma segLength_ellipsoid {n : ℕ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (s : C1Seg n) :
    segLength (ellipsoidMetric n hA hB) s =
      ∫ t in (0 : ℝ)..1,
        Real.sqrt (A ^ 2 * wNormSq (deriv s.γ t) + B ^ 2 * (zCoord (deriv s.γ t)) ^ 2) := by
  unfold segLength
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  set x : UnitSphere n := ⟨s.γ t, s.hSphere t ht⟩
  set u : TangentVec x := ⟨deriv s.γ t, s.deriv_isTangent ht⟩
  rw [evalExt_eq_eval (ellipsoidMetric n hA hB) x u u]
  change Real.sqrt ⟪diagCLM n A B u.1, diagCLM n A B u.1⟫ = _
  rw [inner_diagCLM, ← wNormSq_eq_wInner]
  congr 1; ring

private lemma meridianSeg_smooth {n : ℕ} (ω : Euc (n + 1)) (u₀ u₁ : ℝ) :
    ∃ V : Set ℝ, IsOpen V ∧ Set.Icc (0 : ℝ) 1 ⊆ V ∧
      ContDiffOn ℝ 1 (fun t => Real.sin (u₀ + t * (u₁ - u₀)) • ω +
        Real.cos (u₀ + t * (u₁ - u₀)) • (northPole n).1) V :=
  ⟨Set.univ, isOpen_univ, Set.subset_univ _, by fun_prop⟩

private lemma meridianSeg_sphere {n : ℕ} (ω : Euc (n + 1)) (hω : ‖ω‖ = 1)
    (hωz : zCoord ω = 0) (u₀ u₁ : ℝ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖Real.sin (u₀ + t * (u₁ - u₀)) • ω +
        Real.cos (u₀ + t * (u₁ - u₀)) • (northPole n).1‖ = 1 := by
  intro t _
  have hperp : ⟪ω, (northPole n).1⟫ = 0 := by
    change ⟪ω, EuclideanSpace.single (Fin.last n) (1 : ℝ)⟫ = 0
    rw [EuclideanSpace.inner_single_right]
    simpa [zCoord] using hωz
  have hsq : ‖Real.sin (u₀ + t * (u₁ - u₀)) • ω +
      Real.cos (u₀ + t * (u₁ - u₀)) • (northPole n).1‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, hω, (northPole n).2, inner_smul_left,
      inner_smul_right, hperp]
    simp only [mul_one, mul_zero, Real.norm_eq_abs, sq_abs]
    linarith [Real.sin_sq_add_cos_sq (u₀ + t * (u₁ - u₀))]
  nlinarith [norm_nonneg (Real.sin (u₀ + t * (u₁ - u₀)) • ω +
    Real.cos (u₀ + t * (u₁ - u₀)) • (northPole n).1)]

private noncomputable def meridianSeg {n : ℕ} (ω : Euc (n + 1)) (hω : ‖ω‖ = 1)
    (hωz : zCoord ω = 0) (u₀ u₁ : ℝ) : C1Seg n where
  γ := fun t => Real.sin (u₀ + t * (u₁ - u₀)) • ω +
    Real.cos (u₀ + t * (u₁ - u₀)) • (northPole n).1
  hSmooth := meridianSeg_smooth ω u₀ u₁
  hSphere := meridianSeg_sphere ω hω hωz u₀ u₁

private lemma segLength_meridianSeg {n : ℕ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ω : Euc (n + 1)) (hω : ‖ω‖ = 1) (hωz : zCoord ω = 0) {u₀ u₁ : ℝ} (hu : u₀ ≤ u₁) :
    segLength (ellipsoidMetric n hA hB) (meridianSeg ω hω hωz u₀ u₁) =
      ∫ s in u₀..u₁, merSpeed A B s := by
  rw [segLength_ellipsoid]
  have hder : ∀ t : ℝ, deriv (meridianSeg ω hω hωz u₀ u₁).γ t =
      ((u₁ - u₀) * Real.cos (u₀ + t * (u₁ - u₀))) • ω +
      (-(u₁ - u₀) * Real.sin (u₀ + t * (u₁ - u₀))) • (northPole n).1 := by
    intro t
    have ha : HasDerivAt (fun τ : ℝ => u₀ + τ * (u₁ - u₀)) (u₁ - u₀) t :=
      ((hasDerivAt_const t u₀).add ((hasDerivAt_id t).mul_const (u₁ - u₀))).congr_deriv (by ring)
    have h1 := ((Real.hasDerivAt_sin (u₀ + t * (u₁ - u₀))).comp t ha).smul_const ω
    have h2 := ((Real.hasDerivAt_cos (u₀ + t * (u₁ - u₀))).comp t ha).smul_const (northPole n).1
    have h3 : HasDerivAt (meridianSeg ω hω hωz u₀ u₁).γ
        (((u₁ - u₀) * Real.cos (u₀ + t * (u₁ - u₀))) • ω +
          (-(u₁ - u₀) * Real.sin (u₀ + t * (u₁ - u₀))) • (northPole n).1) t :=
      (h1.add h2).congr_deriv (by congr 1 <;> [congr 1; congr 1] <;> ring)
    exact h3.deriv
  have hwω : wNormSq ω = 1 := by
    rw [wNormSq_eq_one_sub hω, hωz]; ring
  have heq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt (A ^ 2 * wNormSq (deriv (meridianSeg ω hω hωz u₀ u₁).γ t) +
        B ^ 2 * (zCoord (deriv (meridianSeg ω hω hωz u₀ u₁).γ t)) ^ 2) =
      (u₁ - u₀) * merSpeed A B (u₀ + t * (u₁ - u₀)) := by
    intro t _
    rw [hder t]
    have hzc : zCoord (((u₁ - u₀) * Real.cos (u₀ + t * (u₁ - u₀))) • ω +
        (-(u₁ - u₀) * Real.sin (u₀ + t * (u₁ - u₀))) • (northPole n).1) =
        -(u₁ - u₀) * Real.sin (u₀ + t * (u₁ - u₀)) := by
      change ((u₁ - u₀) * Real.cos _) * zCoord ω +
        (-(u₁ - u₀) * Real.sin _) * (EuclideanSpace.single (Fin.last n) (1 : ℝ) (Fin.last n)) = _
      rw [hωz, PiLp.single_apply]; simp
    have hwn : wNormSq (((u₁ - u₀) * Real.cos (u₀ + t * (u₁ - u₀))) • ω +
        (-(u₁ - u₀) * Real.sin (u₀ + t * (u₁ - u₀))) • (northPole n).1) =
        ((u₁ - u₀) * Real.cos (u₀ + t * (u₁ - u₀))) ^ 2 := by
      unfold wNormSq
      have hterm : ∀ i : Fin n,
          ((((u₁ - u₀) * Real.cos (u₀ + t * (u₁ - u₀))) • ω +
            (-(u₁ - u₀) * Real.sin (u₀ + t * (u₁ - u₀))) • (northPole n).1) i.castSucc) ^ 2 =
          ((u₁ - u₀) * Real.cos (u₀ + t * (u₁ - u₀))) ^ 2 * (ω i.castSucc) ^ 2 := by
        intro i
        change (((u₁ - u₀) * Real.cos _) * ω i.castSucc +
          (-(u₁ - u₀) * Real.sin _) *
            (EuclideanSpace.single (Fin.last n) (1 : ℝ) i.castSucc)) ^ 2 = _
        rw [PiLp.single_apply, if_neg (Fin.castSucc_ne_last i)]
        ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, show ∑ i : Fin n, (ω i.castSucc) ^ 2 = wNormSq ω from rfl, hwω,
        mul_one]
    rw [hzc, hwn]
    unfold merSpeed
    have hrad : A ^ 2 * ((u₁ - u₀) * Real.cos (u₀ + t * (u₁ - u₀))) ^ 2 +
        B ^ 2 * (-(u₁ - u₀) * Real.sin (u₀ + t * (u₁ - u₀))) ^ 2 =
        (u₁ - u₀) ^ 2 * (A ^ 2 * Real.cos (u₀ + t * (u₁ - u₀)) ^ 2 +
          B ^ 2 * Real.sin (u₀ + t * (u₁ - u₀)) ^ 2) := by ring
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hu)]
  have hint : (∫ t in (0 : ℝ)..1,
      Real.sqrt (A ^ 2 * wNormSq (deriv (meridianSeg ω hω hωz u₀ u₁).γ t) +
        B ^ 2 * (zCoord (deriv (meridianSeg ω hω hωz u₀ u₁).γ t)) ^ 2)) =
      ∫ t in (0 : ℝ)..1, (u₁ - u₀) * merSpeed A B (u₀ + t * (u₁ - u₀)) :=
    intervalIntegral.integral_congr fun t ht => heq t (by rwa [Set.uIcc_of_le zero_le_one] at ht)
  rw [hint]
  by_cases h0 : u₁ - u₀ = 0
  · have : u₀ = u₁ := by linarith
    subst this; simp
  · rw [intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_mul_right
      (f := fun s => merSpeed A B (u₀ + s)) (a := 0) (b := 1) h0
    rw [zero_mul, one_mul, smul_eq_mul] at hsub
    have hshift := intervalIntegral.integral_comp_add_left (f := merSpeed A B)
      (a := 0) (b := u₁ - u₀) u₀
    rw [add_zero, add_sub_cancel] at hshift
    rw [hsub, hshift]
    field_simp [h0]

private lemma meridian_symm_len {n : ℕ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ω : Euc (n + 1)) (hω : ‖ω‖ = 1) (hωz : zCoord ω = 0) {u₀ u₁ : ℝ} (hu : u₁ ≤ u₀) :
    segLength (ellipsoidMetric n hA hB) (meridianSeg ω hω hωz u₀ u₁) =
      ∫ s in u₁..u₀, merSpeed A B s := by
  have hrev : ∀ t : ℝ, (meridianSeg ω hω hωz u₀ u₁).γ t =
      (meridianSeg ω hω hωz u₁ u₀).γ (1 - t) := by
    intro t
    change Real.sin (u₀ + t * (u₁ - u₀)) • ω + _ = Real.sin (u₁ + (1 - t) * (u₀ - u₁)) • ω + _
    have : u₀ + t * (u₁ - u₀) = u₁ + (1 - t) * (u₀ - u₁) := by ring
    rw [this]
  have hder : ∀ t : ℝ, deriv (meridianSeg ω hω hωz u₀ u₁).γ t =
      -deriv (meridianSeg ω hω hωz u₁ u₀).γ (1 - t) := by
    intro t
    have hfun : (meridianSeg ω hω hωz u₀ u₁).γ =
        fun τ => (meridianSeg ω hω hωz u₁ u₀).γ (1 - τ) := funext hrev
    rw [hfun]
    rcases (meridianSeg ω hω hωz u₁ u₀).hSmooth with ⟨V, hV, hsub, hC⟩
    have hD : DifferentiableAt ℝ (meridianSeg ω hω hωz u₁ u₀).γ (1 - t) := by
      have : ContDiff ℝ 1 (meridianSeg ω hω hωz u₁ u₀).γ := by
        unfold meridianSeg; dsimp; fun_prop
      exact (this.differentiable one_ne_zero).differentiableAt
    have hc : HasDerivAt (fun τ : ℝ => 1 - τ) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hcomp : HasDerivAt (fun τ : ℝ => (meridianSeg ω hω hωz u₁ u₀).γ (1 - τ))
        (-deriv (meridianSeg ω hω hωz u₁ u₀).γ (1 - t)) t :=
      (HasDerivAt.scomp t hD.hasDerivAt hc).congr_deriv (by simp)
    exact hcomp.deriv
  rw [← segLength_meridianSeg hA hB ω hω hωz hu, segLength_ellipsoid, segLength_ellipsoid]
  have h1 : (∫ t in (0 : ℝ)..1,
      Real.sqrt (A ^ 2 * wNormSq (deriv (meridianSeg ω hω hωz u₀ u₁).γ t) +
        B ^ 2 * (zCoord (deriv (meridianSeg ω hω hωz u₀ u₁).γ t)) ^ 2)) =
      ∫ t in (0 : ℝ)..1,
        Real.sqrt (A ^ 2 * wNormSq (deriv (meridianSeg ω hω hωz u₁ u₀).γ (1 - t)) +
          B ^ 2 * (zCoord (deriv (meridianSeg ω hω hωz u₁ u₀).γ (1 - t))) ^ 2) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hder t]
    have hwn : wNormSq (-deriv (meridianSeg ω hω hωz u₁ u₀).γ (1 - t)) =
        wNormSq (deriv (meridianSeg ω hω hωz u₁ u₀).γ (1 - t)) := by
      unfold wNormSq; refine Finset.sum_congr rfl fun i _ => ?_; simp
    have hzc : (zCoord (-deriv (meridianSeg ω hω hωz u₁ u₀).γ (1 - t))) ^ 2 =
        (zCoord (deriv (meridianSeg ω hω hωz u₁ u₀).γ (1 - t))) ^ 2 := by
      unfold zCoord; simp
    rw [hwn, hzc]
  rw [h1]
  simpa using intervalIntegral.integral_comp_sub_left
    (f := fun τ => Real.sqrt (A ^ 2 * wNormSq (deriv (meridianSeg ω hω hωz u₁ u₀).γ τ) +
      B ^ 2 * (zCoord (deriv (meridianSeg ω hω hωz u₁ u₀).γ τ)) ^ 2)) (a := 0) (b := 1) 1

private lemma exists_polar_decomp {n : ℕ} (hn : 0 < n) (p : UnitSphere n) :
    ∃ (ω : Euc (n + 1)) (u : ℝ), ‖ω‖ = 1 ∧ zCoord ω = 0 ∧ u ∈ Set.Icc 0 Real.pi ∧
      p.1 = Real.sin u • ω + Real.cos u • (northPole n).1 := by
  let u := Real.arccos (zCoord p.1)
  have hu : u ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcos : Real.cos u = zCoord p.1 :=
    Real.cos_arccos (zCoord_mem_Icc p.2).1 (zCoord_mem_Icc p.2).2
  have hsin_sq : (Real.sin u) ^ 2 = wNormSq p.1 := by
    rw [wNormSq_eq_one_sub p.2, ← hcos]
    linarith [Real.sin_sq_add_cos_sq u]
  have hsin_nn : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2
  by_cases hs : Real.sin u = 0
  · refine ⟨(eqPoint n hn).1, u, (eqPoint n hn).2, ?_, hu, ?_⟩
    · change EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) (Fin.last n) = 0
      rw [PiLp.single_apply, if_neg]
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    · rw [hs, zero_smul, zero_add]
      have hw0 : wNormSq p.1 = 0 := by rw [← hsin_sq, hs]; ring
      ext k
      by_cases hk : k = Fin.last n
      · subst hk
        change p.1 (Fin.last n) = Real.cos u * EuclideanSpace.single (Fin.last n) 1 (Fin.last n)
        rw [PiLp.single_apply, if_pos rfl, mul_one, hcos]; rfl
      · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hk
        have hi0 : (p.1 i.castSucc) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (p.1 j.castSucc))).mp hw0 i
            (Finset.mem_univ i)
        change p.1 i.castSucc = Real.cos u * EuclideanSpace.single (Fin.last n) 1 i.castSucc
        rw [PiLp.single_apply, if_neg (Fin.castSucc_ne_last i), mul_zero]
        exact sq_eq_zero_iff.mp hi0
  · let w : Euc (n + 1) := p.1 - zCoord p.1 • (northPole n).1
    let ω : Euc (n + 1) := (Real.sin u)⁻¹ • w
    have hwz : zCoord w = 0 := by
      change p.1 (Fin.last n) - zCoord p.1 * EuclideanSpace.single (Fin.last n) 1 (Fin.last n) = 0
      rw [PiLp.single_apply, if_pos rfl, mul_one]; unfold zCoord; ring
    have hw_norm : ‖w‖ ^ 2 = (Real.sin u) ^ 2 := by
      rw [norm_sq_split, hwz, zero_pow two_ne_zero, add_zero, hsin_sq]
      unfold wNormSq
      refine Finset.sum_congr rfl fun i _ => ?_
      change (p.1 i.castSucc - zCoord p.1 *
        EuclideanSpace.single (Fin.last n) 1 i.castSucc) ^ 2 = _
      rw [PiLp.single_apply, if_neg (Fin.castSucc_ne_last i)]; ring
    have hω_norm : ‖ω‖ = 1 := by
      have hpos : 0 < Real.sin u := lt_of_le_of_ne hsin_nn (Ne.symm hs)
      have hnw : ‖w‖ = Real.sin u := by nlinarith [norm_nonneg w]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), hnw, inv_mul_cancel₀ hs]
    refine ⟨ω, u, hω_norm, ?_, hu, ?_⟩
    · change (Real.sin u)⁻¹ * zCoord w = 0
      rw [hwz, mul_zero]
    · simp only [ω, w, smul_smul, mul_inv_cancel₀ hs, one_smul, hcos, sub_add_cancel]

private lemma southPole_eq_neg_northPole (n : ℕ) (ω : Euc (n + 1)) :
    Real.sin Real.pi • ω + Real.cos Real.pi • (northPole n).1 = (southPole n).1 := by
  rw [Real.sin_pi, Real.cos_pi, zero_smul, zero_add]
  ext k
  by_cases hk : k = Fin.last n
  · subst hk
    change (-1 : ℝ) * (EuclideanSpace.single (Fin.last n) (1 : ℝ)).ofLp (Fin.last n) =
      (EuclideanSpace.single (Fin.last n) (-1 : ℝ)).ofLp (Fin.last n)
    simp
  · change (-1 : ℝ) * (EuclideanSpace.single (Fin.last n) (1 : ℝ)).ofLp k =
      (EuclideanSpace.single (Fin.last n) (-1 : ℝ)).ofLp k
    simp [hk]

private lemma riemDist_north_le {n : ℕ} (hn : 0 < n) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (p : UnitSphere n) :
    riemDist (ellipsoidMetric n hA hB) (northPole n) p ≤
      merLen A B (Real.arccos (zCoord p.1)) := by
  obtain ⟨ω, u, hω, hωz, hu, hp⟩ := exists_polar_decomp hn p
  have hu_eq : u = Real.arccos (zCoord p.1) := by
    have hzc : zCoord p.1 = Real.cos u := by
      rw [hp]
      change Real.sin u * zCoord ω +
        Real.cos u * (EuclideanSpace.single (Fin.last n) (1 : ℝ)).ofLp (Fin.last n) = _
      rw [hωz, PiLp.single_apply, if_pos rfl]; ring
    rw [hzc, Real.arccos_cos hu.1 hu.2]
  let s := meridianSeg ω hω hωz 0 u
  have h0 : s.γ 0 = (northPole n).1 := by simp [s, meridianSeg]
  have h1 : s.γ 1 = p.1 := by simp [s, meridianSeg, hp]
  have hle := riemDist_le_pathLength (ellipsoidMetric n hA hB)
    (C1Path.cons s h0 h1 (C1Path.refl p))
  simp only [pathLength, add_zero, s] at hle
  rw [segLength_meridianSeg hA hB ω hω hωz hu.1] at hle
  rwa [← hu_eq]

private lemma riemDist_le_L_mer {n : ℕ} (hn : 0 < n) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (p q : UnitSphere n) :
    riemDist (ellipsoidMetric n hA hB) p q ≤ L_mer A B := by
  obtain ⟨ω₁, u₁, hω₁, hωz₁, hu₁, hp⟩ := exists_polar_decomp hn p
  obtain ⟨ω₂, u₂, hω₂, hωz₂, hu₂, hq⟩ := exists_polar_decomp hn q
  let s₁N := meridianSeg ω₁ hω₁ hωz₁ u₁ 0
  let s₂N := meridianSeg ω₂ hω₂ hωz₂ 0 u₂
  let PN : C1Path n p q :=
    C1Path.cons (q := northPole n) s₁N (by simp [s₁N, meridianSeg, hp]) (by simp [s₁N, meridianSeg])
      (C1Path.cons (q := q) s₂N (by simp [s₂N, meridianSeg]) (by simp [s₂N, meridianSeg, hq])
        (C1Path.refl q))
  have hPN : pathLength (ellipsoidMetric n hA hB) PN = merLen A B u₁ + merLen A B u₂ := by
    simp only [PN, pathLength, add_zero, s₁N, s₂N]
    rw [meridian_symm_len hA hB ω₁ hω₁ hωz₁ hu₁.1, segLength_meridianSeg hA hB ω₂ hω₂ hωz₂ hu₂.1]
    rfl
  let s₁S := meridianSeg ω₁ hω₁ hωz₁ u₁ Real.pi
  let s₂S := meridianSeg ω₂ hω₂ hωz₂ Real.pi u₂
  have hSP1 : s₁S.γ 1 = (southPole n).1 := by
    change Real.sin (u₁ + 1 * (Real.pi - u₁)) • ω₁ +
      Real.cos (u₁ + 1 * (Real.pi - u₁)) • (northPole n).1 = (southPole n).1
    rw [show u₁ + 1 * (Real.pi - u₁) = Real.pi by ring]
    exact southPole_eq_neg_northPole n ω₁
  have hSP2 : s₂S.γ 0 = (southPole n).1 := by
    change Real.sin (Real.pi + 0 * (u₂ - Real.pi)) • ω₂ +
      Real.cos (Real.pi + 0 * (u₂ - Real.pi)) • (northPole n).1 = (southPole n).1
    rw [show Real.pi + 0 * (u₂ - Real.pi) = Real.pi by ring]
    exact southPole_eq_neg_northPole n ω₂
  let PS : C1Path n p q :=
    C1Path.cons (q := southPole n) s₁S (by simp [s₁S, meridianSeg, hp]) hSP1
      (C1Path.cons (q := q) s₂S hSP2 (by simp [s₂S, meridianSeg, hq]) (C1Path.refl q))
  have hPS : pathLength (ellipsoidMetric n hA hB) PS =
      (L_mer A B - merLen A B u₁) + (L_mer A B - merLen A B u₂) := by
    simp only [PS, pathLength, add_zero, s₁S, s₂S]
    rw [segLength_meridianSeg hA hB ω₁ hω₁ hωz₁ hu₁.2, meridian_symm_len hA hB ω₂ hω₂ hωz₂ hu₂.2]
    have hsplit1 : merLen A B u₁ + (∫ s in u₁..Real.pi, merSpeed A B s) = L_mer A B :=
      intervalIntegral.integral_add_adjacent_intervals
        ((merSpeed_continuous A B).intervalIntegrable _ _)
        ((merSpeed_continuous A B).intervalIntegrable _ _)
    have hsplit2 : merLen A B u₂ + (∫ s in u₂..Real.pi, merSpeed A B s) = L_mer A B :=
      intervalIntegral.integral_add_adjacent_intervals
        ((merSpeed_continuous A B).intervalIntegrable _ _)
        ((merSpeed_continuous A B).intervalIntegrable _ _)
    linarith
  have hle1 := riemDist_le_pathLength (ellipsoidMetric n hA hB) PN
  have hle2 := riemDist_le_pathLength (ellipsoidMetric n hA hB) PS
  rw [hPN] at hle1
  rw [hPS] at hle2
  linarith

/-! #### Lower bound `L_mer A B ≤ riemDist (northPole n) (southPole n)` -/

private noncomputable def hClamp (A B c s : ℝ) : ℝ :=
  Real.sqrt (B ^ 2 + A ^ 2 * min (s ^ 2) (c ^ 2) / (1 - min (s ^ 2) (c ^ 2)))

private noncomputable def PhiClamp (A B c z : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..z, hClamp A B c s

private lemma hClamp_continuous (A B : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Continuous (hClamp A B c) := by
  unfold hClamp
  refine Continuous.sqrt ?_
  refine continuous_const.add ?_
  have hmin : Continuous (fun s : ℝ => min (s ^ 2) (c ^ 2)) :=
    (continuous_pow 2).min continuous_const
  exact (continuous_const.mul hmin).div (continuous_const.sub hmin) fun s => by
    have : min (s ^ 2) (c ^ 2) ≤ c ^ 2 := min_le_right _ _
    nlinarith

private lemma segLength_ge_PhiClamp_diff {n : ℕ} {A B c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hc0 : 0 < c) (hc1 : c < 1) (s : C1Seg n) :
    PhiClamp A B c (zCoord (s.γ 0)) - PhiClamp A B c (zCoord (s.γ 1)) ≤
      segLength (ellipsoidMetric n hA hB) s := by
  rw [segLength_ellipsoid]
  rcases s.hSmooth with ⟨V, hV, hsub, hC⟩
  have hCont_h := hClamp_continuous A B hc0 hc1
  have hcomp_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun τ => PhiClamp A B c (zCoord (s.γ τ)))
        (hClamp A B c (zCoord (s.γ t)) * zCoord (deriv s.γ t)) t := by
    intro t ht
    have hPhi : HasDerivAt (PhiClamp A B c) (hClamp A B c (zCoord (s.γ t))) (zCoord (s.γ t)) :=
      intervalIntegral.integral_hasDerivAt_right (hCont_h.intervalIntegrable 0 _)
        (hCont_h.stronglyMeasurableAtFilter _ _) hCont_h.continuousAt
    have hDiffγ : DifferentiableAt ℝ s.γ t :=
      (hC.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds (hsub ht))
    have hzD : HasDerivAt (fun τ => zCoord (s.γ τ)) (zCoord (deriv s.γ t)) t := by
      let pz : Euc (n + 1) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (Fin.last n)).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).toContinuousLinearMap
      exact pz.hasFDerivAt.comp_hasDerivAt t hDiffγ.hasDerivAt
    exact hPhi.comp t hzD
  have hCont_der : ContinuousOn (fun t => deriv s.γ t) (Set.Icc (0 : ℝ) 1) := by
    have hcd : ContinuousOn (deriv s.γ) V := hC.continuousOn_deriv_of_isOpen hV le_rfl
    exact hcd.mono hsub
  have hCont_g : ContinuousOn
      (fun t => hClamp A B c (zCoord (s.γ t)) * zCoord (deriv s.γ t)) (Set.Icc (0 : ℝ) 1) := by
    have hγc : ContinuousOn s.γ (Set.Icc (0 : ℝ) 1) := hC.continuousOn.mono hsub
    exact (hCont_h.comp_continuousOn ((contDiff_zCoord n).continuous.comp_continuousOn hγc)).mul
      ((contDiff_zCoord n).continuous.comp_continuousOn hCont_der)
  have hftc : (∫ t in (0 : ℝ)..1,
      hClamp A B c (zCoord (s.γ t)) * zCoord (deriv s.γ t)) =
      PhiClamp A B c (zCoord (s.γ 1)) - PhiClamp A B c (zCoord (s.γ 0)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hcomp_deriv t (by rwa [Set.uIcc_of_le zero_le_one] at ht))
      (hCont_g.intervalIntegrable_of_Icc zero_le_one)
  have hCont_rhs : ContinuousOn
      (fun t => Real.sqrt (A ^ 2 * wNormSq (deriv s.γ t) + B ^ 2 * (zCoord (deriv s.γ t)) ^ 2))
      (Set.Icc (0 : ℝ) 1) :=
    ContinuousOn.sqrt
      ((continuousOn_const.mul ((contDiff_wNormSq n).continuous.comp_continuousOn hCont_der)).add
        (continuousOn_const.mul
          (((contDiff_zCoord n).continuous.comp_continuousOn hCont_der).pow 2)))
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      -(hClamp A B c (zCoord (s.γ t)) * zCoord (deriv s.γ t)) ≤
        Real.sqrt (A ^ 2 * wNormSq (deriv s.γ t) + B ^ 2 * (zCoord (deriv s.γ t)) ^ 2) := by
    intro t ht
    have htan := wInner_tangent (s.deriv_isTangent ht)
    have hcs := wInner_sq_le (s.γ t) (deriv s.γ t)
    have hw := wNormSq_eq_one_sub (s.hSphere t ht)
    rw [htan, hw, neg_sq, mul_pow] at hcs
    set z := zCoord (s.γ t)
    set zp := zCoord (deriv s.γ t)
    by_cases hz1 : 1 - z ^ 2 = 0
    · rw [hz1, zero_mul] at hcs
      have hzsq : z ^ 2 = 1 := by linarith
      rw [hzsq, one_mul] at hcs
      have hzp0 : zp = 0 := sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
      rw [hzp0, mul_zero, neg_zero]
      exact Real.sqrt_nonneg _
    · have h1mz : 0 < 1 - z ^ 2 := by
        have := wNormSq_nonneg (s.γ t); rw [hw] at this
        exact lt_of_le_of_ne this (Ne.symm hz1)
      have hwn_ge : z ^ 2 * zp ^ 2 / (1 - z ^ 2) ≤ wNormSq (deriv s.γ t) := by
        rw [div_le_iff₀ h1mz]; linarith
      have hm_le : min (z ^ 2) (c ^ 2) / (1 - min (z ^ 2) (c ^ 2)) ≤ z ^ 2 / (1 - z ^ 2) := by
        have hm1 : min (z ^ 2) (c ^ 2) ≤ z ^ 2 := min_le_left _ _
        have hm2 : 0 < 1 - min (z ^ 2) (c ^ 2) := by
          have : min (z ^ 2) (c ^ 2) ≤ c ^ 2 := min_le_right _ _
          nlinarith
        rw [div_le_div_iff₀ hm2 h1mz]
        nlinarith
      have hsq_le : (hClamp A B c z * zp) ^ 2 ≤
          A ^ 2 * wNormSq (deriv s.γ t) + B ^ 2 * zp ^ 2 := by
        have hrad0 : 0 ≤ B ^ 2 + A ^ 2 * min (z ^ 2) (c ^ 2) / (1 - min (z ^ 2) (c ^ 2)) := by
          have : 0 ≤ min (z ^ 2) (c ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
          have : 0 < 1 - min (z ^ 2) (c ^ 2) := by
            have := min_le_right (z ^ 2) (c ^ 2); nlinarith
          positivity
        rw [mul_pow, hClamp, Real.sq_sqrt hrad0]
        calc (B ^ 2 + A ^ 2 * min (z ^ 2) (c ^ 2) / (1 - min (z ^ 2) (c ^ 2))) * zp ^ 2
            = A ^ 2 * (min (z ^ 2) (c ^ 2) / (1 - min (z ^ 2) (c ^ 2))) * zp ^ 2 +
                B ^ 2 * zp ^ 2 := by ring
          _ ≤ A ^ 2 * (z ^ 2 / (1 - z ^ 2)) * zp ^ 2 + B ^ 2 * zp ^ 2 := by
              have hmul1 := mul_le_mul_of_nonneg_left hm_le (sq_nonneg A)
              have hmul2 := mul_le_mul_of_nonneg_right hmul1 (sq_nonneg zp)
              linarith
          _ = A ^ 2 * (z ^ 2 * zp ^ 2 / (1 - z ^ 2)) + B ^ 2 * zp ^ 2 := by ring
          _ ≤ A ^ 2 * wNormSq (deriv s.γ t) + B ^ 2 * zp ^ 2 := by nlinarith [sq_nonneg A]
      have hneg_le : -(hClamp A B c z * zp) ≤ |hClamp A B c z * zp| := neg_le_abs _
      have habs_le : |hClamp A B c z * zp| ≤
          Real.sqrt (A ^ 2 * wNormSq (deriv s.γ t) + B ^ 2 * zp ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq_le
      exact le_trans hneg_le habs_le
  have hmono : (∫ t in (0 : ℝ)..1, -(hClamp A B c (zCoord (s.γ t)) * zCoord (deriv s.γ t))) ≤
      ∫ t in (0 : ℝ)..1,
        Real.sqrt (A ^ 2 * wNormSq (deriv s.γ t) + B ^ 2 * (zCoord (deriv s.γ t)) ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one
      (hCont_g.neg.intervalIntegrable_of_Icc zero_le_one)
      (hCont_rhs.intervalIntegrable_of_Icc zero_le_one) hpt
  rw [intervalIntegral.integral_neg, hftc] at hmono
  linarith

private lemma pathLength_ge_PhiClamp_diff {n : ℕ} {A B c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hc0 : 0 < c) (hc1 : c < 1)
    {p q : UnitSphere n} (P : C1Path n p q) :
    PhiClamp A B c (zCoord p.1) - PhiClamp A B c (zCoord q.1) ≤
      pathLength (ellipsoidMetric n hA hB) P := by
  induction P with
  | refl _ => simp [pathLength]
  | cons s h0 h1 rest ih =>
    have hs := segLength_ge_PhiClamp_diff hA hB hc0 hc1 s
    rw [h0, h1] at hs
    simp only [pathLength]
    linarith

private lemma L_mer_le_riemDist_NS {n : ℕ} (hn : 0 < n) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    L_mer A B ≤ riemDist (ellipsoidMetric n hA hB) (northPole n) (southPole n) := by
  have hne : {L : ℝ | ∃ P : C1Path n (northPole n) (southPole n),
      pathLength (ellipsoidMetric n hA hB) P = L}.Nonempty := by
    let s := meridianSeg (eqPoint n hn).1 (eqPoint n hn).2
      (by
        change EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) (Fin.last n) = 0
        rw [PiLp.single_apply, if_neg]
        intro h; have := congrArg Fin.val h; dsimp at this; omega) 0 Real.pi
    refine ⟨_, C1Path.cons s (by simp [s, meridianSeg]) ?_ (C1Path.refl _), rfl⟩
    change Real.sin (0 + 1 * (Real.pi - 0)) • (eqPoint n hn).1 +
      Real.cos (0 + 1 * (Real.pi - 0)) • (northPole n).1 = (southPole n).1
    rw [show (0 : ℝ) + 1 * (Real.pi - 0) = Real.pi by ring]
    exact southPole_eq_neg_northPole n (eqPoint n hn).1
  refine le_csInf hne ?_
  rintro L ⟨P, rfl⟩
  by_contra hlt
  push Not at hlt
  set δ := L_mer A B - pathLength (ellipsoidMetric n hA hB) P
  have hδ : 0 < δ := sub_pos.mpr hlt
  set M := max A B
  have hM : 0 < M := lt_of_lt_of_le hA (le_max_left _ _)
  set ε := min (Real.pi / 4) (δ / (4 * M))
  have hε0 : 0 < ε := lt_min (by positivity) (div_pos hδ (by positivity))
  have hε_le : ε ≤ Real.pi / 4 := min_le_left _ _
  have hε_bound : 2 * M * ε < δ := by
    have hle : ε ≤ δ / (4 * M) := min_le_right _ _
    have h1 : ε * (4 * M) ≤ δ := (le_div_iff₀ (show (0 : ℝ) < 4 * M by positivity)).mp hle
    nlinarith
  set c := Real.cos ε
  have hc0 : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc1 : c < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hε0
    simpa using this
  have hpath := pathLength_ge_PhiClamp_diff hA hB hc0 hc1 P
  have hzN : zCoord (northPole n).1 = 1 := by
    change (EuclideanSpace.single (Fin.last n) (1 : ℝ)).ofLp (Fin.last n) = 1
    simp
  have hzS : zCoord (southPole n).1 = -1 := by
    change (EuclideanSpace.single (Fin.last n) (-1 : ℝ)).ofLp (Fin.last n) = -1
    simp
  rw [hzN, hzS] at hpath
  have hCont_h := hClamp_continuous A B hc0 hc1
  have hPhi_eq : PhiClamp A B c 1 - PhiClamp A B c (-1) = ∫ s in (-1 : ℝ)..1, hClamp A B c s := by
    unfold PhiClamp
    rw [intervalIntegral.integral_symm (-1) 0, sub_neg_eq_add, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hCont_h.intervalIntegrable _ _) (hCont_h.intervalIntegrable _ _)
  have hge_sub : (∫ s in (-c)..c, hClamp A B c s) ≤ ∫ s in (-1 : ℝ)..1, hClamp A B c s := by
    have h1 : (∫ s in (-1 : ℝ)..1, hClamp A B c s) =
        (∫ s in (-1 : ℝ)..(-c), hClamp A B c s) + (∫ s in (-c)..c, hClamp A B c s) +
          (∫ s in c..1, hClamp A B c s) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hCont_h.intervalIntegrable _ _) (hCont_h.intervalIntegrable _ _)]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hCont_h.intervalIntegrable _ _) (hCont_h.intervalIntegrable _ _)).symm
    have hnn1 : 0 ≤ ∫ s in (-1 : ℝ)..(-c), hClamp A B c s :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => Real.sqrt_nonneg _
    have hnn2 : 0 ≤ ∫ s in c..1, hClamp A B c s :=
      intervalIntegral.integral_nonneg hc1.le fun _ _ => Real.sqrt_nonneg _
    linarith
  have hcov : (∫ s in (-c)..c, hClamp A B c s) = ∫ u in ε..(Real.pi - ε), merSpeed A B u := by
    have hsub := intervalIntegral.integral_comp_mul_deriv
      (a := ε) (b := Real.pi - ε) (f := Real.cos) (f' := fun u => -Real.sin u)
      (g := hClamp A B c)
      (fun u _ => Real.hasDerivAt_cos u)
      (Real.continuous_sin.neg.continuousOn)
      hCont_h
    rw [Real.cos_pi_sub, intervalIntegral.integral_symm (-Real.cos ε) (Real.cos ε)] at hsub
    have hneg : ∫ s in (-c)..c, hClamp A B c s =
        ∫ u in ε..(Real.pi - ε), Real.sin u * hClamp A B c (Real.cos u) := by
      have h1 : ∫ s in (-c)..c, hClamp A B c s =
          -(∫ u in ε..(Real.pi - ε), (hClamp A B c ∘ Real.cos) u * -Real.sin u) := by
        change ∫ s in (-Real.cos ε)..(Real.cos ε), hClamp A B c s = _
        linarith
      rw [h1, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [Function.comp_apply]; ring
    rw [hneg]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hu
    have hsin_pos : 0 < Real.sin u :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2])
    have hcos_le : (Real.cos u) ^ 2 ≤ c ^ 2 := by
      have habs : |Real.cos u| ≤ c := by
        rw [abs_le]
        constructor
        · have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hu.1])
            (by linarith [Real.pi_pos]) hu.2
          rwa [Real.cos_pi_sub] at this
        · exact Real.cos_le_cos_of_nonneg_of_le_pi hε0.le (by linarith [hu.2]) hu.1
      rw [← sq_abs (Real.cos u)]
      nlinarith [abs_nonneg (Real.cos u)]
    unfold hClamp merSpeed
    rw [min_eq_left hcos_le]
    have h1mc : 1 - (Real.cos u) ^ 2 = (Real.sin u) ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
    rw [h1mc]
    have hne : Real.sin u ≠ 0 := hsin_pos.ne'
    calc Real.sin u * Real.sqrt (B ^ 2 + A ^ 2 * (Real.cos u) ^ 2 / (Real.sin u) ^ 2)
        = Real.sqrt ((Real.sin u) ^ 2) *
            Real.sqrt (B ^ 2 + A ^ 2 * (Real.cos u) ^ 2 / (Real.sin u) ^ 2) := by
          rw [Real.sqrt_sq hsin_pos.le]
      _ = Real.sqrt ((Real.sin u) ^ 2 * (B ^ 2 + A ^ 2 * (Real.cos u) ^ 2 / (Real.sin u) ^ 2)) := by
          rw [← Real.sqrt_mul (sq_nonneg _)]
      _ = Real.sqrt (A ^ 2 * (Real.cos u) ^ 2 + B ^ 2 * (Real.sin u) ^ 2) := by
          congr 1; field_simp [hne]; ring
  have htail : L_mer A B - (∫ u in ε..(Real.pi - ε), merSpeed A B u) ≤ 2 * M * ε := by
    have hsp : L_mer A B = (∫ u in (0 : ℝ)..ε, merSpeed A B u) +
        (∫ u in ε..(Real.pi - ε), merSpeed A B u) +
        (∫ u in (Real.pi - ε)..Real.pi, merSpeed A B u) := by
      unfold L_mer merLen
      rw [intervalIntegral.integral_add_adjacent_intervals
        ((merSpeed_continuous A B).intervalIntegrable _ _)
        ((merSpeed_continuous A B).intervalIntegrable _ _)]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((merSpeed_continuous A B).intervalIntegrable _ _)
        ((merSpeed_continuous A B).intervalIntegrable _ _)).symm
    have hms_le : ∀ u : ℝ, merSpeed A B u ≤ M := fun u => by
      unfold merSpeed
      have h1 : A ^ 2 * (Real.cos u) ^ 2 + B ^ 2 * (Real.sin u) ^ 2 ≤ M ^ 2 := by
        have hc := Real.cos_sq_add_sin_sq u
        have hAM : A ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [le_max_left A B]) (le_max_left A B)
        have hBM : B ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [le_max_right A B]) (le_max_right A B)
        nlinarith [sq_nonneg (Real.cos u), sq_nonneg (Real.sin u)]
      calc Real.sqrt _ ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt h1
        _ = M := Real.sqrt_sq hM.le
    have h1 : (∫ u in (0 : ℝ)..ε, merSpeed A B u) ≤ M * ε := by
      calc _ ≤ ∫ _ in (0 : ℝ)..ε, M :=
          intervalIntegral.integral_mono_on hε0.le
            ((merSpeed_continuous A B).intervalIntegrable _ _) intervalIntegrable_const
            (fun u _ => hms_le u)
        _ = M * ε := by simp [mul_comm]
    have h2 : (∫ u in (Real.pi - ε)..Real.pi, merSpeed A B u) ≤ M * ε := by
      calc _ ≤ ∫ _ in (Real.pi - ε)..Real.pi, M :=
          intervalIntegral.integral_mono_on (by linarith)
            ((merSpeed_continuous A B).intervalIntegrable _ _) intervalIntegrable_const
            (fun u _ => hms_le u)
        _ = M * ε := by simp [mul_comm]
    linarith
  linarith

private lemma riemDiam_ellipsoid {n : ℕ} (hn : 0 < n) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    riemDiam (ellipsoidMetric n hA hB) = L_mer A B := by
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨(northPole n, southPole n), rfl⟩⟩ ?_
    rintro _ ⟨⟨p, q⟩, rfl⟩
    exact riemDist_le_L_mer hn hA hB p q
  · exact le_trans (L_mer_le_riemDist_NS hn hA hB)
      (le_csSup ⟨L_mer A B, by rintro _ ⟨⟨p, q⟩, rfl⟩; exact riemDist_le_L_mer hn hA hB p q⟩
        ⟨(northPole n, southPole n), rfl⟩)

private lemma maxDistFrom_north_ellipsoid {n : ℕ} (hn : 0 < n) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) :
    maxDistFrom (ellipsoidMetric n hA hB) (northPole n) = L_mer A B := by
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨southPole n, rfl⟩⟩ ?_
    rintro _ ⟨q, rfl⟩
    exact riemDist_le_L_mer hn hA hB (northPole n) q
  · exact le_trans (L_mer_le_riemDist_NS hn hA hB)
      (le_csSup ⟨L_mer A B, by rintro _ ⟨q, rfl⟩; exact riemDist_le_L_mer hn hA hB _ q⟩
        ⟨southPole n, rfl⟩)

/-! #### Equatorial upper bound `maxDistFrom E₀ < L_mer A B` for `A < B` -/

private lemma eqArcSeg_smooth {n : ℕ} (e₀ v₁ : Euc (n + 1)) (α : ℝ) :
    ∃ V : Set ℝ, IsOpen V ∧ Set.Icc (0 : ℝ) 1 ⊆ V ∧
      ContDiffOn ℝ 1 (fun t => Real.cos (α * t) • e₀ + Real.sin (α * t) • v₁) V :=
  ⟨Set.univ, isOpen_univ, Set.subset_univ _, by fun_prop⟩

private lemma eqArcSeg_sphere {n : ℕ} (e₀ v₁ : Euc (n + 1)) (he₀ : ‖e₀‖ = 1) (hv₁ : ‖v₁‖ = 1)
    (hperp : ⟪e₀, v₁⟫ = 0) (α : ℝ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Real.cos (α * t) • e₀ + Real.sin (α * t) • v₁‖ = 1 := by
  intro t _
  have hsq : ‖Real.cos (α * t) • e₀ + Real.sin (α * t) • v₁‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, he₀, hv₁, inner_smul_left,
      inner_smul_right, hperp]
    simp only [mul_one, mul_zero, Real.norm_eq_abs, sq_abs]
    linarith [Real.cos_sq_add_sin_sq (α * t)]
  nlinarith [norm_nonneg (Real.cos (α * t) • e₀ + Real.sin (α * t) • v₁)]

private noncomputable def eqArcSeg {n : ℕ} (e₀ v₁ : Euc (n + 1)) (he₀ : ‖e₀‖ = 1) (hv₁ : ‖v₁‖ = 1)
    (hperp : ⟪e₀, v₁⟫ = 0) (α : ℝ) : C1Seg n where
  γ := fun t => Real.cos (α * t) • e₀ + Real.sin (α * t) • v₁
  hSmooth := eqArcSeg_smooth e₀ v₁ α
  hSphere := eqArcSeg_sphere e₀ v₁ he₀ hv₁ hperp α

private lemma segLength_eqArcSeg {n : ℕ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (e₀ v₁ : Euc (n + 1)) (he₀ : ‖e₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hperp : ⟪e₀, v₁⟫ = 0)
    (hz0 : zCoord e₀ = 0) (hz1 : zCoord v₁ = 0) {α : ℝ} (hα : 0 ≤ α) :
    segLength (ellipsoidMetric n hA hB) (eqArcSeg e₀ v₁ he₀ hv₁ hperp α) = α * A := by
  rw [segLength_ellipsoid]
  have hder : ∀ t : ℝ, deriv (eqArcSeg e₀ v₁ he₀ hv₁ hperp α).γ t =
      (-α * Real.sin (α * t)) • e₀ + (α * Real.cos (α * t)) • v₁ := by
    intro t
    have ha : HasDerivAt (fun τ : ℝ => α * τ) α t :=
      ((hasDerivAt_id t).const_mul α).congr_deriv (by ring)
    have h1 := ((Real.hasDerivAt_cos (α * t)).comp t ha).smul_const e₀
    have h2 := ((Real.hasDerivAt_sin (α * t)).comp t ha).smul_const v₁
    have h3 : HasDerivAt (eqArcSeg e₀ v₁ he₀ hv₁ hperp α).γ
        ((-α * Real.sin (α * t)) • e₀ + (α * Real.cos (α * t)) • v₁) t :=
      (h1.add h2).congr_deriv (by congr 1 <;> [congr 1; congr 1] <;> ring)
    exact h3.deriv
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt (A ^ 2 * wNormSq (deriv (eqArcSeg e₀ v₁ he₀ hv₁ hperp α).γ t) +
        B ^ 2 * (zCoord (deriv (eqArcSeg e₀ v₁ he₀ hv₁ hperp α).γ t)) ^ 2) = α * A := by
    intro t _
    rw [hder t]
    have hzc : zCoord ((-α * Real.sin (α * t)) • e₀ + (α * Real.cos (α * t)) • v₁) = 0 := by
      change (-α * Real.sin (α * t)) * zCoord e₀ + (α * Real.cos (α * t)) * zCoord v₁ = 0
      rw [hz0, hz1]; ring
    have hwn : wNormSq ((-α * Real.sin (α * t)) • e₀ + (α * Real.cos (α * t)) • v₁) = α ^ 2 := by
      have hn := norm_sq_split ((-α * Real.sin (α * t)) • e₀ + (α * Real.cos (α * t)) • v₁)
      rw [hzc, zero_pow two_ne_zero, add_zero] at hn
      rw [← hn, norm_add_sq_real, norm_smul, norm_smul, he₀, hv₁, inner_smul_left,
        inner_smul_right, hperp]
      simp only [mul_one, mul_zero, Real.norm_eq_abs, mul_pow, sq_abs]
      have := Real.sin_sq_add_cos_sq (α * t)
      nlinarith
    rw [hzc, hwn, zero_pow two_ne_zero, mul_zero, add_zero]
    rw [show A ^ 2 * α ^ 2 = (α * A) ^ 2 by ring, Real.sqrt_sq (mul_nonneg hα hA.le)]
  have hint : (∫ t in (0 : ℝ)..1,
      Real.sqrt (A ^ 2 * wNormSq (deriv (eqArcSeg e₀ v₁ he₀ hv₁ hperp α).γ t) +
        B ^ 2 * (zCoord (deriv (eqArcSeg e₀ v₁ he₀ hv₁ hperp α).γ t)) ^ 2)) =
      ∫ _ in (0 : ℝ)..1, α * A :=
    intervalIntegral.integral_congr fun t ht => hpt t (by rwa [Set.uIcc_of_le zero_le_one] at ht)
  rw [hint]; simp

private lemma riemDist_equator_le {n : ℕ} (hn : 2 ≤ n) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ω : Euc (n + 1)) (hω : ‖ω‖ = 1) (hωz : zCoord ω = 0) :
    riemDist (ellipsoidMetric n hA hB) (eqPoint n (by omega)) ⟨ω, hω⟩ ≤ Real.pi * A := by
  set e₀ := (eqPoint n (by omega)).1
  have he₀ : ‖e₀‖ = 1 := (eqPoint n (by omega)).2
  have he₀z : zCoord e₀ = 0 := by
    change EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) (Fin.last n) = 0
    rw [PiLp.single_apply, if_neg]
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  by_cases h1 : ω = e₀
  · have hEq : (⟨ω, hω⟩ : UnitSphere n) = eqPoint n (by omega) := Subtype.ext h1
    rw [hEq]
    calc riemDist (ellipsoidMetric n hA hB) _ _ ≤
          pathLength (ellipsoidMetric n hA hB) (C1Path.refl _) := riemDist_le_pathLength _ _
      _ = 0 := rfl
      _ ≤ Real.pi * A := by positivity
  · by_cases h2 : ω = -e₀
    · let e₁ : Euc (n + 1) := EuclideanSpace.single ⟨1, by omega⟩ 1
      have he₁ : ‖e₁‖ = 1 := by simp [e₁]
      have hperp : ⟪e₀, e₁⟫ = 0 := by
        change ⟪EuclideanSpace.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : ℝ),
          EuclideanSpace.single (⟨1, by omega⟩ : Fin (n + 1)) (1 : ℝ)⟫ = 0
        rw [EuclideanSpace.inner_single_left, PiLp.single_apply, if_neg]
        · ring
        · intro h; have := congrArg Fin.val h; dsimp at this; omega
      have he₁z : zCoord e₁ = 0 := by
        change EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) (Fin.last n) = 0
        rw [PiLp.single_apply, if_neg]
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      let s := eqArcSeg e₀ e₁ he₀ he₁ hperp Real.pi
      have hs0 : s.γ 0 = e₀ := by simp [s, eqArcSeg]
      have hs1 : s.γ 1 = ω := by simp [s, eqArcSeg, h2]
      have hle := riemDist_le_pathLength (ellipsoidMetric n hA hB)
        (C1Path.cons s hs0 hs1 (C1Path.refl ⟨ω, hω⟩))
      simp only [pathLength, add_zero] at hle
      rwa [segLength_eqArcSeg hA hB e₀ e₁ he₀ he₁ hperp he₀z he₁z Real.pi_pos.le] at hle
    · let c := ⟪e₀, ω⟫
      let w := ω - c • e₀
      have hw0 : w ≠ 0 := by
        intro hw
        have hωc : ω = c • e₀ := sub_eq_zero.mp hw
        have hnc : |c| = 1 := by
          have := congrArg (fun v => ‖v‖) hωc
          rw [hω, norm_smul, he₀, mul_one, Real.norm_eq_abs] at this
          exact this.symm
        rcases eq_or_eq_neg_of_abs_eq hnc with hc1 | hc1
        · exact h1 (by rw [hωc, hc1, one_smul])
        · exact h2 (by rw [hωc, hc1, neg_one_smul])
      have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let v₁ := ‖w‖⁻¹ • w
      have hv₁ : ‖v₁‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw.le), inv_mul_cancel₀ hnw.ne']
      have hperp : ⟪e₀, v₁⟫ = 0 := by
        simp only [v₁, w, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, he₀]
        simp [c]
      have hv₁z : zCoord v₁ = 0 := by
        change ‖w‖⁻¹ * (zCoord ω - c * zCoord e₀) = 0
        rw [hωz, he₀z]; ring
      have hc_le : |c| ≤ 1 := by
        have := abs_real_inner_le_norm e₀ ω
        rwa [he₀, hω, mul_one] at this
      let α := Real.arccos c
      have hα0 : 0 ≤ α := Real.arccos_nonneg c
      have hαpi : α ≤ Real.pi := Real.arccos_le_pi c
      have hcosα : Real.cos α = c := Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
      have hsinα : Real.sin α = ‖w‖ := by
        have h1sq : ‖w‖ ^ 2 = 1 - c ^ 2 := by
          rw [norm_sub_sq_real, hω, norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs,
            inner_smul_right, real_inner_comm e₀ ω]
          change 1 ^ 2 - 2 * (c * c) + c ^ 2 = 1 - c ^ 2; ring
        have h2sq : (Real.sin α) ^ 2 = 1 - c ^ 2 := by
          rw [← hcosα]; linarith [Real.sin_sq_add_cos_sq α]
        have hsn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαpi
        nlinarith
      let s := eqArcSeg e₀ v₁ he₀ hv₁ hperp α
      have hs0 : s.γ 0 = e₀ := by simp [s, eqArcSeg]
      have hs1 : s.γ 1 = ω := by
        simp only [s, eqArcSeg, mul_one, hcosα, hsinα, v₁, smul_smul, mul_inv_cancel₀ hnw.ne',
          one_smul, w, add_sub_cancel]
      have hle := riemDist_le_pathLength (ellipsoidMetric n hA hB)
        (C1Path.cons s hs0 hs1 (C1Path.refl ⟨ω, hω⟩))
      simp only [pathLength, add_zero] at hle
      rw [segLength_eqArcSeg hA hB e₀ v₁ he₀ hv₁ hperp he₀z hv₁z hα0] at hle
      exact le_trans hle (mul_le_mul_of_nonneg_right hαpi hA.le)

private lemma maxDistFrom_eqPoint_lt {n : ℕ} (hn : 2 ≤ n) {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    maxDistFrom (ellipsoidMetric n hA (lt_trans hA hAB)) (eqPoint n (by omega)) < L_mer A B := by
  have hB : 0 < B := lt_trans hA hAB
  have hLgt : Real.pi * A < L_mer A B := L_mer_gt_pi_A hA hAB
  set δ := (L_mer A B - Real.pi * A) / (A + B)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hLgt) (add_pos hA hB)
  have hbound : ∀ q : UnitSphere n,
      riemDist (ellipsoidMetric n hA hB) (eqPoint n (by omega)) q ≤ L_mer A B - A * δ := by
    intro q
    obtain ⟨ω, u, hω, hωz, hu, hq⟩ := exists_polar_decomp (by omega) q
    set e₀ := (eqPoint n (by omega)).1
    have he₀ : ‖e₀‖ = 1 := (eqPoint n (by omega)).2
    have he₀z : zCoord e₀ = 0 := by
      change EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) (Fin.last n) = 0
      rw [PiLp.single_apply, if_neg]
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    by_cases hmid : |u - Real.pi / 2| < δ
    · -- Equator from e₀ to ω, then meridian from π/2 to u
      have heq_le := riemDist_equator_le hn hA hB ω hω hωz
      let s_mer := meridianSeg ω hω hωz (Real.pi / 2) u
      have hs0 : s_mer.γ 0 = ω := by simp [s_mer, meridianSeg]
      have hs1 : s_mer.γ 1 = q.1 := by simp [s_mer, meridianSeg, hq]
      have hmer_le : segLength (ellipsoidMetric n hA hB) s_mer ≤ B * δ := by
        by_cases hle : Real.pi / 2 ≤ u
        · rw [segLength_meridianSeg hA hB ω hω hωz hle]
          calc ∫ s in (Real.pi / 2)..u, merSpeed A B s
              ≤ ∫ _ in (Real.pi / 2)..u, B :=
                intervalIntegral.integral_mono_on hle
                  ((merSpeed_continuous A B).intervalIntegrable _ _) intervalIntegrable_const
                  (fun s _ => merSpeed_le_B hA hAB.le s)
            _ = (u - Real.pi / 2) * B := by simp
            _ ≤ B * δ := by nlinarith [(abs_lt.mp hmid).2]
        · push Not at hle
          rw [meridian_symm_len hA hB ω hω hωz hle.le]
          calc ∫ s in u..(Real.pi / 2), merSpeed A B s
              ≤ ∫ _ in u..(Real.pi / 2), B :=
                intervalIntegral.integral_mono_on hle.le
                  ((merSpeed_continuous A B).intervalIntegrable _ _) intervalIntegrable_const
                  (fun s _ => merSpeed_le_B hA hAB.le s)
            _ = (Real.pi / 2 - u) * B := by simp
            _ ≤ B * δ := by nlinarith [(abs_lt.mp hmid).1]
      have htri : riemDist (ellipsoidMetric n hA hB) (eqPoint n (by omega)) q ≤
          riemDist (ellipsoidMetric n hA hB) (eqPoint n (by omega)) ⟨ω, hω⟩ +
            segLength (ellipsoidMetric n hA hB) s_mer := by
        -- Use infimum over paths from e₀ to ω appended with s_mer
        have hne : {L : ℝ | ∃ P : C1Path n (eqPoint n (by omega)) ⟨ω, hω⟩,
            pathLength (ellipsoidMetric n hA hB) P = L}.Nonempty := by
          obtain ⟨ω', u', hω', hωz', _, h0⟩ := exists_polar_decomp (by omega) ⟨ω, hω⟩
          exact ⟨_, C1Path.cons (q := northPole n) (meridianSeg e₀ he₀ he₀z (Real.pi / 2) 0)
            (by simp [meridianSeg, e₀]) (by simp [meridianSeg])
            (C1Path.cons (q := ⟨ω, hω⟩) (meridianSeg ω' hω' hωz' 0 u')
              (by simp [meridianSeg]) (by simpa [meridianSeg] using h0.symm)
              (C1Path.refl _)), rfl⟩
        have : riemDist (ellipsoidMetric n hA hB) (eqPoint n (by omega)) q -
            segLength (ellipsoidMetric n hA hB) s_mer ≤
            riemDist (ellipsoidMetric n hA hB) (eqPoint n (by omega)) ⟨ω, hω⟩ := by
          refine le_csInf hne ?_
          rintro _ ⟨P, rfl⟩
          have hP2 := riemDist_le_pathLength (ellipsoidMetric n hA hB)
            (P.append (C1Path.cons s_mer hs0 hs1 (C1Path.refl q)))
          rw [pathLength_append] at hP2
          simp only [pathLength, add_zero] at hP2
          linarith
        linarith
      have hδ_eq : Real.pi * A + B * δ = L_mer A B - A * δ := by
        have hABpos : A + B ≠ 0 := (add_pos hA hB).ne'
        simp only [δ]
        field_simp [hABpos]; ring
      linarith
    · push Not at hmid
      rcases le_or_gt u (Real.pi / 2) with hle | hgt
      · have hu_le : u ≤ Real.pi / 2 - δ := by
          rw [abs_of_nonpos (by linarith)] at hmid; linarith
        let s1 := meridianSeg e₀ he₀ he₀z (Real.pi / 2) 0
        let s2 := meridianSeg ω hω hωz 0 u
        have hP := riemDist_le_pathLength (ellipsoidMetric n hA hB)
          (C1Path.cons (p := eqPoint n (by omega)) (q := northPole n) s1
            (by simp [s1, meridianSeg, e₀])
            (by simp [s1, meridianSeg])
            (C1Path.cons (q := q) s2 (by simp [s2, meridianSeg]) (by simp [s2, meridianSeg, hq])
              (C1Path.refl q)))
        simp only [pathLength, add_zero, s1, s2] at hP
        rw [meridian_symm_len hA hB e₀ he₀ he₀z (by linarith [Real.pi_pos]),
          segLength_meridianSeg hA hB ω hω hωz hu.1] at hP
        have hsplit : (∫ s in (0 : ℝ)..u, merSpeed A B s) +
            (∫ s in u..(Real.pi / 2), merSpeed A B s) = merLen A B (Real.pi / 2) :=
          intervalIntegral.integral_add_adjacent_intervals
            ((merSpeed_continuous A B).intervalIntegrable _ _)
            ((merSpeed_continuous A B).intervalIntegrable _ _)
        have hgap : A * δ ≤ ∫ s in u..(Real.pi / 2), merSpeed A B s := by
          calc A * δ ≤ (Real.pi / 2 - u) * A := by nlinarith
            _ = ∫ _ in u..(Real.pi / 2), A := by simp
            _ ≤ ∫ s in u..(Real.pi / 2), merSpeed A B s :=
                intervalIntegral.integral_mono_on hle intervalIntegrable_const
                  ((merSpeed_continuous A B).intervalIntegrable _ _)
                  (fun s _ => merSpeed_ge_A hA hAB.le s)
        have hhalf := merLen_pi_div_two A B
        change _ ≤ merLen A B (Real.pi / 2) + ∫ s in (0 : ℝ)..u, merSpeed A B s at hP
        linarith
      · have hu_ge : Real.pi / 2 + δ ≤ u := by
          rw [abs_of_pos (by linarith)] at hmid; linarith
        let s1 := meridianSeg e₀ he₀ he₀z (Real.pi / 2) Real.pi
        let s2 := meridianSeg ω hω hωz Real.pi u
        have hSP0 : s1.γ 1 = (southPole n).1 := by
          change Real.sin (Real.pi / 2 + 1 * (Real.pi - Real.pi / 2)) • e₀ +
            Real.cos (Real.pi / 2 + 1 * (Real.pi - Real.pi / 2)) • (northPole n).1 =
            (southPole n).1
          rw [show Real.pi / 2 + 1 * (Real.pi - Real.pi / 2) = Real.pi by ring]
          exact southPole_eq_neg_northPole n e₀
        have hSPω : s2.γ 0 = (southPole n).1 := by
          change Real.sin (Real.pi + 0 * (u - Real.pi)) • ω +
            Real.cos (Real.pi + 0 * (u - Real.pi)) • (northPole n).1 = (southPole n).1
          rw [show Real.pi + 0 * (u - Real.pi) = Real.pi by ring]
          exact southPole_eq_neg_northPole n ω
        have hP := riemDist_le_pathLength (ellipsoidMetric n hA hB)
          (C1Path.cons (p := eqPoint n (by omega)) (q := southPole n) s1
            (by simp [s1, meridianSeg, e₀]) hSP0
            (C1Path.cons (q := q) s2 hSPω (by simp [s2, meridianSeg, hq])
              (C1Path.refl q)))
        simp only [pathLength, add_zero, s1, s2] at hP
        rw [segLength_meridianSeg hA hB e₀ he₀ he₀z (by linarith [Real.pi_pos]),
          meridian_symm_len hA hB ω hω hωz hu.2] at hP
        have hsplit1 : merLen A B (Real.pi / 2) +
            (∫ s in (Real.pi / 2)..Real.pi, merSpeed A B s) = L_mer A B :=
          intervalIntegral.integral_add_adjacent_intervals
            ((merSpeed_continuous A B).intervalIntegrable _ _)
            ((merSpeed_continuous A B).intervalIntegrable _ _)
        have hsplit2 : (∫ s in (Real.pi / 2)..u, merSpeed A B s) +
            (∫ s in u..Real.pi, merSpeed A B s) =
            ∫ s in (Real.pi / 2)..Real.pi, merSpeed A B s :=
          intervalIntegral.integral_add_adjacent_intervals
            ((merSpeed_continuous A B).intervalIntegrable _ _)
            ((merSpeed_continuous A B).intervalIntegrable _ _)
        have hgap : A * δ ≤ ∫ s in (Real.pi / 2)..u, merSpeed A B s := by
          calc A * δ ≤ (u - Real.pi / 2) * A := by nlinarith
            _ = ∫ _ in (Real.pi / 2)..u, A := by simp
            _ ≤ ∫ s in (Real.pi / 2)..u, merSpeed A B s :=
                intervalIntegral.integral_mono_on hgt.le intervalIntegrable_const
                  ((merSpeed_continuous A B).intervalIntegrable _ _)
                  (fun s _ => merSpeed_ge_A hA hAB.le s)
        have hhalf := merLen_pi_div_two A B
        linarith
  have hsup : maxDistFrom (ellipsoidMetric n hA hB) (eqPoint n (by omega)) ≤ L_mer A B - A * δ := by
    refine csSup_le ⟨_, ⟨northPole n, rfl⟩⟩ ?_
    rintro _ ⟨q, rfl⟩
    exact hbound q
  linarith [mul_pos hA hδ]

/-! #### Householder reflection: round metrics have constant `maxDistFrom` -/

private noncomputable def householderCLM {n : ℕ} (v : Euc (n + 1)) :
    Euc (n + 1) →L[ℝ] Euc (n + 1) :=
  ContinuousLinearMap.id ℝ (Euc (n + 1)) -
    ((2 / ‖v‖ ^ 2) • (innerSL ℝ v)).smulRight v

private lemma householder_apply {n : ℕ} (v x : Euc (n + 1)) :
    householderCLM v x = x - (2 * ⟪v, x⟫ / ‖v‖ ^ 2) • v := by
  simp [householderCLM, div_mul_eq_mul_div]

private lemma householder_inner {n : ℕ} {v : Euc (n + 1)} (hv : v ≠ 0)
    (x y : Euc (n + 1)) :
    ⟪householderCLM v x, householderCLM v y⟫ = ⟪x, y⟫ := by
  have hnv : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  simp only [householder_apply, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial]
  rw [real_inner_comm x v]
  field_simp [hnv]
  ring

private lemma householder_invol {n : ℕ} {v : Euc (n + 1)} (hv : v ≠ 0)
    (x : Euc (n + 1)) :
    householderCLM v (householderCLM v x) = x := by
  have hnv : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  simp only [householder_apply, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hcoeff : 2 * (⟪v, x⟫ - 2 * ⟪v, x⟫ / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 =
      -(2 * ⟪v, x⟫ / ‖v‖ ^ 2) := by
    field_simp [hnv]; ring
  rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma roundMetric_maxDistFrom_const {n : ℕ} {ρ : ℝ} {g₀ : SmoothRiemannianMetric n}
    (hg : IsRoundMetric n ρ g₀) (p q : UnitSphere n) :
    maxDistFrom g₀ p = maxDistFrom g₀ q := by
  by_cases hpq : p = q
  · rw [hpq]
  · set v := p.1 - q.1
    have hv : v ≠ 0 := sub_ne_zero.mpr (fun h => hpq (Subtype.ext h))
    have hnormH : ∀ x : UnitSphere n, ‖householderCLM v x.1‖ = 1 := by
      intro x
      have hsq : ‖householderCLM v x.1‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, householder_inner hv, real_inner_self_eq_norm_sq, x.2,
          one_pow]
      nlinarith [norm_nonneg (householderCLM v x.1)]
    let ψ : UnitSphere n ≃ UnitSphere n :=
      { toFun := fun x => ⟨householderCLM v x.1, hnormH x⟩
        invFun := fun x => ⟨householderCLM v x.1, hnormH x⟩
        left_inv := fun x => Subtype.ext (householder_invol hv x.1)
        right_inv := fun x => Subtype.ext (householder_invol hv x.1) }
    have hiso : IsSmoothIsometry g₀ g₀ ψ := by
      refine ⟨Set.univ, Set.univ, householderCLM v, householderCLM v,
        isOpen_univ, isOpen_univ, Set.subset_univ _, Set.subset_univ _,
        (householderCLM v).contDiff.contDiffOn, (householderCLM v).contDiff.contDiffOn,
        fun _ => rfl, fun _ => rfl, ?_⟩
      intro x u₁ u₂
      have htan1 : IsTangent (ψ x).1 (householderCLM v u₁.1) := by
        change ⟪householderCLM v x.1, householderCLM v u₁.1⟫ = 0
        rw [householder_inner hv]; exact u₁.2
      have htan2 : IsTangent (ψ x).1 (householderCLM v u₂.1) := by
        change ⟪householderCLM v x.1, householderCLM v u₂.1⟫ = 0
        rw [householder_inner hv]; exact u₂.2
      refine ⟨⟨householderCLM v u₁.1, htan1⟩, ⟨householderCLM v u₂.1, htan2⟩,
        by simp [ContinuousLinearMap.fderiv], by simp [ContinuousLinearMap.fderiv], ?_⟩
      rw [hg.2, hg.2, householder_inner hv]
    have hψp : ψ p = q := by
      apply Subtype.ext
      change householderCLM v p.1 = q.1
      rw [householder_apply]
      have hnv : ‖v‖ ^ 2 = 2 * ⟪v, p.1⟫ := by
        change ‖p.1 - q.1‖ ^ 2 = 2 * ⟪p.1 - q.1, p.1⟫
        rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, p.2, q.2,
          real_inner_comm q.1 p.1]
        ring
      have hnv0 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
      rw [← hnv, div_self hnv0, one_smul]
      simp [v]
    have h := maxDistFrom_isometry hiso p
    rw [hψp] at h
    exact h.symm

private lemma ellipsoid_not_trivial {n : ℕ} (hn : 2 ≤ n) {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    ¬ IsTrivialMetric n (ellipsoidMetric n hA (lt_trans hA hAB)) := by
  rintro ⟨ρ, g₀, hg₀, ψ, hψ⟩
  have h1 := maxDistFrom_isometry hψ (northPole n)
  have h2 := maxDistFrom_isometry hψ (eqPoint n (by omega))
  have h3 := roundMetric_maxDistFrom_const hg₀ (ψ (northPole n)) (ψ (eqPoint n (by omega)))
  have hN := maxDistFrom_north_ellipsoid (show 0 < n by omega) hA (lt_trans hA hAB)
  have hE := maxDistFrom_eqPoint_lt hn hA hAB
  linarith

/-! ### Section 5: Equivalence relation `AreIsometric` and continuum cardinality -/

private lemma areIsometric_refl {n : ℕ} (g : SmoothRiemannianMetric n) :
    AreIsometric g g :=
  ⟨Equiv.refl _, Set.univ, Set.univ, id, id, isOpen_univ, isOpen_univ,
    Set.subset_univ _, Set.subset_univ _, contDiffOn_id, contDiffOn_id,
    fun _ => rfl, fun _ => rfl, fun _ u v => ⟨u, v, by simp, by simp, rfl⟩⟩

private lemma areIsometric_symm {n : ℕ} {g₁ g₂ : SmoothRiemannianMetric n}
    (h : AreIsometric g₁ g₂) : AreIsometric g₂ g₁ := by
  rcases h with ⟨ψ, hψ⟩
  exact ⟨ψ.symm, isSmoothIsometry_symm hψ⟩

private lemma areIsometric_trans {n : ℕ} {g₁ g₂ g₃ : SmoothRiemannianMetric n}
    (h₁ : AreIsometric g₁ g₂) (h₂ : AreIsometric g₂ g₃) : AreIsometric g₁ g₃ := by
  rcases h₁ with ⟨ψ₁, U₁, V₁, Ψ₁, Φ₁, hU₁, hV₁, hsubU₁, hsubV₁, hΨ₁, hΦ₁, hΨ₁eq, hΦ₁eq, hiso₁⟩
  rcases h₂ with ⟨ψ₂, U₂, V₂, Ψ₂, Φ₂, hU₂, hV₂, hsubU₂, hsubV₂, hΨ₂, hΦ₂, hΨ₂eq, hΦ₂eq, hiso₂⟩
  refine ⟨ψ₁.trans ψ₂, U₁ ∩ Ψ₁ ⁻¹' U₂, V₂ ∩ Φ₂ ⁻¹' V₁, Ψ₂ ∘ Ψ₁, Φ₁ ∘ Φ₂,
    hΨ₁.continuousOn.isOpen_inter_preimage hU₁ hU₂,
    hΦ₂.continuousOn.isOpen_inter_preimage hV₂ hV₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨hsubU₁ hx, by
      change Ψ₁ x ∈ U₂
      rw [hΨ₁eq ⟨x, hx⟩]; exact hsubU₂ (ψ₁ ⟨x, hx⟩).2⟩
  · intro x hx
    exact ⟨hsubV₂ hx, by
      change Φ₂ x ∈ V₁
      rw [hΦ₂eq ⟨x, hx⟩]; exact hsubV₁ (ψ₂.symm ⟨x, hx⟩).2⟩
  · exact hΨ₂.comp (hΨ₁.mono Set.inter_subset_left) (fun x hx => hx.2)
  · exact hΦ₁.comp (hΦ₂.mono Set.inter_subset_left) (fun x hx => hx.2)
  · intro x; change Ψ₂ (Ψ₁ x.1) = (ψ₂ (ψ₁ x)).1; rw [hΨ₁eq, hΨ₂eq]
  · intro x; change Φ₁ (Φ₂ x.1) = (ψ₁.symm (ψ₂.symm x)).1; rw [hΦ₂eq, hΦ₁eq]
  · intro x u v
    rcases hiso₁ x u v with ⟨du₁, dv₁, hdu₁, hdv₁, hev₁⟩
    rcases hiso₂ (ψ₁ x) du₁ dv₁ with ⟨du₂, dv₂, hdu₂, hdv₂, hev₂⟩
    have hD1 : DifferentiableAt ℝ Ψ₁ x.1 :=
      (hΨ₁.differentiableOn (by simp)).differentiableAt (hU₁.mem_nhds (hsubU₁ x.2))
    have hD2 : DifferentiableAt ℝ Ψ₂ (Ψ₁ x.1) :=
      (hΨ₂.differentiableOn (by simp)).differentiableAt
        (hU₂.mem_nhds (by rw [hΨ₁eq]; exact hsubU₂ (ψ₁ x).2))
    have hcomp := (hD2.hasFDerivAt.comp x.1 hD1.hasFDerivAt).fderiv
    refine ⟨du₂, dv₂, ?_, ?_, hev₂.trans hev₁⟩
    · rw [hdu₂, hdu₁, hcomp, ContinuousLinearMap.comp_apply, hΨ₁eq]
    · rw [hdv₂, hdv₁, hcomp, ContinuousLinearMap.comp_apply, hΨ₁eq]

private lemma quot_mk_eq_iff {α : Type*} {r : α → α → Prop}
    (hr : ∀ a, r a a) (hs : ∀ a b, r a b → r b a)
    (ht : ∀ a b c, r a b → r b c → r a c) {a b : α} :
    Quot.mk r a = Quot.mk r b ↔ r a b := by
  constructor
  · intro h
    have := congrArg (Quot.lift (fun y => r a y)
      (fun y z hyz => propext ⟨fun hay => ht a y z hay hyz,
        fun haz => ht a z y haz (hs y z hyz)⟩)) h
    exact this.mp (hr a)
  · exact Quot.sound

private lemma smoothMetric_card_le_continuum (n : ℕ) :
    Cardinal.mk (SmoothRiemannianMetric n) ≤ 𝔠 := by
  let b : Fin (n + 1) → Euc (n + 1) := fun i => EuclideanSpace.single i 1
  let toCont : SmoothRiemannianMetric n → C(UnitSphere n, Fin (n + 1) → Fin (n + 1) → ℝ) :=
    fun g =>
      { toFun := fun x i j => evalExt g x.1 (b i) (b j)
        continuous_toFun := by
          rcases g.smooth with ⟨U, BM, hU, hsubU, hBM, hBeq⟩
          rw [continuous_pi_iff]
          intro i
          rw [continuous_pi_iff]
          intro j
          have heq : (fun x : UnitSphere n => evalExt g x.1 (b i) (b j)) =
              fun x => BM x.1 (projTan x.1 (b i)) (projTan x.1 (b j)) := by
            ext x
            simp only [evalExt, dif_pos x.2, hBeq]
          rw [heq]
          have hBMc : Continuous (fun x : UnitSphere n => BM x.1) :=
            hBM.continuousOn.comp_continuous continuous_subtype_val (fun x => hsubU x.2)
          have hpi : Continuous (fun x : UnitSphere n => projTan x.1 (b i)) := by
            unfold projTan; fun_prop
          have hpj : Continuous (fun x : UnitSphere n => projTan x.1 (b j)) := by
            unfold projTan; fun_prop
          exact (hBMc.clm_apply hpi).clm_apply hpj }
  have hInj : Function.Injective toCont := by
    intro g₁ g₂ h
    have heval : ∀ (x : UnitSphere n) (u v : TangentVec x), g₁.eval x u v = g₂.eval x u v := by
      intro x u v
      rcases g₁.smooth with ⟨_, B₁, _, _, _, hB₁⟩
      rcases g₂.smooth with ⟨_, B₂, _, _, _, hB₂⟩
      have hdecomp : ∀ w : TangentVec x,
          w.1 = ∑ i : Fin (n + 1), w.1 i • projTan x.1 (b i) := by
        intro w
        have hw : w.1 = ∑ i : Fin (n + 1), w.1 i • b i := by
          ext k
          change w.1.ofLp k = (∑ i : Fin (n + 1), w.1.ofLp i • b i).ofLp k
          simp [b, Pi.single_apply]
        have hproj_sum : projTan x.1 (∑ i : Fin (n + 1), w.1 i • b i) =
            ∑ i : Fin (n + 1), w.1 i • projTan x.1 (b i) := by
          simp only [projTan, inner_sum, inner_smul_right, Finset.sum_smul, smul_smul,
            Finset.sum_sub_distrib, smul_sub]
        calc w.1 = projTan x.1 w.1 := (projTan_eq_self w.2).symm
          _ = projTan x.1 (∑ i : Fin (n + 1), w.1 i • b i) := congrArg (projTan x.1) hw
          _ = ∑ i : Fin (n + 1), w.1 i • projTan x.1 (b i) := hproj_sum
      rw [hB₁ x u v, hB₂ x u v, hdecomp u, hdecomp v]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
        smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have hij := congrArg (fun f : C(UnitSphere n, Fin (n + 1) → Fin (n + 1) → ℝ) =>
        f x j i) h
      dsimp [toCont] at hij
      simp only [evalExt, dif_pos x.2, hB₁, hB₂] at hij
      exact hij
    cases g₁; cases g₂; congr
    ext x u v; exact heval x u v
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (UnitSphere n)
  let restrictD : C(UnitSphere n, Fin (n + 1) → Fin (n + 1) → ℝ) →
      (D → Fin (n + 1) → Fin (n + 1) → ℝ) := fun f d => f d.1
  have hInjD : Function.Injective restrictD := by
    intro f₁ f₂ h
    ext x i j
    have heq : (f₁ : UnitSphere n → Fin (n + 1) → Fin (n + 1) → ℝ) = f₂ :=
      Continuous.ext_on hDd f₁.continuous f₂.continuous
        (fun d hd => congrArg (fun k => k ⟨d, hd⟩) h)
    exact congrArg (fun k => k x i j) heq
  calc Cardinal.mk (SmoothRiemannianMetric n)
      ≤ Cardinal.mk (D → Fin (n + 1) → Fin (n + 1) → ℝ) :=
        Cardinal.mk_le_of_injective (hInjD.comp hInj)
    _ = (Cardinal.mk (Fin (n + 1) → Fin (n + 1) → ℝ)) ^ Cardinal.mk D := by
        simp only [Cardinal.mk_arrow, Cardinal.lift_id]
    _ ≤ (𝔠 ^ (((n + 1) * (n + 1) : ℕ) : Cardinal)) ^ ℵ₀ := by
        have hD : Cardinal.mk D ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hDc.to_subtype
        have hF : Cardinal.mk (Fin (n + 1) → Fin (n + 1) → ℝ) =
            𝔠 ^ (((n + 1) * (n + 1) : ℕ) : Cardinal) := by
          simp only [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_real, Cardinal.mk_fin,
            ← Cardinal.power_mul, Nat.cast_mul]
        rw [hF]
        exact Cardinal.power_le_power_left
          (Cardinal.power_ne_zero _ Cardinal.continuum_ne_zero) hD
    _ = 𝔠 := by
        rw [← Cardinal.power_mul]
        have hmul : (((n + 1) * (n + 1) : ℕ) : Cardinal) * ℵ₀ = ℵ₀ :=
          Cardinal.nat_mul_aleph0 (by positivity)
        rw [hmul, Cardinal.continuum_power_aleph0]

private noncomputable def paramB (t : ℝ) : ℝ :=
  3 / 40 + (1 / 40) * (t / (1 + |t|))

private lemma paramB_mem (t : ℝ) : 1 / 20 < paramB t ∧ paramB t < 1 / 10 := by
  unfold paramB
  have h1 : 0 < 1 + |t| := by positivity
  have hlt : -1 < t / (1 + |t|) ∧ t / (1 + |t|) < 1 := by
    constructor
    · rw [lt_div_iff₀ h1]; linarith [neg_abs_le t]
    · rw [div_lt_iff₀ h1]; linarith [le_abs_self t]
  constructor <;> linarith

private lemma paramB_injective : Function.Injective paramB := by
  intro s t h
  unfold paramB at h
  have h1 : s / (1 + |s|) = t / (1 + |t|) := by linarith
  have hs0 : 0 < 1 + |s| := by positivity
  have ht0 : 0 < 1 + |t| := by positivity
  have hcross : s * (1 + |t|) = t * (1 + |s|) := by
    have := (div_eq_div_iff hs0.ne' ht0.ne').mp h1
    exact this
  by_cases hs : 0 ≤ s
  · have ht : 0 ≤ t := by
      by_contra htn; push Not at htn
      have hL : 0 ≤ s * (1 + |t|) := mul_nonneg hs ht0.le
      have hR : t * (1 + |s|) < 0 := mul_neg_of_neg_of_pos htn hs0
      linarith
    rw [abs_of_nonneg hs, abs_of_nonneg ht] at hcross; linarith
  · push Not at hs
    have ht : t < 0 := by
      by_contra htp; push Not at htp
      have hL : s * (1 + |t|) < 0 := mul_neg_of_neg_of_pos hs ht0
      have hR : 0 ≤ t * (1 + |s|) := mul_nonneg htp hs0.le
      linarith
    rw [abs_of_neg hs, abs_of_neg ht] at hcross; linarith

private lemma main_proof :
    ∀ (n : ℕ), 3 ≤ n → ∀ (r : ℝ), 0 < r →
      (ConvexNonTrivialMetrics n r).Nonempty ∧
      Cardinal.mk (Quot (fun g₁ g₂ : AdmissibleMetrics n r => AreIsometric g₁.1 g₂.1)) =
        Cardinal.continuum ∧
      Cardinal.mk (Quot (fun g₁ g₂ : ConvexNonTrivialMetrics n r => AreIsometric g₁.1 g₂.1)) =
        Cardinal.continuum := by
  intro n hn r hr
  have ha0 : (0 : ℝ) < 1 / 20 := by norm_num
  let mkMetric : ℝ → ConvexNonTrivialMetrics n r := fun t =>
    let b := paramB t
    have hb := paramB_mem t
    have hA : 0 < r * (1 / 20) := mul_pos hr ha0
    have hB : 0 < r * b := mul_pos hr (lt_trans ha0 hb.1)
    ⟨ellipsoidMetric n hA hB,
      ⟨ellipsoid_not_trivial (by omega) hA (mul_lt_mul_of_pos_left hb.1 hr),
        ⟨diagCLM n (r * (1 / 20)) (r * b), ellipsoid_euc_embedding n hA hB⟩,
        ⟨G_sph r (1 / 20) b, ellipsoid_sph_embedding n hr rfl hb.1.le hb.2.le hA hB⟩⟩⟩
  have hInj_quot : Function.Injective
      (fun t : ℝ => Quot.mk (fun g₁ g₂ : ConvexNonTrivialMetrics n r => AreIsometric g₁.1 g₂.1)
        (mkMetric t)) := by
    intro s t hst
    have hiso : AreIsometric (mkMetric s).1 (mkMetric t).1 :=
      (quot_mk_eq_iff (r := fun g₁ g₂ : ConvexNonTrivialMetrics n r => AreIsometric g₁.1 g₂.1)
        (fun g => areIsometric_refl g.1)
        (fun _ _ => areIsometric_symm) (fun _ _ _ => areIsometric_trans)).mp hst
    have hdiam := riemDiam_isometry hiso
    dsimp [mkMetric] at hdiam
    rw [riemDiam_ellipsoid (by omega), riemDiam_ellipsoid (by omega)] at hdiam
    by_contra hne
    have hbp : paramB s ≠ paramB t := fun h => hne (paramB_injective h)
    rcases lt_or_gt_of_ne hbp with hlt | hgt
    · have h1 := L_mer_strictMono_B (mul_pos hr ha0)
        (mul_pos hr (lt_trans ha0 (paramB_mem s).1)) (mul_lt_mul_of_pos_left hlt hr)
      linarith
    · have h1 := L_mer_strictMono_B (mul_pos hr ha0)
        (mul_pos hr (lt_trans ha0 (paramB_mem t).1)) (mul_lt_mul_of_pos_left hgt hr)
      linarith
  have hsub : ConvexNonTrivialMetrics n r ⊆ AdmissibleMetrics n r := by
    rintro g ⟨_, ⟨F, hF, _⟩, ⟨G, hG, _⟩⟩
    exact ⟨⟨F, hF⟩, ⟨G, hG⟩⟩
  have hInj_adm : Function.Injective
      (fun t : ℝ => Quot.mk (fun g₁ g₂ : AdmissibleMetrics n r => AreIsometric g₁.1 g₂.1)
        ⟨(mkMetric t).1, hsub (mkMetric t).2⟩) := by
    intro s t hst
    have hiso : AreIsometric (mkMetric s).1 (mkMetric t).1 :=
      (quot_mk_eq_iff (r := fun g₁ g₂ : AdmissibleMetrics n r => AreIsometric g₁.1 g₂.1)
        (fun g => areIsometric_refl g.1)
        (fun _ _ => areIsometric_symm) (fun _ _ _ => areIsometric_trans)).mp hst
    exact hInj_quot (Quot.sound hiso)
  have hle_cnt :
      Cardinal.mk (Quot (fun g₁ g₂ : ConvexNonTrivialMetrics n r =>
        AreIsometric g₁.1 g₂.1)) ≤ 𝔠 :=
    le_trans (Cardinal.mk_le_of_surjective Quot.exists_rep)
      (le_trans (Cardinal.mk_subtype_le _) (smoothMetric_card_le_continuum n))
  have hle_adm :
      Cardinal.mk (Quot (fun g₁ g₂ : AdmissibleMetrics n r => AreIsometric g₁.1 g₂.1)) ≤ 𝔠 :=
    le_trans (Cardinal.mk_le_of_surjective Quot.exists_rep)
      (le_trans (Cardinal.mk_subtype_le _) (smoothMetric_card_le_continuum n))
  have hge_cnt :
      𝔠 ≤ Cardinal.mk (Quot (fun g₁ g₂ : ConvexNonTrivialMetrics n r =>
        AreIsometric g₁.1 g₂.1)) := by
    rw [← Cardinal.mk_real]
    exact Cardinal.mk_le_of_injective hInj_quot
  have hge_adm :
      𝔠 ≤ Cardinal.mk (Quot (fun g₁ g₂ : AdmissibleMetrics n r => AreIsometric g₁.1 g₂.1)) := by
    rw [← Cardinal.mk_real]
    exact Cardinal.mk_le_of_injective hInj_adm
  exact ⟨⟨(mkMetric 0).1, (mkMetric 0).2⟩,
    le_antisymm hle_adm hge_adm, le_antisymm hle_cnt hge_cnt⟩

end OMAProof_mo_482083

theorem OMA.solution : type_of% @OMA.S_mo_482083.main :=
  OMAProof_mo_482083.main_proof
