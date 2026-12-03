import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R2_H2_R1
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.UnitInterval


/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# The closed unit disk

`Disk n` is the closed unit ball of `EuclideanSpace ℝ (Fin n)` viewed as a topological space,
`diskSphere n` its boundary sphere and `diskInterior n` its interior, both as subsets of the disk.
-/

namespace PoincareHighDim

open Metric

/-- The closed unit disk `Dⁿ ⊆ ℝⁿ`. -/
abbrev Disk (n : ℕ) : Type := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

/-- The boundary sphere `Sⁿ⁻¹ ⊆ Dⁿ`. -/
def diskSphere (n : ℕ) : Set (Disk n) := Subtype.val ⁻¹' sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-- The open unit ball `Dⁿ \ Sⁿ⁻¹ ⊆ Dⁿ`. -/
def diskInterior (n : ℕ) : Set (Disk n) := Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) 1

theorem mem_diskSphere {n : ℕ} {x : Disk n} :
    x ∈ diskSphere n ↔ ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp [diskSphere]

theorem mem_diskInterior {n : ℕ} {x : Disk n} :
    x ∈ diskInterior n ↔ ‖(x : EuclideanSpace ℝ (Fin n))‖ < 1 := by
  simp [diskInterior]

theorem diskSphere_union_diskInterior (n : ℕ) : diskSphere n ∪ diskInterior n = Set.univ := by
  ext x
  simp only [Set.mem_union, mem_diskSphere, mem_diskInterior, Set.mem_univ, iff_true]
  have hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
  rcases lt_or_eq_of_le hx with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem disjoint_diskSphere_diskInterior (n : ℕ) : Disjoint (diskSphere n) (diskInterior n) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [mem_diskSphere] at hx
  rw [mem_diskInterior] at hx'
  exact absurd hx (ne_of_lt hx')

theorem isClosed_diskSphere (n : ℕ) : IsClosed (diskSphere n) :=
  isClosed_sphere.preimage continuous_subtype_val

theorem isOpen_diskInterior (n : ℕ) : IsOpen (diskInterior n) :=
  isOpen_ball.preimage continuous_subtype_val

/-- The boundary sphere of the disk is homeomorphic to the unit sphere. -/
noncomputable def diskSphereHomeomorph (n : ℕ) :
    diskSphere n ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (by rw [Subtype.range_coe]; exact sphere_subset_closedBall)

end PoincareHighDim
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Chart disks and the strip between two of them

A *chart disk* in a manifold modelled on `ℝⁿ` is the image of a closed round ball lying inside
the target of a chart of the atlas, parametrised by the closed unit disk.  Any manifold of
dimension `n ≥ 1` with at least one point contains two disjoint chart disks, and there is a
smooth function `f : M → ℝ` (a difference of two chart bumps) whose sublevel set `{f ≤ -1/2}` is
the first disk, whose superlevel set `{f ≥ 1/2}` is the second one, whose level sets
`{f = ∓1/2}` are the two boundary spheres, and for which `∓1/2` are regular values.  The strip
`{-1/2 ≤ f ≤ 1/2}` is the complement of the two open disks: the cobordism to which the
h-cobordism theorem is applied in the proof of the Poincaré conjecture.
-/

namespace PoincareHighDim

open scoped Manifold ContDiff
open Metric Set Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- `e : Disk n → M` is a chart disk: a closed round ball inside the target of an atlas chart,
parametrised affinely by the closed unit disk. -/
def IsChartDisk (e : Disk n → M) : Prop :=
  ∃ (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
    φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M ∧ 0 < r ∧ closedBall c r ⊆ φ.target ∧
      ∀ x : Disk n, e x = φ.symm (c + r • (x : EuclideanSpace ℝ (Fin n)))

/-! ### Elementary facts about the affine parametrisation of a round ball -/

/-- The affine parametrisation of `closedBall c r` by the unit disk lands in the ball. -/
theorem add_smul_mem_closedBall {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (x : Disk n) :
    c + r • (x : EuclideanSpace ℝ (Fin n)) ∈ closedBall c r := by
  rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  calc r * ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ r * 1 := by
        gcongr; exact mem_closedBall_zero_iff.1 x.2
    _ = r := mul_one r

/-- `r⁻¹ • v` lies in the closed unit ball iff `‖v‖ ≤ r`. -/
theorem inv_smul_mem_closedBall_iff {v : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) :
    r⁻¹ • v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↔ ‖v‖ ≤ r := by
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
    inv_mul_le_iff₀ hr, mul_one]

/-- `r⁻¹ • v` lies in the open unit ball iff `‖v‖ < r`. -/
theorem inv_smul_mem_ball_iff {v : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) :
    r⁻¹ • v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ↔ ‖v‖ < r := by
  rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
    inv_mul_lt_iff₀ hr, mul_one]

/-- `r⁻¹ • v` lies on the unit sphere iff `‖v‖ = r`. -/
theorem inv_smul_mem_sphere_iff {v : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) :
    r⁻¹ • v ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↔ ‖v‖ = r := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr]
  constructor
  · intro h
    have := congrArg (r * ·) h
    simpa [mul_inv_cancel_left₀ hr.ne'] using this
  · intro h
    rw [h, inv_mul_cancel₀ hr.ne']

section NoChartedSpace

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- Membership in the image of a subset of the disk under the affine chart parametrisation. -/
theorem mem_image_chartDisk_iff {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hsub : closedBall c r ⊆ φ.target)
    {e : Disk n → M} (he : ∀ x : Disk n, e x = φ.symm (c + r • (x : EuclideanSpace ℝ (Fin n))))
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT : T ⊆ closedBall 0 1) {z : M} :
    z ∈ e '' (Subtype.val ⁻¹' T) ↔ z ∈ φ.source ∧ r⁻¹ • (φ z - c) ∈ T := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hmem : c + r • (x : EuclideanSpace ℝ (Fin n)) ∈ φ.target :=
      hsub (add_smul_mem_closedBall hr x)
    rw [he x]
    refine ⟨φ.map_target hmem, ?_⟩
    rw [φ.right_inv hmem, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    exact hx
  · rintro ⟨hz, hT'⟩
    refine ⟨⟨r⁻¹ • (φ z - c), hT hT'⟩, hT', ?_⟩
    rw [he]
    simp only
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel, φ.left_inv hz]

/-- The range of a chart disk parametrisation. -/
theorem mem_range_chartDisk_iff {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hsub : closedBall c r ⊆ φ.target)
    {e : Disk n → M} (he : ∀ x : Disk n, e x = φ.symm (c + r • (x : EuclideanSpace ℝ (Fin n))))
    {z : M} : z ∈ range e ↔ z ∈ φ.source ∧ ‖φ z - c‖ ≤ r := by
  rw [← image_univ, ← Subtype.coe_preimage_self (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
    mem_image_chartDisk_iff hr hsub he subset_rfl, inv_smul_mem_closedBall_iff hr]

/-- The image of the open disk under a chart disk parametrisation. -/
theorem mem_image_diskInterior_iff {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hsub : closedBall c r ⊆ φ.target)
    {e : Disk n → M} (he : ∀ x : Disk n, e x = φ.symm (c + r • (x : EuclideanSpace ℝ (Fin n))))
    {z : M} : z ∈ e '' diskInterior n ↔ z ∈ φ.source ∧ ‖φ z - c‖ < r := by
  rw [diskInterior, mem_image_chartDisk_iff hr hsub he ball_subset_closedBall,
    inv_smul_mem_ball_iff hr]

/-- The image of the boundary sphere under a chart disk parametrisation. -/
theorem mem_image_diskSphere_iff {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hsub : closedBall c r ⊆ φ.target)
    {e : Disk n → M} (he : ∀ x : Disk n, e x = φ.symm (c + r • (x : EuclideanSpace ℝ (Fin n))))
    {z : M} : z ∈ e '' diskSphere n ↔ z ∈ φ.source ∧ ‖φ z - c‖ = r := by
  rw [diskSphere, mem_image_chartDisk_iff hr hsub he sphere_subset_closedBall,
    inv_smul_mem_sphere_iff hr]

end NoChartedSpace

theorem IsChartDisk.continuous {e : Disk n → M} (he : IsChartDisk e) : Continuous e := by
  obtain ⟨φ, c, r, -, hr, hsub, he⟩ := he
  have hfun : e = fun x : Disk n => φ.symm (c + r • (x : EuclideanSpace ℝ (Fin n))) := funext he
  rw [hfun]
  exact φ.continuousOn_symm.comp_continuous
    (continuous_const.add (continuous_subtype_val.const_smul r))
    fun x => hsub (add_smul_mem_closedBall hr x)

theorem IsChartDisk.injective {e : Disk n → M} (he : IsChartDisk e) : Function.Injective e := by
  obtain ⟨φ, c, r, -, hr, hsub, he⟩ := he
  intro x y hxy
  rw [he x, he y] at hxy
  have h := congrArg φ hxy
  rw [φ.right_inv (hsub (add_smul_mem_closedBall hr x)),
    φ.right_inv (hsub (add_smul_mem_closedBall hr y))] at h
  exact Subtype.ext (smul_right_injective _ hr.ne' (add_left_cancel h))

theorem IsChartDisk.isClosedEmbedding [T2Space M] {e : Disk n → M} (he : IsChartDisk e) :
    IsClosedEmbedding e :=
  he.continuous.isClosedEmbedding he.injective

theorem IsChartDisk.isOpen_image_diskInterior {e : Disk n → M} (he : IsChartDisk e) :
    IsOpen (e '' diskInterior n) := by
  obtain ⟨φ, c, r, -, hr, hsub, he⟩ := he
  have hball : ball c r ⊆ φ.target := ball_subset_closedBall.trans hsub
  have : e '' diskInterior n = φ.symm '' ball c r := by
    ext z
    rw [mem_image_diskInterior_iff hr hsub he, φ.symm_image_eq_source_inter_preimage hball,
      mem_inter_iff, mem_preimage, mem_ball_iff_norm]
  rw [this]
  exact φ.isOpen_image_symm_of_subset_target isOpen_ball hball

/-- The boundary sphere of a chart disk is homeomorphic to the unit sphere. -/
theorem IsChartDisk.nonempty_homeomorph_image_diskSphere [T2Space M] {e : Disk n → M}
    (he : IsChartDisk e) :
    Nonempty (e '' diskSphere n ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ⟨(he.isClosedEmbedding.isEmbedding.homeomorphImage (diskSphere n)).symm.trans
    (diskSphereHomeomorph n)⟩
end PoincareHighDim

/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Spheres of dimension at least two are simply connected

We prove that the unit sphere `Sᵏ ⊆ ℝᵏ⁺¹` is simply connected for `k ≥ 2`
(`PoincareHighDim.simplyConnectedSpace_sphere_of_two_le`).

## Proof outline

Let `S` be the unit sphere of a real inner product space `E` and let `γ` be a loop in `S`.

1. (`exists_subdivision`) By uniform continuity of `γ`, there is `n ≥ 1` such that on each piece
   `[i/n, (i+1)/n]` the loop stays in the open hemisphere `{y | ⟪y, γ(i/n)⟫ > 0}`.
2. (`polygon`, `exists_homotopic_piecewise_geodesic`) Let `L` be the polygonal path in `E`
   through the sample points `γ(i/n)`, traversed at uniform speed. On the `i`-th piece both
   `γ` and `L` lie in the `i`-th open hemisphere, so the straight-line homotopy between them never
   passes through `0`; composing it with the radial projection `v ↦ ‖v‖⁻¹ • v` yields a homotopy
   in `S`, relative to the endpoints, from `γ` to the "piecewise geodesic" loop
   `δ = radialProj ∘ L`.
3. (`exists_sphere_notMem_span_pair`) The loop `δ` takes values in the finite union of the planes
   `span {γ(i/n), γ((i+1)/n)}`. If `dim E ≥ 3` these are proper closed subspaces, hence a finite
   union of them has empty interior and misses some point `q` of `S`.
4. (`isSimplyConnected_sphere_compl_singleton`) `S ∖ {q}` is homeomorphic to `ℝᵏ` via stereographic
   projection, hence contractible, hence simply connected; so `δ` is null-homotopic in `S ∖ {q}`,
   and therefore in `S`.

Together with path-connectedness of the sphere (`isPathConnected_sphere`) this gives simple
connectivity via `simply_connected_iff_loops_nullhomotopic`.
-/

namespace PoincareHighDim

open Metric Module Set unitInterval

noncomputable section

/-! ### Clamping to the unit interval -/

/-- The clamp of a real number to `[0, 1]`. -/
def clamp01 (r : ℝ) : ℝ := max 0 (min r 1)

theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_id.min continuous_const)

theorem clamp01_of_nonpos {r : ℝ} (h : r ≤ 0) : clamp01 r = 0 := by
  unfold clamp01
  rw [max_eq_left]
  exact (min_le_left _ _).trans h

theorem clamp01_of_one_le {r : ℝ} (h : 1 ≤ r) : clamp01 r = 1 := by
  unfold clamp01
  rw [min_eq_right h, max_eq_right zero_le_one]

theorem clamp01_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : clamp01 r = r := by
  unfold clamp01
  rw [min_eq_left h1, max_eq_right h0]

/-! ### Elementary real-number facts -/

/-- A convex combination of two positive numbers is positive. -/
theorem convex_pos {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 < (1 - θ) * a + θ * b := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · simpa
  · have h2 : 0 < (1 - θ) * a := mul_pos (by linarith) ha
    have h3 : 0 ≤ θ * b := mul_nonneg h0 hb.le
    linarith

/-- Each `s ∈ [0, 1]` lies in one of the `n` pieces `[i/n, (i+1)/n]`, `i < n`. -/
theorem exists_piece {n : ℕ} (hn : 0 < n) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ∃ i < n, (i : ℝ) / n ≤ s ∧ s ≤ (i + 1) / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · refine ⟨n - 1, Nat.sub_lt hn one_pos, ?_, ?_⟩
    · rw [div_le_one hn']
      exact_mod_cast Nat.sub_le n 1
    · rw [le_div_iff₀ hn', one_mul]
      have : ((n - 1 : ℕ) : ℝ) + 1 = n := by
        rw [← Nat.cast_succ]
        congr 1
        omega
      linarith
  · refine ⟨⌊n * s⌋₊, ?_, ?_, ?_⟩
    · rw [Nat.floor_lt (by positivity)]
      nlinarith
    · rw [div_le_iff₀ hn', mul_comm]
      exact Nat.floor_le (by positivity)
    · rw [le_div_iff₀ hn', mul_comm]
      exact (Nat.lt_floor_add_one _).le

/-! ### Radial projection and inner products -/

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two unit vectors at distance less than `1` have positive inner product. -/
theorem inner_pos_of_norm_sub_lt_one {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ‖u - v‖ < 1) : 0 < inner ℝ u v := by
  have h1 := norm_sub_sq_real u v
  rw [hu, hv] at h1
  have h2 : ‖u - v‖ ^ 2 < 1 := by nlinarith [norm_nonneg (u - v)]
  linarith

/-- The radial projection `v ↦ ‖v‖⁻¹ • v` of `E ∖ {0}` onto the unit sphere. -/
def radialProj (v : E) : E := ‖v‖⁻¹ • v

theorem norm_radialProj {v : E} (hv : v ≠ 0) : ‖radialProj v‖ = 1 := by
  simpa [radialProj] using norm_smul_inv_norm (𝕜 := ℝ) hv

theorem radialProj_mem_sphere {v : E} (hv : v ≠ 0) : radialProj v ∈ sphere (0 : E) 1 :=
  mem_sphere_zero_iff_norm.2 (norm_radialProj hv)

theorem radialProj_of_norm_eq_one {v : E} (hv : ‖v‖ = 1) : radialProj v = v := by
  simp [radialProj, hv]

theorem continuous_radialProj_comp {X : Type*} [TopologicalSpace X] {f : X → E}
    (hf : Continuous f) (h : ∀ x, f x ≠ 0) : Continuous fun x => radialProj (f x) :=
  ((continuous_norm.comp hf).inv₀ fun x => norm_ne_zero_iff.mpr (h x)).smul hf

theorem radialProj_mem_span {W : Submodule ℝ E} {v : E} (h : v ∈ W) : radialProj v ∈ W :=
  W.smul_mem _ h

theorem mem_span_of_radialProj_mem {W : Submodule ℝ E} {v : E} (hv : v ≠ 0)
    (h : radialProj v ∈ W) : v ∈ W := by
  have := W.smul_mem ‖v‖ h
  rwa [radialProj, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul] at this

/-! ### Polygonal paths -/

/-- The polygonal path through `p 0, p 1, …, p n`, traversed at uniform speed: on the piece
`[i/n, (i+1)/n]` it is the affine segment from `p i` to `p (i+1)`. -/
def polygon (p : ℕ → E) (n : ℕ) (s : ℝ) : E :=
  p 0 + ∑ j ∈ Finset.range n, clamp01 (n * s - j) • (p (j + 1) - p j)

theorem continuous_polygon (p : ℕ → E) (n : ℕ) : Continuous (polygon p n) := by
  unfold polygon
  refine continuous_const.add (continuous_finsetSum _ fun j _ => ?_)
  exact (continuous_clamp01.comp (by fun_prop)).smul continuous_const

theorem polygon_zero (p : ℕ → E) (n : ℕ) : polygon p n 0 = p 0 := by
  unfold polygon
  rw [Finset.sum_eq_zero, add_zero]
  intro j _
  rw [clamp01_of_nonpos (by simp), zero_smul]

theorem polygon_one (p : ℕ → E) (n : ℕ) : polygon p n 1 = p n := by
  unfold polygon
  have h : ∀ j ∈ Finset.range n, clamp01 (n * 1 - j) • (p (j + 1) - p j) = p (j + 1) - p j := by
    intro j hj
    rw [Finset.mem_range] at hj
    have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    rw [clamp01_of_one_le (by linarith), one_smul]
  rw [Finset.sum_congr rfl h, Finset.sum_range_sub]
  abel

/-- On the `i`-th piece, the polygonal path is the affine segment from `p i` to `p (i+1)`. -/
theorem polygon_eq_of_mem (p : ℕ → E) {n i : ℕ} (hi : i < n) {s : ℝ} (hs : (i : ℝ) / n ≤ s)
    (hs' : s ≤ (i + 1) / n) :
    polygon p n s = p i + (n * s - i) • (p (i + 1) - p i) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le i) hi)
  have hs1 : (i : ℝ) ≤ n * s := by rwa [div_le_iff₀ hn', mul_comm] at hs
  have hs2 : n * s ≤ (i : ℝ) + 1 := by rwa [le_div_iff₀ hn', mul_comm] at hs'
  unfold polygon
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hi), Finset.sum_range_succ]
  have h1 : ∀ j ∈ Finset.range i, clamp01 (n * s - j) • (p (j + 1) - p j) = p (j + 1) - p j := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj' : (j : ℝ) + 1 ≤ i := by exact_mod_cast hj
    rw [clamp01_of_one_le (by linarith), one_smul]
  have h2 : ∀ j ∈ Finset.Ico (i + 1) n, clamp01 (n * s - j) • (p (j + 1) - p j) = 0 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hj' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hj.1
    rw [clamp01_of_nonpos (by linarith), zero_smul]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_range_sub,
    Finset.sum_const_zero, add_zero, clamp01_of_mem (by linarith) (by linarith)]
  abel

theorem polygon_mem_span (p : ℕ → E) {n i : ℕ} (hi : i < n) {s : ℝ} (hs : (i : ℝ) / n ≤ s)
    (hs' : s ≤ (i + 1) / n) :
    polygon p n s ∈ Submodule.span ℝ {p i, p (i + 1)} := by
  rw [polygon_eq_of_mem p hi hs hs', Submodule.mem_span_pair]
  refine ⟨1 - (n * s - i), n * s - i, ?_⟩
  rw [sub_smul, one_smul, smul_sub]
  abel

theorem inner_polygon_pos (p : ℕ → E) {n i : ℕ} (hi : i < n) {s : ℝ} (hs : (i : ℝ) / n ≤ s)
    (hs' : s ≤ (i + 1) / n) {v : E} (h1 : 0 < inner ℝ (p i) v) (h2 : 0 < inner ℝ (p (i + 1)) v) :
    0 < inner ℝ (polygon p n s) v := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le i) hi)
  have hs1 : (i : ℝ) ≤ n * s := by rwa [div_le_iff₀ hn', mul_comm] at hs
  have hs2 : n * s ≤ (i : ℝ) + 1 := by rwa [le_div_iff₀ hn', mul_comm] at hs'
  rw [polygon_eq_of_mem p hi hs hs', inner_add_left, real_inner_smul_left, inner_sub_left]
  have key := convex_pos h1 h2 (by linarith : 0 ≤ n * s - i) (by linarith : n * s - i ≤ 1)
  have : inner ℝ (p i) v + (n * s - i) * (inner ℝ (p (i + 1)) v - inner ℝ (p i) v)
      = (1 - (n * s - i)) * inner ℝ (p i) v + (n * s - i) * inner ℝ (p (i + 1)) v := by ring
  rw [this]
  exact key

/-! ### Subdividing a loop in the sphere -/

/-- A loop in the unit sphere admits a uniform subdivision such that on each piece
`[i/n, (i+1)/n]` it stays in the open hemisphere centered at the sample point `γ (i/n)`. -/
theorem exists_subdivision {x : sphere (0 : E) 1} (γ : Path x x) :
    ∃ n : ℕ, 0 < n ∧ ∀ i < n, ∀ s : I, (i : ℝ) / n ≤ s → (s : ℝ) ≤ (i + 1) / n →
      0 < inner ℝ (γ s : E) (γ.extend ((i : ℝ) / n) : E) := by
  have hc : Continuous fun s : I => (γ s : E) := continuous_subtype_val.comp γ.continuous
  have hu := CompactSpace.uniformContinuous_of_continuous hc
  rw [Metric.uniformContinuous_iff] at hu
  obtain ⟨ε, hε, hεu⟩ := hu 1 one_pos
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  refine ⟨m + 1, Nat.succ_pos m, fun i hi s hs hs' => ?_⟩
  have hn' : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hin : (i : ℝ) / ((m + 1 : ℕ) : ℝ) ∈ I := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    rw [div_le_one hn']
    exact_mod_cast hi.le
  rw [Path.extend_extends' γ ⟨_, hin⟩]
  apply inner_pos_of_norm_sub_lt_one (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _)
  have key := @hεu s ⟨_, hin⟩ ?_
  · rwa [dist_eq_norm] at key
  · rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    have h1 : (s : ℝ) - (i : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
      have : ((i : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) - (i : ℝ) / ((m + 1 : ℕ) : ℝ)
          = 1 / ((m : ℝ) + 1) := by
        rw [← sub_div, add_sub_cancel_left, Nat.cast_succ]
      linarith
    constructor <;> linarith

/-! ### Replacing a loop by a piecewise geodesic loop -/

/-- Every loop in the unit sphere is homotopic (relative to the base point) to a "piecewise
geodesic" loop `δ`, whose values lie in finitely many planes `span {p i, p (i+1)}`. -/
theorem exists_homotopic_piecewise_geodesic {x : sphere (0 : E) 1} (γ : Path x x) :
    ∃ (n : ℕ) (p : ℕ → E) (δ : Path x x), γ.Homotopic δ ∧
      ∀ s : I, ∃ i < n, (δ s : E) ∈ Submodule.span ℝ {p i, p (i + 1)} := by
  obtain ⟨n, hn, hsub⟩ := exists_subdivision γ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set p : ℕ → E := fun j => (γ.extend ((j : ℝ) / n) : E) with hp
  have hp_norm : ∀ j, ‖p j‖ = 1 := fun j => norm_eq_of_mem_sphere _
  have hp0 : p 0 = x := by simp [hp]
  have hpn : p n = x := by simp [hp, div_self hn'.ne']
  -- the straight-line interpolation between `γ` and the polygonal path never vanishes
  have hpos : ∀ (t : I) (s : I),
      ∃ i < n, 0 < inner ℝ ((1 - (t : ℝ)) • (γ s : E) + (t : ℝ) • polygon p n s) (p i) := by
    intro t s
    obtain ⟨i, hi, hs, hs'⟩ := exists_piece hn s.2.1 s.2.2
    refine ⟨i, hi, ?_⟩
    have h1 : 0 < inner ℝ (γ s : E) (p i) := hsub i hi s hs hs'
    have h2 : 0 < inner ℝ (polygon p n s) (p i) := by
      apply inner_polygon_pos p hi hs hs'
      · rw [real_inner_self_eq_norm_sq, hp_norm]
        norm_num
      · have hmem : ((i : ℝ) + 1) / n ∈ I := by
          refine ⟨by positivity, ?_⟩
          rw [div_le_one hn']
          exact_mod_cast hi
        have h3 := hsub i hi ⟨_, hmem⟩
          (div_le_div_of_nonneg_right (by linarith) hn'.le) le_rfl
        convert h3 using 2
        simp only [hp, Nat.cast_add, Nat.cast_one]
        exact congrArg Subtype.val (Path.extend_extends' γ ⟨_, hmem⟩)
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact convex_pos h1 h2 t.2.1 t.2.2
  set w : I × I → E := fun ts => (1 - (ts.1 : ℝ)) • (γ ts.2 : E) + (ts.1 : ℝ) • polygon p n ts.2
    with hw_def
  have hw : ∀ ts, w ts ≠ 0 := fun ts h => by
    obtain ⟨i, -, hi⟩ := hpos ts.1 ts.2
    rw [show (1 - (ts.1 : ℝ)) • (γ ts.2 : E) + (ts.1 : ℝ) • polygon p n ts.2 = w ts from rfl, h,
      inner_zero_left] at hi
    exact lt_irrefl _ hi
  have hwc : Continuous w := by
    apply Continuous.add
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))
    · exact (continuous_subtype_val.comp continuous_fst).smul
        ((continuous_polygon p n).comp (continuous_subtype_val.comp continuous_snd))
  have hw0 : ∀ s : I, w (0, s) = (γ s : E) := fun s => by simp [hw_def]
  have hw1 : ∀ s : I, w (1, s) = polygon p n s := fun s => by simp [hw_def]
  have hwt0 : ∀ t : I, w (t, 0) = (x : E) := fun t => by
    simp only [hw_def, Set.Icc.coe_zero, polygon_zero, hp0, Path.source]
    rw [← add_smul, sub_add_cancel, one_smul]
  have hwt1 : ∀ t : I, w (t, 1) = (x : E) := fun t => by
    simp only [hw_def, Set.Icc.coe_one, polygon_one, hpn, Path.target]
    rw [← add_smul, sub_add_cancel, one_smul]
  -- the homotopy in the sphere
  set H : I × I → E := fun ts => radialProj (w ts) with hH_def
  have hH1 : ∀ ts, ‖H ts‖ = 1 := fun ts => norm_radialProj (hw ts)
  have hHc : Continuous H := continuous_radialProj_comp hwc hw
  have hHx : ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere x
  have hHt0 : ∀ t : I, H (t, 0) = (x : E) := fun t => by
    change radialProj (w (t, 0)) = (x : E)
    rw [hwt0, radialProj_of_norm_eq_one hHx]
  have hHt1 : ∀ t : I, H (t, 1) = (x : E) := fun t => by
    change radialProj (w (t, 1)) = (x : E)
    rw [hwt1, radialProj_of_norm_eq_one hHx]
  have hH0 : ∀ s : I, H (0, s) = (γ s : E) := fun s => by
    change radialProj (w (0, s)) = (γ s : E)
    rw [hw0, radialProj_of_norm_eq_one (norm_eq_of_mem_sphere (γ s))]
  let δ : Path x x :=
    { toFun := fun s => ⟨H (1, s), mem_sphere_zero_iff_norm.2 (hH1 _)⟩
      continuous_toFun := (hHc.comp (continuous_const.prodMk continuous_id)).subtype_mk _
      source' := Subtype.ext (hHt0 1)
      target' := Subtype.ext (hHt1 1) }
  refine ⟨n, p, δ, ⟨?_⟩, ?_⟩
  · exact
      { toFun := fun ts => ⟨H ts, mem_sphere_zero_iff_norm.2 (hH1 ts)⟩
        continuous_toFun := hHc.subtype_mk _
        map_zero_left := fun s => Subtype.ext (hH0 s)
        map_one_left := fun s => rfl
        prop' := fun t s hs => by
          rcases hs with rfl | rfl
          · exact Subtype.ext ((hHt0 t).trans (congrArg Subtype.val γ.source.symm))
          · exact Subtype.ext ((hHt1 t).trans (congrArg Subtype.val γ.target.symm)) }
  · intro s
    obtain ⟨i, hi, hs, hs'⟩ := exists_piece hn s.2.1 s.2.2
    refine ⟨i, hi, ?_⟩
    change radialProj (w (1, s)) ∈ _
    rw [hw1]
    exact radialProj_mem_span (polygon_mem_span p hi hs hs')

end InnerProduct

/-! ### A finite union of planes misses a point of the sphere -/

section Avoid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In dimension at least `3`, the span of two vectors is a proper subspace. -/
theorem span_pair_ne_top (h3 : 3 ≤ finrank ℝ E) (a b : E) : Submodule.span ℝ {a, b} ≠ ⊤ := by
  intro htop
  have h1 : finrank ℝ (Submodule.span ℝ ({a, b} : Set E)) ≤ 2 := by
    classical
    refine (finrank_span_le_card ({a, b} : Set E)).trans ?_
    simp only [Set.toFinset_insert, Set.toFinset_singleton]
    exact Finset.card_le_two
  rw [htop, finrank_top] at h1
  omega

variable [FiniteDimensional ℝ E]

/-- A finite union of planes in a space of dimension at least `3` has empty interior. -/
theorem interior_biUnion_span_pair_eq_empty (h3 : 3 ≤ finrank ℝ E) (p : ℕ → E) (n : ℕ) :
    interior (⋃ i ∈ Finset.range n, (Submodule.span ℝ {p i, p (i + 1)} : Set E)) = ∅ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert,
      interior_union_isClosed_of_interior_empty (Submodule.closed_of_finiteDimensional _) ih]
    by_contra h
    exact span_pair_ne_top h3 (p n) (p (n + 1))
      ((Submodule.span ℝ _).eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.2 h))

/-- A finite union of planes in a space of dimension at least `3` misses some vector. -/
theorem exists_notMem_span_pair (h3 : 3 ≤ finrank ℝ E) (p : ℕ → E) (n : ℕ) :
    ∃ q : E, ∀ i < n, q ∉ Submodule.span ℝ {p i, p (i + 1)} := by
  by_contra hcon
  push Not at hcon
  have huniv : (⋃ i ∈ Finset.range n, (Submodule.span ℝ {p i, p (i + 1)} : Set E)) = univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨i, hi, hq⟩ := hcon q
    exact Set.mem_biUnion (Finset.mem_range.2 hi) hq
  have h := interior_biUnion_span_pair_eq_empty h3 p n
  rw [huniv, interior_univ] at h
  exact (Set.nonempty_iff_ne_empty.1 ⟨0, Set.mem_univ 0⟩) h

/-- A finite union of planes in a space of dimension at least `3` misses some point of the unit
sphere. -/
theorem exists_sphere_notMem_span_pair (h3 : 3 ≤ finrank ℝ E) (p : ℕ → E) (n : ℕ) :
    ∃ q : sphere (0 : E) 1, ∀ i < n, (q : E) ∉ Submodule.span ℝ {p i, p (i + 1)} := by
  obtain ⟨q₀, hq₀⟩ := exists_notMem_span_pair h3 p (n + 1)
  have hne : q₀ ≠ 0 := fun h => hq₀ 0 (Nat.succ_pos n) (h ▸ Submodule.zero_mem _)
  refine ⟨⟨radialProj q₀, radialProj_mem_sphere hne⟩, fun i hi h => ?_⟩
  exact hq₀ i (Nat.lt_succ_of_lt hi) (mem_span_of_radialProj_mem hne h)

end Avoid

/-! ### The sphere minus a point is simply connected -/

/-- The unit sphere of `ℝᵏ⁺¹` minus a point is homeomorphic to `ℝᵏ` (stereographic projection). -/
def sphereComplSingletonHomeomorph {k : ℕ}
    (q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    ({q}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) ≃ₜ EuclideanSpace ℝ (Fin k) :=
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  ((Homeomorph.setCongr (stereographic'_source q).symm).trans
    (stereographic' k q).toHomeomorphSourceTarget).trans
    ((Homeomorph.setCongr (stereographic'_target q)).trans (Homeomorph.Set.univ _))

/-- The unit sphere of `ℝᵏ⁺¹` minus a point is contractible. -/
theorem contractibleSpace_sphere_compl_singleton {k : ℕ}
    (q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    ContractibleSpace ({q}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) :=
  (sphereComplSingletonHomeomorph q).contractibleSpace

/-- The unit sphere of `ℝᵏ⁺¹` minus a point is simply connected. -/
theorem isSimplyConnected_sphere_compl_singleton {k : ℕ}
    (q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    IsSimplyConnected ({q}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) := by
  have := contractibleSpace_sphere_compl_singleton q
  exact SimplyConnectedSpace.ofContractible _

/-! ### Main theorem -/

/-- The unit sphere `Sᵏ ⊆ ℝᵏ⁺¹` is simply connected for `k ≥ 2`. -/
theorem simplyConnectedSpace_sphere_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨?_, fun x γ => ?_⟩
  · rw [← isPathConnected_iff_pathConnectedSpace]
    refine isPathConnected_sphere ?_ 0 zero_le_one
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < k + 1)
  · obtain ⟨n, p, δ, hγδ, hδ⟩ := exists_homotopic_piecewise_geodesic γ
    have h3 : 3 ≤ finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) := by
      rw [finrank_euclideanSpace_fin]
      omega
    obtain ⟨q, hq⟩ := exists_sphere_notMem_span_pair h3 p n
    have hδq : ∀ s, δ s ∈ ({q}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) := by
      intro s hs
      obtain ⟨i, hi, hmem⟩ := hδ s
      rw [Set.mem_singleton_iff] at hs
      rw [hs] at hmem
      exact hq i hi hmem
    obtain ⟨F, -⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp
      (isSimplyConnected_sphere_compl_singleton q)).2 x δ hδq
    exact hγδ.trans ⟨F⟩

end

end PoincareHighDim
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# General position for maps of the square into `ℝⁿ`, `n ≥ 3`, and chart cutoffs

This module collects the analytic ingredients used to push a null-homotopy of a loop off the
centre of a chart ball (`Submission.Topology.Connectivity.PushOff`).

## Sard-type avoidance

* `exists_differentiable_near`: every continuous map `I × I → ℝⁿ` is uniformly approximable by
  the restriction of a differentiable map `ℝ × ℝ → ℝⁿ` (Stone–Weierstrass on the square,
  applied coordinatewise to the subalgebra `diffSubalgebra` of restrictions of differentiable
  functions).
* `exists_notMem_range_of_differentiable`: the range of a differentiable map `ℝ × ℝ → ℝⁿ`,
  `n ≥ 3`, has dense complement (its Hausdorff dimension is at most `2 < n`,
  `Differentiable.dense_compl_range_of_finrank_lt_finrank`), so it misses points arbitrarily
  close to `0`.
* `exists_continuous_near_avoiding`: the interface consumed by the push-off lemma: a small
  continuous displacement `g` of a continuous `f : I × I → ℝⁿ` together with a small vector `d`
  with `g z ≠ d` for all `z`.

## Chart cutoffs

* `chartCutoff φ c a b : M → ℝ`: the radial cutoff read through the chart `φ`, equal to `1` on
  `‖φ x - c‖ ≤ a`, to `0` on `‖φ x - c‖ ≥ b` and off `φ.source`, and continuous on all of `M`
  when `closedBall c b ⊆ φ.target` and `M` is Hausdorff (`chartCutoff_continuous`).
* `continuous_chartCutoff_smul`: the cutoff chart vector field `x ↦ κ x • (φ x - c)` is
  continuous on `M`.
-/

namespace PoincareHighDim

open Metric Set unitInterval Module Topology Filter

/-! ### Stone–Weierstrass approximation on the square -/

/-- Continuous functions on `I × I` that are restrictions of differentiable functions on
`ℝ × ℝ`. -/
def diffSubalgebra : Subalgebra ℝ C(I × I, ℝ) where
  carrier := {g | ∃ G : ℝ × ℝ → ℝ, ContDiff ℝ 1 G ∧
    ∀ z : I × I, g z = G ((z.1 : ℝ), (z.2 : ℝ))}
  mul_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨F * G, hF.mul hG, fun z => by simp [hf z, hg z]⟩
  add_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨F + G, hF.add hG, fun z => by simp [hf z, hg z]⟩
  algebraMap_mem' r := ⟨fun _ => r, contDiff_const, fun z => rfl⟩

/-- The coordinate functions separate the points of the square. -/
theorem diffSubalgebra_separatesPoints : diffSubalgebra.SeparatesPoints := by
  intro z w hzw
  by_cases h1 : (z.1 : ℝ) = w.1
  · have h2 : (z.2 : ℝ) ≠ w.2 := by
      intro h2
      exact hzw (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
    refine ⟨fun z : I × I => (z.2 : ℝ), ⟨⟨fun z : I × I => (z.2 : ℝ), by fun_prop⟩,
      ⟨Prod.snd, contDiff_snd, fun z => rfl⟩, rfl⟩, h2⟩
  · refine ⟨fun z : I × I => (z.1 : ℝ), ⟨⟨fun z : I × I => (z.1 : ℝ), by fun_prop⟩,
      ⟨Prod.fst, contDiff_fst, fun z => rfl⟩, rfl⟩, h1⟩

/-- Real-valued continuous functions on the square are uniformly approximable by restrictions
of differentiable functions on the plane (Stone–Weierstrass). -/
theorem exists_differentiable_near_real {f : I × I → ℝ} (hf : Continuous f) {ε : ℝ}
    (hε : 0 < ε) : ∃ G : ℝ × ℝ → ℝ, ContDiff ℝ 1 G ∧
      ∀ z : I × I, |G ((z.1 : ℝ), (z.2 : ℝ)) - f z| < ε := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    diffSubalgebra diffSubalgebra_separatesPoints f hf ε hε
  obtain ⟨G, hG, hgG⟩ := g.2
  refine ⟨G, hG, fun z => ?_⟩
  have := hg z
  rw [Real.norm_eq_abs, hgG z] at this
  exact this

/-- Vector-valued version of `exists_differentiable_near_real`. -/
theorem exists_differentiable_near {n : ℕ} {f : I × I → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ℝ × ℝ → EuclideanSpace ℝ (Fin n), ContDiff ℝ 1 G ∧
      ∀ z : I × I, ‖G ((z.1 : ℝ), (z.2 : ℝ)) - f z‖ < ε := by
  have hε' : 0 < ε / (n + 1) := by positivity
  have hcomp : ∀ i : Fin n, ∃ G : ℝ × ℝ → ℝ, ContDiff ℝ 1 G ∧
      ∀ z : I × I, |G ((z.1 : ℝ), (z.2 : ℝ)) - f z i| < ε / (n + 1) := fun i =>
    exists_differentiable_near_real (by fun_prop) hε'
  choose G hG hGf using hcomp
  refine ⟨fun x => WithLp.toLp 2 (fun i => G i x), ?_, fun z => ?_⟩
  · exact contDiff_euclidean.2 fun i => hG i
  · show ‖WithLp.toLp 2 (fun i => G i ((z.1 : ℝ), (z.2 : ℝ))) - f z‖ < ε
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i, ‖(WithLp.toLp 2 (fun i => G i ((z.1 : ℝ), (z.2 : ℝ))) - f z) i‖ ^ 2
        ≤ ∑ _i : Fin n, (ε / (n + 1)) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have := hGf i z
      simp only [PiLp.sub_apply, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this.le 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    refine (Real.sqrt_le_sqrt hsum).trans_lt ?_
    rw [Real.sqrt_lt' hε, div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hε2 : 0 < ε ^ 2 := by positivity
    nlinarith [mul_nonneg hε2.le (sq_nonneg (n : ℝ)), mul_nonneg hε2.le hn, hε2]

/-! ### Sard-type avoidance via Hausdorff dimension -/

/-- The image of `I × I` under a differentiable map `ℝ × ℝ → ℝⁿ`, `n ≥ 3`, misses points
arbitrarily close to `0`: the range has Hausdorff dimension at most `2 < n`, hence dense
complement. -/
theorem exists_notMem_range_of_differentiable {n : ℕ} (hn : 3 ≤ n)
    {G : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} (hG : ContDiff ℝ 1 G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : EuclideanSpace ℝ (Fin n), ‖d‖ < δ ∧ ∀ z : I × I, G ((z.1 : ℝ), (z.2 : ℝ)) ≠ d := by
  have hlt : finrank ℝ (ℝ × ℝ) < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]; omega
  obtain ⟨d, hdG, hd⟩ := (hG.dense_compl_range_of_finrank_lt_finrank hlt).exists_mem_open
    isOpen_ball (nonempty_ball.2 hδ : (ball (0 : EuclideanSpace ℝ (Fin n)) δ).Nonempty)
  exact ⟨d, mem_ball_zero_iff.1 hd, fun z hz => hdG ⟨_, hz⟩⟩

/-- The interface consumed by the push-off lemma: a small continuous displacement `g` of a
continuous map `f : I × I → ℝⁿ` (`n ≥ 3`) missing a point `d` near the origin. -/
theorem exists_continuous_near_avoiding {n : ℕ} (hn : 3 ≤ n)
    {f : I × I → EuclideanSpace ℝ (Fin n)} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : I × I → EuclideanSpace ℝ (Fin n)) (d : EuclideanSpace ℝ (Fin n)),
      Continuous g ∧ ‖d‖ < ε ∧ (∀ z, ‖g z - f z‖ < ε) ∧ ∀ z, g z ≠ d := by
  obtain ⟨G, hG, hGf⟩ := exists_differentiable_near hf hε
  obtain ⟨d, hd, hdG⟩ := exists_notMem_range_of_differentiable hn hG hε
  exact ⟨fun z => G ((z.1 : ℝ), (z.2 : ℝ)), d, hG.continuous.comp (by fun_prop), hd, hGf, hdG⟩

/-! ### Chart cutoffs -/

variable {n : ℕ} {M : Type*} [TopologicalSpace M]

/-- Radial cutoff read through a chart: `1` on `‖φ x - c‖ ≤ a`, `0` on `‖φ x - c‖ ≥ b` and off
the chart source. -/
noncomputable def chartCutoff (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (a b : ℝ) : M → ℝ :=
  φ.source.indicator fun x => clamp01 ((b - ‖φ x - c‖) / (b - a))

variable {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)}
  {a b : ℝ}

theorem chartCutoff_of_mem {x : M} (hx : x ∈ φ.source) :
    chartCutoff φ c a b x = clamp01 ((b - ‖φ x - c‖) / (b - a)) :=
  Set.indicator_of_mem hx _

theorem chartCutoff_of_notMem {x : M} (hx : x ∉ φ.source) : chartCutoff φ c a b x = 0 :=
  Set.indicator_of_notMem hx _

theorem chartCutoff_eq_one (hab : a < b) {x : M} (hx : x ∈ φ.source) (h : ‖φ x - c‖ ≤ a) :
    chartCutoff φ c a b x = 1 := by
  rw [chartCutoff_of_mem hx, clamp01_of_one_le]
  rw [le_div_iff₀ (by linarith)]; linarith

theorem chartCutoff_eq_zero (hab : a < b) {x : M} (h : x ∉ φ.source ∨ b ≤ ‖φ x - c‖) :
    chartCutoff φ c a b x = 0 := by
  rcases h with h | h
  · exact chartCutoff_of_notMem h
  · by_cases hx : x ∈ φ.source
    · rw [chartCutoff_of_mem hx, clamp01_of_nonpos]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · exact chartCutoff_of_notMem hx

theorem chartCutoff_mem_Icc (x : M) : chartCutoff φ c a b x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ φ.source
  · rw [chartCutoff_of_mem hx]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  · rw [chartCutoff_of_notMem hx]; exact ⟨le_rfl, zero_le_one⟩

theorem lt_of_chartCutoff_pos (hab : a < b) {x : M} (h : 0 < chartCutoff φ c a b x) :
    x ∈ φ.source ∧ ‖φ x - c‖ < b := by
  by_contra hcon
  rw [not_and_or, not_lt] at hcon
  rw [chartCutoff_eq_zero hab hcon] at h
  exact lt_irrefl _ h

theorem lt_of_chartCutoff_lt_one (hab : a < b) {x : M} (hx : x ∈ φ.source)
    (h : chartCutoff φ c a b x < 1) : a < ‖φ x - c‖ := by
  by_contra hcon
  rw [chartCutoff_eq_one hab hx (not_lt.1 hcon)] at h
  exact lt_irrefl _ h

/-- The closed chart ball is closed in `M`: it is the image of a compact set under the
continuous map `φ.symm`, and `M` is Hausdorff. -/
theorem isClosed_symm_image_closedBall [T2Space M] (hsub : closedBall c b ⊆ φ.target) :
    IsClosed (φ.symm '' closedBall c b) :=
  ((isCompact_closedBall c b).image_of_continuousOn (φ.continuousOn_symm.mono hsub)).isClosed

/-- The chart cutoff is continuous on all of `M`. -/
theorem chartCutoff_continuous [T2Space M] (hab : a < b) (hsub : closedBall c b ⊆ φ.target) :
    Continuous (chartCutoff φ c a b) := by
  refine continuous_of_cover_nhds (s := fun i : Bool => if i then φ.source
    else (φ.symm '' closedBall c b)ᶜ) (fun x => ?_) (fun i => ?_)
  · by_cases hx : x ∈ φ.source
    · exact ⟨true, by simpa using φ.open_source.mem_nhds hx⟩
    · refine ⟨false, ?_⟩
      simp only [Bool.false_eq_true, ite_false]
      refine (isClosed_symm_image_closedBall hsub).isOpen_compl.mem_nhds ?_
      rintro ⟨y, hy, rfl⟩
      exact hx (φ.map_target (hsub hy))
  · cases i with
    | true =>
      simp only [ite_true]
      refine ContinuousOn.congr (f := fun x => clamp01 ((b - ‖φ x - c‖) / (b - a))) ?_
        fun x hx => chartCutoff_of_mem hx
      exact continuous_clamp01.comp_continuousOn
        ((continuousOn_const.sub ((φ.continuousOn.sub continuousOn_const).norm)).div_const _)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine ContinuousOn.congr (f := fun _ => (0 : ℝ)) continuousOn_const fun x hx => ?_
      by_cases hs : x ∈ φ.source
      · refine chartCutoff_eq_zero hab (Or.inr (not_lt.1 fun hlt => hx ⟨φ x, ?_, φ.left_inv hs⟩))
        rw [mem_closedBall_iff_norm]; exact hlt.le
      · exact chartCutoff_of_notMem hs

/-- The cutoff chart vector field `x ↦ κ x • (φ x - c)` is continuous on all of `M`. -/
theorem continuous_chartCutoff_smul [T2Space M] (hab : a < b) (hsub : closedBall c b ⊆ φ.target) :
    Continuous fun x => chartCutoff φ c a b x • (φ x - c) := by
  refine continuous_of_cover_nhds (s := fun i : Bool => if i then φ.source
    else (φ.symm '' closedBall c b)ᶜ) (fun x => ?_) (fun i => ?_)
  · by_cases hx : x ∈ φ.source
    · exact ⟨true, by simpa using φ.open_source.mem_nhds hx⟩
    · refine ⟨false, ?_⟩
      simp only [Bool.false_eq_true, ite_false]
      refine (isClosed_symm_image_closedBall hsub).isOpen_compl.mem_nhds ?_
      rintro ⟨y, hy, rfl⟩
      exact hx (φ.map_target (hsub hy))
  · cases i with
    | true =>
      simp only [ite_true]
      exact ((chartCutoff_continuous hab hsub).continuousOn).smul
        (φ.continuousOn.sub continuousOn_const)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine ContinuousOn.congr (f := fun _ => (0 : EuclideanSpace ℝ (Fin n))) continuousOn_const
        fun x hx => ?_
      by_cases hs : x ∈ φ.source
      · rw [chartCutoff_eq_zero hab (Or.inr (not_lt.1 fun hlt => hx ⟨φ x, ?_, φ.left_inv hs⟩)),
          zero_smul]
        rw [mem_closedBall_iff_norm]; exact hlt.le
      · rw [chartCutoff_of_notMem hs, zero_smul]

end PoincareHighDim
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Pushing maps of the square off chart disks

Let `M` be a Hausdorff space with an `ℝⁿ`-chart `φ`, `n ≥ 3`, and let `closedBall c R` be a
closed ball inside `φ.target`.  We show that every continuous map `F : I × I → M` can be
modified, only on the preimage of the open chart ball `φ.symm '' ball c R`, into a continuous
map that misses the centre `φ.symm c` and still maps that preimage into the open ball
(`exists_push_off_center`).  Composing with the radial retraction of the punctured closed ball
onto its boundary sphere (`exists_chartBall_retraction`) then pushes `F` off the whole open ball
(`IsChartDisk.exists_push_off`), and doing this for two disjoint chart disks pushes `F` into
the complement of both open disks (`exists_push_off_two`).

## The push-off construction

Write `H := φ ∘ F` on the preimage of the ball.  With the cutoffs `κ := chartCutoff φ c (R/4)
(R/2)` and `μ := chartCutoff φ c (R/2) (3R/4)`, the map `f z := μ (F z) • (φ (F z) - c)` is
continuous on the square (`continuous_chartCutoff_smul`), so by `exists_continuous_near_avoiding`
there are a continuous `g` with `‖g - f‖ < R/8` and a vector `d` with `‖d‖ < R/8` and `g z ≠ d`
for all `z`.  The blend `H' := (1 - λ) • (φ ∘ F) + λ • (c + g - d)`, `λ := κ ∘ F`, agrees with
`φ ∘ F` where `λ = 0`, equals `c + g - d ≠ c` where `λ = 1`, and on the transition annulus
(`R/4 < ‖φ (F z) - c‖ < R/2`, where `μ = 1` and `f = φ ∘ F - c`) satisfies
`‖H' - φ ∘ F‖ ≤ ‖g - f‖ + ‖d‖ < R/4`, hence stays inside the ball and away from `c`.  The
modified map is `φ.symm ∘ H'` on the preimage of the open ball and `F` elsewhere; the two
pieces agree on the frontier (where `‖φ (F z) - c‖ = R` and `λ = 0`), so `continuous_if`
applies.
-/

namespace PoincareHighDim

open Metric Set unitInterval Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M]

/-- **Push-off from the centre of a chart ball.**  A continuous map of the square into `M` can
be modified on the preimage of the open chart ball `φ.symm '' ball c R` (and only there) so
that it misses the centre `φ.symm c`, while the preimage of the open ball is still mapped into
the open ball. -/
theorem exists_push_off_center [T2Space M] (hn : 3 ≤ n)
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) {c : EuclideanSpace ℝ (Fin n)}
    {R : ℝ} (hR : 0 < R) (hsub : closedBall c R ⊆ φ.target) {F : I × I → M}
    (hF : Continuous F) :
    ∃ F' : I × I → M, Continuous F' ∧ (∀ z, F' z ≠ φ.symm c) ∧
      (∀ z, ¬ (F z ∈ φ.source ∧ ‖φ (F z) - c‖ < R) → F' z = F z) ∧
      (∀ z, F z ∈ φ.source ∧ ‖φ (F z) - c‖ < R → F' z ∈ φ.source ∧ ‖φ (F' z) - c‖ < R) := by
  classical
  have h14 : R / 4 < R / 2 := by linarith
  have h24 : R / 2 < 3 * R / 4 := by linarith
  have hsub2 : closedBall c (R / 2) ⊆ φ.target :=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  have hsub3 : closedBall c (3 * R / 4) ⊆ φ.target :=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  have hball : ball c R ⊆ φ.target := ball_subset_closedBall.trans hsub
  have hc : c ∈ φ.target := hsub (mem_closedBall_self hR.le)
  -- the two cutoffs and the cutoff chart vector field
  set κ : M → ℝ := chartCutoff φ c (R / 4) (R / 2) with hκ
  set μ : M → ℝ := chartCutoff φ c (R / 2) (3 * R / 4) with hμ
  have hf : Continuous fun z : I × I => μ (F z) • (φ (F z) - c) :=
    (continuous_chartCutoff_smul h24 hsub3).comp hF
  obtain ⟨g, d, hg, hd, hgf, hgd⟩ :=
    exists_continuous_near_avoiding hn hf (ε := R / 8) (by linarith)
  set f : I × I → EuclideanSpace ℝ (Fin n) := fun z => μ (F z) • (φ (F z) - c) with hf_def
  set lam : I × I → ℝ := fun z => κ (F z) with hlam
  have hlamc : Continuous lam := (chartCutoff_continuous h14 hsub2).comp hF
  set H : I × I → EuclideanSpace ℝ (Fin n) :=
    fun z => (1 - lam z) • φ (F z) + lam z • (c + g z - d) with hH
  have hHz : ∀ z, H z = (1 - lam z) • φ (F z) + lam z • (c + g z - d) := fun z => rfl
  -- basic facts about `λ`
  have hlam01 : ∀ z, lam z ∈ Icc (0 : ℝ) 1 := fun z => chartCutoff_mem_Icc (F z)
  have hlam_pos : ∀ z, 0 < lam z → F z ∈ φ.source ∧ ‖φ (F z) - c‖ < R / 2 :=
    fun z h => lt_of_chartCutoff_pos h14 h
  have hf_eq : ∀ z, 0 < lam z → f z = φ (F z) - c := by
    intro z h
    have hμ1 : μ (F z) = 1 := chartCutoff_eq_one h24 (hlam_pos z h).1 (hlam_pos z h).2.le
    show μ (F z) • (φ (F z) - c) = φ (F z) - c
    rw [hμ1, one_smul]
  -- the three algebraic identities for `H`
  have hH_zero : ∀ z, lam z = 0 → H z = φ (F z) := by
    intro z h
    rw [hHz, h]; simp
  have hH_one : ∀ z, lam z = 1 → H z - c = g z - d := by
    intro z h
    rw [hHz, h]
    simp only [sub_self, zero_smul, one_smul, zero_add]
    abel
  have hH_sub : ∀ z, 0 < lam z → H z - φ (F z) = lam z • (g z - f z - d) := by
    intro z h
    rw [hHz, hf_eq z h]
    module
  -- the key estimate on the transition annulus and inside
  have hHnorm : ∀ z, 0 < lam z → ‖H z - φ (F z)‖ < R / 4 := by
    intro z h
    rw [hH_sub z h, norm_smul, Real.norm_of_nonneg (hlam01 z).1]
    have h1 : ‖g z - f z - d‖ < R / 4 :=
      (norm_sub_le _ _).trans_lt (by linarith [hgf z, hd])
    calc lam z * ‖g z - f z - d‖ ≤ ‖g z - f z - d‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (hlam01 z).2
      _ < R / 4 := h1
  -- on the preimage of the open ball, `H` stays in the open ball and misses the centre
  have hHball : ∀ z, F z ∈ φ.source ∧ ‖φ (F z) - c‖ < R → ‖H z - c‖ < R ∧ H z ≠ c := by
    intro z hz
    rcases (hlam01 z).1.lt_or_eq with hpos | hzero
    · have hsub' := hHnorm z hpos
      have hFz := hlam_pos z hpos
      refine ⟨?_, ?_⟩
      · calc ‖H z - c‖ = ‖(H z - φ (F z)) + (φ (F z) - c)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖H z - φ (F z)‖ + ‖φ (F z) - c‖ := norm_add_le _ _
          _ < R := by linarith
      · rcases (hlam01 z).2.lt_or_eq with hlt | heq
        · have h14' : R / 4 < ‖φ (F z) - c‖ := lt_of_chartCutoff_lt_one h14 hFz.1 hlt
          intro hHc
          rw [hHc, norm_sub_rev] at hsub'
          linarith
        · have h1 := hH_one z heq
          intro hHc
          rw [hHc, sub_self] at h1
          exact hgd z (sub_eq_zero.1 h1.symm)
    · have hHz' := hH_zero z hzero.symm
      refine ⟨by rw [hHz']; exact hz.2, ?_⟩
      rw [hHz']
      intro hφc
      have hκ1 : κ (F z) = 1 :=
        chartCutoff_eq_one h14 hz.1 (by rw [hφc, sub_self, norm_zero]; linarith)
      have : lam z = κ (F z) := rfl
      rw [this, hκ1] at hzero
      exact zero_ne_one hzero
  have hHtarget : ∀ z, F z ∈ φ.source ∧ ‖φ (F z) - c‖ < R → H z ∈ φ.target := fun z hz =>
    hball (mem_ball_iff_norm.2 (hHball z hz).1)
  -- the set where we modify `F` is open, and its closure lies in the closed chart ball
  set S : Set (I × I) := {z | F z ∈ φ.source ∧ ‖φ (F z) - c‖ < R} with hS
  have hSopen : IsOpen S := by
    have : S = F ⁻¹' (φ.symm '' ball c R) := by
      ext z
      simp only [hS, mem_ofPred_eq, mem_preimage, φ.symm_image_eq_source_inter_preimage hball,
        mem_inter_iff, mem_ball_iff_norm]
    rw [this]
    exact (φ.isOpen_image_symm_of_subset_target isOpen_ball hball).preimage hF
  have hcl : closure S ⊆ F ⁻¹' (φ.symm '' closedBall c R) := by
    refine closure_minimal (fun z hz => ⟨φ (F z), ?_, φ.left_inv hz.1⟩)
      ((isClosed_symm_image_closedBall hsub).preimage hF)
    rw [mem_closedBall_iff_norm]; exact hz.2.le
  have hcl' : ∀ z ∈ closure S, F z ∈ φ.source ∧ ‖φ (F z) - c‖ ≤ R := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hcl hz
    have hyt : y ∈ φ.target := hsub hy
    refine ⟨hyz ▸ φ.map_target hyt, ?_⟩
    rw [← hyz, φ.right_inv hyt, ← mem_closedBall_iff_norm]; exact hy
  -- on the frontier of `S`, `λ = 0` and `φ.symm (H z) = F z`
  have hfront : ∀ z ∈ frontier S, φ.symm (H z) = F z := by
    intro z hz
    rw [hSopen.frontier_eq] at hz
    obtain ⟨hz1, hz2⟩ := hz
    obtain ⟨hzs, hzR⟩ := hcl' z hz1
    have hR' : ‖φ (F z) - c‖ = R := le_antisymm hzR (not_lt.1 fun h => hz2 ⟨hzs, h⟩)
    have hlam0 : lam z = 0 := chartCutoff_eq_zero h14 (Or.inr (by rw [hR']; linarith))
    rw [hH_zero z hlam0, φ.left_inv hzs]
  -- continuity of `φ.symm ∘ H` on the closure of `S`
  have hHcont : ContinuousOn H (closure S) := by
    have hFc : ContinuousOn (fun z => φ (F z)) (closure S) :=
      φ.continuousOn.comp hF.continuousOn fun z hz => (hcl' z hz).1
    exact ((continuousOn_const.sub hlamc.continuousOn).smul hFc).add
      (hlamc.continuousOn.smul ((continuousOn_const.add hg.continuousOn).sub continuousOn_const))
  have hHmaps : MapsTo H (closure S) φ.target := by
    intro z hz
    by_cases hzS : z ∈ S
    · exact hHtarget z hzS
    · obtain ⟨hzs, hzR⟩ := hcl' z hz
      have hR' : ‖φ (F z) - c‖ = R := le_antisymm hzR (not_lt.1 fun h => hzS ⟨hzs, h⟩)
      have hlam0 : lam z = 0 := chartCutoff_eq_zero h14 (Or.inr (by rw [hR']; linarith))
      rw [hH_zero z hlam0]
      exact φ.map_source hzs
  have hsymmH : ContinuousOn (fun z => φ.symm (H z)) (closure S) :=
    φ.continuousOn_symm.comp hHcont hHmaps
  -- the modified map
  refine ⟨fun z => if F z ∈ φ.source ∧ ‖φ (F z) - c‖ < R then φ.symm (H z) else F z,
    ?_, ?_, ?_, ?_⟩
  · exact continuous_if hfront hsymmH hF.continuousOn
  · intro z hz
    by_cases hzS : F z ∈ φ.source ∧ ‖φ (F z) - c‖ < R
    · dsimp only at hz
      rw [if_pos hzS] at hz
      have h1 := congrArg φ hz
      rw [φ.right_inv (hHtarget z hzS), φ.right_inv hc] at h1
      exact (hHball z hzS).2 h1
    · dsimp only at hz
      rw [if_neg hzS] at hz
      refine hzS ⟨hz ▸ φ.map_target hc, ?_⟩
      rw [hz, φ.right_inv hc, sub_self, norm_zero]; exact hR
  · intro z hz
    exact if_neg hz
  · intro z hz
    dsimp only
    rw [if_pos hz]
    refine ⟨φ.map_target (hHtarget z hz), ?_⟩
    rw [φ.right_inv (hHtarget z hz)]
    exact (hHball z hz).1

/-- **Radial retraction of the punctured chart ball.**  There is a map `r : M → M`, continuous
away from the centre `φ.symm c`, which is the identity outside the open chart ball and
retracts the punctured open ball onto the boundary sphere `‖φ x - c‖ = R`. -/
theorem exists_chartBall_retraction [T2Space M]
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) {c : EuclideanSpace ℝ (Fin n)}
    {R : ℝ} (hR : 0 < R) (hsub : closedBall c R ⊆ φ.target) :
    ∃ r : M → M, ContinuousOn r {φ.symm c}ᶜ ∧
      (∀ x, ¬ (x ∈ φ.source ∧ ‖φ x - c‖ < R) → r x = x) ∧
      (∀ x, x ≠ φ.symm c → x ∈ φ.source ∧ ‖φ x - c‖ < R →
        r x ∈ φ.source ∧ ‖φ (r x) - c‖ = R) := by
  classical
  have hball : ball c R ⊆ φ.target := ball_subset_closedBall.trans hsub
  have hc : c ∈ φ.target := hsub (mem_closedBall_self hR.le)
  -- the radial projection onto the sphere of radius `R`
  set ρ : M → EuclideanSpace ℝ (Fin n) := fun x => c + R • radialProj (φ x - c) with hρ
  have hρnorm : ∀ x, φ x - c ≠ 0 → ‖ρ x - c‖ = R := by
    intro x hx
    show ‖c + R • radialProj (φ x - c) - c‖ = R
    rw [add_sub_cancel_left, norm_smul, norm_radialProj hx, Real.norm_of_nonneg hR.le, mul_one]
  have hρtarget : ∀ x, φ x - c ≠ 0 → ρ x ∈ φ.target := fun x hx =>
    hsub (mem_closedBall_iff_norm.2 (hρnorm x hx).le)
  -- points of the source other than the centre have `φ x ≠ c`
  have hne : ∀ x, x ≠ φ.symm c → x ∈ φ.source → φ x - c ≠ 0 := by
    intro x hx hxs h
    apply hx
    rw [← φ.left_inv hxs, sub_eq_zero.1 h]
  -- the set where we modify the identity
  set S : Set M := {x | x ∈ φ.source ∧ ‖φ x - c‖ < R} with hS
  have hSopen : IsOpen S := by
    have : S = φ.symm '' ball c R := by
      ext x
      simp only [hS, mem_ofPred_eq, φ.symm_image_eq_source_inter_preimage hball, mem_inter_iff,
        mem_preimage, mem_ball_iff_norm]
    rw [this]
    exact φ.isOpen_image_symm_of_subset_target isOpen_ball hball
  have hcl : closure S ⊆ φ.symm '' closedBall c R := by
    refine closure_minimal (fun x hx => ⟨φ x, ?_, φ.left_inv hx.1⟩)
      (isClosed_symm_image_closedBall hsub)
    rw [mem_closedBall_iff_norm]; exact hx.2.le
  have hcl' : ∀ x ∈ closure S, x ∈ φ.source ∧ ‖φ x - c‖ ≤ R := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hcl hx
    have hyt : y ∈ φ.target := hsub hy
    refine ⟨hyx ▸ φ.map_target hyt, ?_⟩
    rw [← hyx, φ.right_inv hyt, ← mem_closedBall_iff_norm]; exact hy
  refine ⟨fun x => if x ∈ φ.source ∧ ‖φ x - c‖ < R then φ.symm (ρ x) else x, ?_, ?_, ?_⟩
  · refine ContinuousOn.if ?_ ?_ continuousOn_id
    · -- on the frontier, `‖φ x - c‖ = R` and the radial projection is the identity
      rintro x ⟨hxc, hxf⟩
      rw [hSopen.frontier_eq] at hxf
      obtain ⟨hx1, hx2⟩ := hxf
      obtain ⟨hxs, hxR⟩ := hcl' x hx1
      have hR' : ‖φ x - c‖ = R := le_antisymm hxR (not_lt.1 fun h => hx2 ⟨hxs, h⟩)
      have hρx : ρ x = φ x := by
        show c + R • radialProj (φ x - c) = φ x
        rw [radialProj, hR', smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
      rw [hρx, φ.left_inv hxs]
    · -- continuity of `φ.symm ∘ ρ` on the closure of `S` minus the centre
      have hne' : ∀ x ∈ {φ.symm c}ᶜ ∩ closure S, φ x - c ≠ 0 := fun x hx =>
        hne x hx.1 (hcl' x hx.2).1
      have hρc : ContinuousOn ρ ({φ.symm c}ᶜ ∩ closure S) := by
        have hφc : ContinuousOn (fun x => φ x - c) ({φ.symm c}ᶜ ∩ closure S) :=
          (φ.continuousOn.mono fun x hx => (hcl' x hx.2).1).sub continuousOn_const
        have : ContinuousOn (fun x => radialProj (φ x - c)) ({φ.symm c}ᶜ ∩ closure S) := by
          simp only [radialProj]
          exact (hφc.norm.inv₀ fun x hx => norm_ne_zero_iff.2 (hne' x hx)).smul hφc
        exact continuousOn_const.add (this.const_smul R)
      exact φ.continuousOn_symm.comp hρc fun x hx => hρtarget x (hne' x hx)
  · intro x hx
    exact if_neg hx
  · intro x hx hxS
    dsimp only
    rw [if_pos hxS]
    have hx0 := hne x hx hxS.1
    refine ⟨φ.map_target (hρtarget x hx0), ?_⟩
    rw [φ.right_inv (hρtarget x hx0)]
    exact hρnorm x hx0

section ChartDisk

variable [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- **Push-off from an open chart disk.**  A continuous map of the square into `M` can be
modified, only on the preimage of the open chart disk `e '' diskInterior n`, into a continuous
map missing the open disk and mapping that preimage into the closed disk `range e`. -/
theorem IsChartDisk.exists_push_off [T2Space M] (hn : 3 ≤ n) {e : Disk n → M}
    (he : IsChartDisk e) {F : I × I → M} (hF : Continuous F) :
    ∃ F' : I × I → M, Continuous F' ∧ (∀ z, F' z ∉ e '' diskInterior n) ∧
      (∀ z, F z ∉ e '' diskInterior n → F' z = F z) ∧
      (∀ z, F z ∈ e '' diskInterior n → F' z ∈ range e) := by
  obtain ⟨φ, c, r, -, hr, hsub, he⟩ := he
  simp only [mem_image_diskInterior_iff hr hsub he, mem_range_chartDisk_iff hr hsub he]
  obtain ⟨F₁, hF₁, hne, hfix, hin⟩ := exists_push_off_center hn φ hr hsub hF
  obtain ⟨ret, hret, hretfix, hretin⟩ := exists_chartBall_retraction φ hr hsub
  refine ⟨fun z => ret (F₁ z), hret.comp_continuous hF₁ fun z => hne z, ?_, ?_, ?_⟩
  · intro z hz
    dsimp only at hz
    by_cases h₁ : F₁ z ∈ φ.source ∧ ‖φ (F₁ z) - c‖ < r
    · have := (hretin (F₁ z) (hne z) h₁).2
      rw [this] at hz
      exact lt_irrefl _ hz.2
    · rw [hretfix _ h₁] at hz
      exact h₁ hz
  · intro z hz
    dsimp only
    rw [hfix z hz, hretfix _ hz]
  · intro z hz
    dsimp only
    by_cases h₁ : F₁ z ∈ φ.source ∧ ‖φ (F₁ z) - c‖ < r
    · obtain ⟨h1, h2⟩ := hretin (F₁ z) (hne z) h₁
      exact ⟨h1, h2.le⟩
    · rw [hretfix _ h₁]
      exact ⟨(hin z hz).1, (hin z hz).2.le⟩

/-- **Push-off from two disjoint chart disks.**  A continuous map of the square into `M` can
be modified, only on the preimage of the two open disks, into a continuous map with values in
the complement of the two open disks. -/
theorem exists_push_off_two [T2Space M] (hn : 3 ≤ n) {e₀ e₁ : Disk n → M}
    (h₀ : IsChartDisk e₀) (h₁ : IsChartDisk e₁) (hdisj : Disjoint (range e₀) (range e₁))
    {F : I × I → M} (hF : Continuous F) :
    ∃ F' : I × I → M, Continuous F' ∧
      (∀ z, F' z ∈ (e₀ '' diskInterior n ∪ e₁ '' diskInterior n)ᶜ) ∧
      (∀ z, F z ∈ (e₀ '' diskInterior n ∪ e₁ '' diskInterior n)ᶜ → F' z = F z) := by
  obtain ⟨F₁, hF₁, hne₁, hfix₁, -⟩ := h₀.exists_push_off hn hF
  obtain ⟨F₂, hF₂, hne₂, hfix₂, hin₂⟩ := h₁.exists_push_off hn hF₁
  refine ⟨F₂, hF₂, fun z => ?_, fun z hz => ?_⟩
  · simp only [mem_compl_iff, mem_union, not_or]
    refine ⟨fun hz => ?_, hne₂ z⟩
    by_cases h : F₁ z ∈ e₁ '' diskInterior n
    · exact Set.disjoint_left.1 hdisj (image_subset_range _ _ hz) (hin₂ z h)
    · rw [hfix₂ z h] at hz
      exact hne₁ z hz
  · simp only [mem_compl_iff, mem_union, not_or] at hz
    rw [hfix₂ z (by rw [hfix₁ z hz.1]; exact hz.2), hfix₁ z hz.1]

end ChartDisk

end PoincareHighDim
open Metric Set unitInterval
open scoped Manifold ContDiff ContinuousMap

namespace PoincareHighDim

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

lemma exists_chartDisk_at (p : M) {U : Set M} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ e : Disk n → M, IsChartDisk e ∧ p ∈ e '' diskInterior n ∧ Set.range e ⊆ U := by
  let φ := chartAt (EuclideanSpace ℝ (Fin n)) p
  have hp_source : p ∈ φ.source := mem_chart_source _ _
  let V := U ∩ φ.source
  have hVopen : IsOpen V := hU.inter φ.open_source
  have hVsub : V ⊆ φ.source := inter_subset_right
  have hφVopen : IsOpen (φ '' V) := φ.isOpen_image_of_subset_source hVopen hVsub
  have hc_mem : φ p ∈ φ '' V := ⟨p, ⟨hp, hp_source⟩, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hφVopen (φ p) hc_mem
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hsub_ball : closedBall (φ p) r ⊆ φ '' V :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hsub_target : closedBall (φ p) r ⊆ φ.target := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := hsub_ball hy
    exact φ.map_source hv.2
  let e : Disk n → M := fun x => φ.symm (φ p + r • (x : EuclideanSpace ℝ (Fin n)))
  have he : IsChartDisk e :=
    ⟨φ, φ p, r, chart_mem_atlas _ p, hr, hsub_target, fun x => rfl⟩
  refine ⟨e, he, ?_, ?_⟩
  · refine ⟨0, ?_, ?_⟩
    · exact mem_diskInterior.mpr (by simp)
    · show e 0 = p
      simp [e, φ.left_inv hp_source]
  · rintro _ ⟨x, rfl⟩
    have hx : φ p + r • (x : EuclideanSpace ℝ (Fin n)) ∈ closedBall (φ p) r := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr]
      calc r * ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ r * 1 := by
            gcongr
            exact mem_closedBall_zero_iff.mp x.2
        _ = r := mul_one r
    obtain ⟨v, hv, hvEq⟩ := hsub_ball hx
    have hxs : v ∈ φ.source := hv.2
    have hxe : e x = v := by
      dsimp [e]
      rw [← hvEq, φ.left_inv hxs]
    rw [hxe]
    exact hv.1


/-- Removing a point from a simply connected manifold of dimension at least three leaves it
simply connected. -/
theorem isSimplyConnected_compl_singleton {n : ℕ} (hn : 3 ≤ n) {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [SimplyConnectedSpace M] (p : M) :
    IsSimplyConnected ({p}ᶜ : Set M) := by
  rw [isSimplyConnected_iff_exists_homotopy_refl_forall_mem]
  constructor
  · rw [isPathConnected_iff]
    constructor
    · -- the complement is nonempty: use a boundary point of a chart disk around `p`
      obtain ⟨e, he, hpint, -⟩ := exists_chartDisk_at (n := n) p isOpen_univ (mem_univ p)
      let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
      have hv : ‖v‖ = 1 := by simp [v]
      let x : Disk n := ⟨v, mem_closedBall_zero_iff.mpr hv.le⟩
      have hxmem : x ∈ diskSphere n := mem_diskSphere.mpr hv
      have hxnot : x ∉ diskInterior n := by
        rw [mem_diskInterior, not_lt]
        exact (mem_diskSphere.mp hxmem).ge
      refine ⟨e x, ?_⟩
      change e x ≠ p
      intro hxp
      obtain ⟨y, hyint, hey⟩ := hpint
      have hxy : x = y := he.injective (hxp.trans hey.symm)
      exact hxnot (hxy ▸ hyint)
    · intro x hx y hy
      have hxp : x ≠ p := by simpa using hx
      have hyp : y ≠ p := by simpa using hy
      have hpU : p ∈ ({x}ᶜ ∩ {y}ᶜ : Set M) :=
        ⟨fun h => hxp h.symm, fun h => hyp h.symm⟩
      obtain ⟨e, he, hpint, herange⟩ := exists_chartDisk_at (n := n) p
        (isOpen_compl_singleton.inter isOpen_compl_singleton) hpU
      have hxout : x ∉ e '' diskInterior n := by
        intro h
        exact (herange (Set.image_subset_range e (diskInterior n) h)).1 rfl
      have hyout : y ∉ e '' diskInterior n := by
        intro h
        exact (herange (Set.image_subset_range e (diskInterior n) h)).2 rfl
      obtain ⟨γ⟩ := PathConnectedSpace.joined x y
      obtain ⟨F', hF', havoid, hfix, -⟩ := he.exists_push_off (by omega : 3 ≤ n)
        (F := fun z : I × I => γ z.2) (γ.continuous.comp continuous_snd)
      refine ⟨⟨⟨fun t => F' (0, t), hF'.comp (continuous_const.prodMk continuous_id)⟩,
        ?_, ?_⟩, ?_⟩
      · show F' (0, 0) = x
        rw [hfix (0, 0) (by change γ 0 ∉ _; rw [γ.source]; exact hxout)]
        exact γ.source
      · show F' (0, 1) = y
        rw [hfix (0, 1) (by change γ 1 ∉ _; rw [γ.target]; exact hyout)]
        exact γ.target
      · intro t
        change F' (0, t) ≠ p
        intro h
        apply havoid (0, t)
        rw [h]
        exact hpint
  · intro x q hq
    have hqrange : ∀ t, q t ∈ Set.range q := fun t => ⟨t, rfl⟩
    have hp_not_range : p ∉ Set.range q := by
      rintro ⟨t, ht⟩
      have hne : q t ≠ p := by simpa using hq t
      exact hne ht
    have hclosed : IsClosed (Set.range q) := (isCompact_range q.continuous).isClosed
    obtain ⟨e, he, hpint, herange⟩ := exists_chartDisk_at (n := n) p hclosed.isOpen_compl hp_not_range
    have hxrange : x ∈ Set.range q := ⟨0, q.source⟩
    have hxout : x ∉ e '' diskInterior n := by
      intro h
      exact herange (Set.image_subset_range e (diskInterior n) h) hxrange
    obtain ⟨G⟩ := SimplyConnectedSpace.paths_homotopic q (Path.refl x)
    obtain ⟨F', hF', havoid, hfix, -⟩ := he.exists_push_off (by omega : 3 ≤ n)
      (F := fun z : I × I => G z) G.continuous
    have htop (s : I) : G (0, s) ∉ e '' diskInterior n := by
      rw [G.apply_zero]
      intro h
      exact herange (Set.image_subset_range e (diskInterior n) h) (hqrange s)
    refine ⟨{ toFun := F'
              continuous_toFun := hF'
              map_zero_left := fun s => ?_
              map_one_left := fun s => ?_
              prop' := fun t s hs => ?_ }, ?_⟩
    · rw [hfix (0, s) (htop s)]
      exact G.apply_zero s
    · rw [hfix (1, s) (by rw [G.apply_one]; exact hxout)]
      exact G.apply_one s
    · rcases hs with rfl | rfl
      · show F' (t, 0) = q 0
        rw [hfix (t, 0) (by rw [G.source]; exact hxout)]
        show G (t, 0) = q 0
        rw [G.source, q.source]
      · show F' (t, 1) = q 1
        rw [hfix (t, 1) (by rw [G.target]; exact hxout)]
        show G (t, 1) = q 1
        rw [G.target, q.target]
    · intro z
      change F' z ≠ p
      intro h
      apply havoid z
      rw [h]
      exact hpint

end PoincareHighDim

namespace PoincareHighDim

open scoped ContinuousMap

/-- The punctured-manifold hypothesis of step
`PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R2.H2.R1.H1`. -/
def H1_punctured : Prop := ∀ n : ℕ, 5 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
  (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) → ∀ p : M,
  SimplyConnectedSpace ↥(({p} : Set M)ᶜ)

theorem h1_punctured : H1_punctured := by
  intro n hn M _ _ _ e p
  haveI : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    simplyConnectedSpace_sphere_of_two_le (k := n) (by omega)
  haveI : SimplyConnectedSpace M := e.simplyConnectedSpace
  exact isSimplyConnected_compl_singleton (by omega : 3 ≤ n) p

end PoincareHighDim


theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R2_H2_R1.H1 := by
  exact PoincareHighDim.h1_punctured
