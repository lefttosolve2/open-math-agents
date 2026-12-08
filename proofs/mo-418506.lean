import OMAStatements.S_mo_418506
import Mathlib.Topology.Subpath
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
Refutation of MathOverflow 418506, asked by flukx.
Registered statement by evnsnclr (Left to Solve #35754).
Credit: @fallen-blossom

The counterexample uses the round four-sphere and the normalized height
gradient. Every permitted chart has square-integrable weak derivatives
after removing the two poles in the integration by parts argument.
A smooth unit approximant would already give a nowhere-zero smooth tangent
field, which is ruled out by the Euclidean Stokes argument below.

The sphere connectivity portion adapts Sebastian Kumar's Apache-2.0
Hatcher files at commit 27393b34e0dcabac69b9f35f8f5b5e66e10e98ec:
https://github.com/Deicyde/hatcher-at/tree/27393b34e0dcabac69b9f35f8f5b5e66e10e98ec/Hatcher/Sphere
License: Apache-2.0 (see the repository LICENSE). The Hatcher proof was
ported to the pinned Mathlib and inlined here.
-/

section
/-
Copyright (c) 2026 Sebastian Kumar. All rights reserved.
SPDX-License-Identifier: Apache-2.0
See `LICENSES/Apache-2.0.txt`.
Authors: Sebastian Kumar

Adapted for this project from Mathlib PR #28246:
https://github.com/leanprover-community/mathlib4/pull/28246
-/

open Fin Set unitInterval

universe u v

namespace Hatcher

variable {X : Type u} [TopologicalSpace X] {ι : Type v} {c : ι → Set X} {a : X}


/-- Pull a loop back along an open cover to obtain a finite subdivision of the unit interval
whose pieces each map into one member of the cover. -/
private theorem exists_partition_unitInterval_of_open_cover (hc₁ : ∀ i, IsOpen (c i))
    (hc₂ : univ ⊆ ⋃ i, c i) (γ : Path a a) : ∃ (n : ℕ) (t : Fin (n + 2) → I),
    t 0 = 0 ∧ t (last (n + 1)) = 1 ∧
      ∀ k : Fin (n + 1), ∃ i, γ '' (uIcc (t k.castSucc) (t k.succ)) ⊆ c i := by
  have ⟨t, ht₀, ht_mono, ⟨n, ht₁⟩, ht_sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i ↦ IsOpen.preimage (Path.continuous γ) (hc₁ i))
      (fun _ _ ↦ (preimage_iUnion ▸ hc₂ (mem_univ _)))
  use n, t ∘ Fin.toNat
  suffices ∀ k : Fin (n + 1), ∃ i, uIcc (t ↑k) (t (↑k + 1)) ⊆ ⇑γ ⁻¹' c i by
    simpa [ht₀, ht₁]
  intro k
  obtain ⟨i, hi⟩ := ht_sub k
  use i
  rwa [uIcc_of_le (ht_mono (Nat.le_add_right _ _))]

/-- Choose paths from the basepoint to the subdivision points inside adjacent cover sets. -/
private theorem exists_path_range_of_isPathConnected_inter
    (hc₃ : ∀ i j, IsPathConnected (c i ∩ c j)) (ha : ∀ i, a ∈ c i) {n : ℕ}
    (τ : Fin (n + 1) → ι) (p : Fin (n + 2) → X)
    (hτ₁ : ∀ k, p k.castSucc ∈ c (τ k)) (hτ₂ : ∀ k, p k.succ ∈ c (τ k)) :
    ∀ k : Fin n, ∃ g : Path a (p k.succ.castSucc),
      Set.range g ⊆ c (τ k.castSucc) ∩ c (τ k.succ) := by
  intro k
  obtain ⟨γ, hγ⟩ := (hc₃ (τ k.castSucc) (τ k.succ)).joinedIn
    a ⟨ha (τ k.castSucc), ha (τ k.succ)⟩
      (p k.castSucc.succ) ⟨hτ₂ k.castSucc, hτ₁ k.succ⟩
  use γ
  exact range_subset_iff.mpr hγ

/-- Cancelling the connecting paths in a concatenation leaves the original subdivided path. -/
lemma concat_trans_trans_symm {n : ℕ} (p q : Fin (n + 1) → X)
    (F : ∀ k : Fin n, Path (p k.castSucc) (p k.succ))
    (G : ∀ k : Fin (n + 1), Path (q k) (p k)) :
    (Path.concat q (fun k ↦ (G k.castSucc).trans ((F k).trans (G k.succ).symm))).Homotopic
      ((G 0).trans ((Path.concat p F).trans (G (last n)).symm)) := by
  induction n with
  | zero =>
    simp only [Path.concat_zero, ← FundamentalGroupoid.fromPath_eq_iff_homotopic]
    aesop_cat
  | succ n hn =>
    have := Path.Homotopic.Quotient.eq.mpr
      (hn (p ∘ castSucc) (q ∘ castSucc) (fun k ↦ F k.castSucc) (fun k ↦ G k.castSucc))
    simp at this
    apply Path.Homotopic.Quotient.exact
    simp only [Path.concat_succ, Function.comp_apply, castSucc_zero, succ_last,
      Nat.succ_eq_add_one, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    grind (ematch := 12)

/-- Remove endpoint casts around a homotopy after adjoining constant paths. -/
lemma cast_trans_trans_homotopic_of_homotopic_cast {x x₀ x₁ : X}
    {h₀ : x₀ = x} {h₁ : x₁ = x} {p : Path x₀ x₁} {q : Path x x}
    (h : p.Homotopic (q.cast h₀ h₁)) :
    (((Path.refl x).cast rfl h₀).trans (p.trans ((Path.refl x).cast h₁ rfl))).Homotopic q := by
  subst_vars
  exact Path.Homotopic.trans
    (Path.Homotopic.trans ⟨Path.Homotopy.reflTrans _⟩ ⟨Path.Homotopy.transRefl _⟩) h

/-- **Hatcher, Lemma 1.15 (page 35).** If `X` is covered by open sets whose pairwise
intersections are path-connected and all contain the basepoint, then every loop at the basepoint
is homotopic to a finite concatenation of loops, each lying in one member of the cover.

This proof is adapted from
[Mathlib PR #28246](https://github.com/leanprover-community/mathlib4/pull/28246). -/
theorem loop_homotopic_prod_of_isOpenCover (hc₁ : ∀ i, IsOpen (c i))
    (hc₂ : univ ⊆ ⋃ i, c i) (hc₃ : ∀ i j, IsPathConnected (c i ∩ c j))
    (ha : ∀ i, a ∈ c i) (γ : Path a a) :
    ∃ (n : ℕ) (D : Fin (n + 1) → Path a a),
      (Path.concat (fun _ ↦ a) D).Homotopic γ ∧
        ∀ k, ∃ i : ι, Set.range (D k) ⊆ c i := by
  obtain ⟨n, t, ht₀, ht₁, ht_range⟩ :=
    exists_partition_unitInterval_of_open_cover hc₁ hc₂ γ
  choose τ hτ using ht_range
  have hpaths := exists_path_range_of_isPathConnected_inter hc₃ ha τ (γ ∘ t)
    (fun k ↦ hτ k (mem_image_of_mem γ left_mem_uIcc))
    (fun k ↦ hτ k (mem_image_of_mem γ right_mem_uIcc))
  choose G hG using hpaths
  let G' := snoc (α := fun k ↦ Path a (γ (t k)))
    (cons (α := fun k ↦ Path a (γ (t k.castSucc)))
      ((Path.refl a).cast rfl (ht₀ ▸ γ.source)) G)
    ((Path.refl a).cast rfl (ht₁ ▸ γ.target))
  have hG'₀ : G' 0 = (Path.refl a).cast rfl (ht₀ ▸ γ.source) :=
    (snoc_apply_zero _ _).trans (cons_zero _ _)
  have hG'₁ : G' (last (n + 1)) = (Path.refl a).cast rfl (ht₁ ▸ γ.target) :=
    snoc_last _ _
  have hG'_range₀ k : range (G' k.castSucc) ⊆ c (τ k) := by
    cases k using Fin.cases with
    | zero =>
      have hidx : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := Fin.ext rfl
      rw [hidx, hG'₀, Path.cast_coe, Path.refl_range, singleton_subset_iff]
      exact ha _
    | succ j =>
      unfold G'
      rw [snoc_castSucc]
      exact (subset_inter_iff.mp (hG j)).right
  have hG'_range₁ k : range (G' k.succ) ⊆ c (τ k) := by
    unfold G'
    cases k using Fin.lastCases with
    | cast =>
      rw [succ_castSucc, snoc_castSucc]
      exact (subset_inter_iff.mp (hG _)).left
    | last =>
      rw [succ_last, snoc_last, Path.cast_coe, Path.refl_range, singleton_subset_iff]
      exact ha _
  use n, fun k ↦
    (G' k.castSucc).trans ((γ.subpath (t k.castSucc) (t k.succ)).trans (G' k.succ).symm)
  constructor
  · apply Path.Homotopic.trans (concat_trans_trans_symm _ _ _ _)
    rw [hG'₀, hG'₁, ← Path.cast_symm, Path.refl_symm]
    refine cast_trans_trans_homotopic_of_homotopic_cast
      (Path.Homotopic.trans (Path.Homotopic.concat_subpath _ _) ?_)
    rw! (castMode := .all) [ht₀, ht₁, Path.subpath_zero_one]
    rfl
  · intro k
    use τ k
    grind [Path.trans_range, Path.symm_range, union_subset, Path.range_subpath]

end Hatcher
end


section
/-
Copyright (c) 2026 Sebastian Kumar. All rights reserved.
SPDX-License-Identifier: Apache-2.0
See `LICENSES/Apache-2.0.txt`.
Authors: Sebastian Kumar

Adapted for this project from Mathlib PR #28246:
https://github.com/leanprover-community/mathlib4/pull/28246
-/

open Fin Function Path Set unitInterval
open scoped EuclideanSpace

namespace Hatcher.Sphere

private abbrev euclideanUnitSphere (n : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

variable {n : ℕ}

private theorem partialEquiv_image_source_minus_singleton_eq {α β : Type*}
    (e : PartialEquiv α β) {a : α} (h : a ∈ e.source) :
    e '' (e.source \ {a}) = e.target \ {e a} := by
  rw [image_sdiff_of_injOn, PartialEquiv.image_source_eq_target, image_singleton]
  · exact e.injOn
  · exact singleton_subset_iff.mpr h

private theorem partialEquiv_symm_image_target_minus_singleton_eq {α β : Type*}
    (e : PartialEquiv α β) {b : β} (h : b ∈ e.target) :
    e.symm '' (e.target \ {b}) = e.source \ {e.symm b} :=
  partialEquiv_image_source_minus_singleton_eq e.symm h

private instance sphereNonempty : Nonempty (euclideanUnitSphere n) :=
  Nonempty.to_subtype (NormedSpace.sphere_nonempty.mpr (by norm_num))

private instance sphereInfinite : Infinite (euclideanUnitSphere (n + 1)) := by
  rw [← infinite_univ_iff]
  have v : euclideanUnitSphere (n + 1) := Nonempty.some inferInstance
  apply Infinite.of_image (stereographic' (n + 1) v)
  rw [image_univ]
  apply Infinite.mono
    (PartialEquiv.target_subset_range (stereographic' (n + 1) v).toPartialEquiv)
  rw [stereographic'_target]
  exact infinite_univ

private instance spherePathConnected (n : ℕ) : PathConnectedSpace (euclideanUnitSphere (n + 1)) := by
  rw [← isPathConnected_iff_pathConnectedSpace]
  apply isPathConnected_sphere
  · rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact Nat.one_lt_ofNat
  · exact zero_le_one' ℝ

/-- The sphere minus one point is contractible by stereographic projection. -/
private instance sphereComplSingletonContractible (v : euclideanUnitSphere n) :
    ContractibleSpace ({v}ᶜ : Set (euclideanUnitSphere n)) := by
  let proj := stereographic' n v
  have : ContractibleSpace proj.target := by
    rw [stereographic'_target]
    exact Homeomorph.contractibleSpace
      (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin n)))
  convert Homeomorph.contractibleSpace proj.toHomeomorphSourceTarget <;>
    exact (stereographic'_source v).symm

private theorem isPathConnected_compl_singleton (v : euclideanUnitSphere (n + 1)) :
    IsPathConnected ({v}ᶜ) := by
  rw [isPathConnected_iff_pathConnectedSpace]
  infer_instance

private lemma stereographic'_symm_zero (v : euclideanUnitSphere n) :
    (stereographic' n v).toPartialEquiv.symm 0 = -v := by
  ext
  simp [stereographic', stereographic, stereoInvFun]

/-- The sphere minus two antipodal points is path-connected in dimension at least two. -/
private theorem isPathConnected_compl_singleton_inter_neg (v : euclideanUnitSphere (n + 2)) :
    IsPathConnected ({v}ᶜ ∩ {-v}ᶜ) := by
  let proj := stereographic' (n + 2) v
  have himage : proj.toPartialEquiv.symm '' (proj.target \ {0}) = {v}ᶜ ∩ {-v}ᶜ := by
    rw [partialEquiv_symm_image_target_minus_singleton_eq,
      stereographic'_source, stereographic'_symm_zero, sdiff_eq]
    rw [stereographic'_target]
    exact mem_univ 0
  rw [← himage]
  apply IsPathConnected.image'
  · rw [stereographic'_target, ← compl_eq_univ_sdiff]
    exact isPathConnected_compl_singleton_of_one_lt_rank
      (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact Nat.one_lt_ofNat) 0
  · exact ContinuousOn.mono proj.continuousOn_invFun sdiff_subset

/-- The two-set cover of the sphere by complements of antipodal points. -/
private abbrev cover (v : euclideanUnitSphere n) : Fin 2 → Set (euclideanUnitSphere n) :=
  cases {v}ᶜ (fun _ ↦ {-v}ᶜ)

private lemma cover_isOpen (v : euclideanUnitSphere n) : ∀ i, IsOpen (cover v i) := by
  apply cases <;> simp

private lemma cover_iUnion (v : euclideanUnitSphere n) : univ ⊆ ⋃ i, cover v i := by
  intro s _
  rcases eq_or_ne s v with rfl | h
  · rw [mem_iUnion]
    use 1
    change s ∈ ({-s}ᶜ : Set (euclideanUnitSphere n))
    rw [mem_compl_iff, mem_singleton_iff, ← Ne, ← Subtype.coe_ne_coe, coe_neg_sphere]
    intro hv
    apply ne_zero_of_mem_unit_sphere s
    ext k
    rw [PiLp.zero_apply, ← CharZero.eq_neg_self_iff, ← PiLp.neg_apply, ← hv]
  · rw [mem_iUnion]
    use 0
    exact h

private lemma cover_inter_isPathConnected (v : euclideanUnitSphere (n + 2)) :
    ∀ i j, IsPathConnected (cover v i ∩ cover v j) := by
  apply cases
  · apply cases
    · simp only [cases_zero, inter_self]
      exact isPathConnected_compl_singleton v
    · intro _
      simp only [cases_zero, cases_succ]
      exact isPathConnected_compl_singleton_inter_neg v
  · intro _
    apply cases
    · simp only [cases_succ, cases_zero, inter_comm]
      exact isPathConnected_compl_singleton_inter_neg v
    · intro _
      simp only [cases_succ, inter_self]
      exact isPathConnected_compl_singleton (-v)

private lemma exists_cover_containing (x : euclideanUnitSphere (n + 1)) :
    ∃ v, ∀ i : Fin 2, x ∈ cover v i := by
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset {x, -x}
  use v
  apply cases
  · simp only [cases_zero, mem_compl_singleton_iff]
    intro h
    apply hv
    rw [Finset.mem_insert]
    exact Or.inl h.symm
  · simp only [cases_succ, mem_compl_singleton_iff]
    intro _ h
    apply hv
    rw [Finset.mem_insert, Finset.mem_singleton, h]
    exact Or.inr (neg_neg v).symm

/-- A loop in the sphere that misses a point is nullhomotopic. -/
private theorem homotopic_refl_of_not_surjective {v : euclideanUnitSphere n} (γ : Path v v)
    (h : ¬Surjective γ) : γ.Homotopic (Path.refl v) := by
  unfold Surjective at h
  push Not at h
  obtain ⟨w, hw⟩ := h
  let wCompl : Set (euclideanUnitSphere n) := {w}ᶜ
  let v' : wCompl := ⟨v, by
    rw [mem_compl_singleton_iff]
    convert hw 0
    exact γ.source.symm⟩
  let f : I → γ ⁻¹' {w}ᶜ := fun x ↦ ⟨x, hw x⟩
  let γ' : Path v' v' :=
    { toFun := γ.restrictPreimage {w}ᶜ ∘ f
      source' := by rw [comp_apply, ContinuousMap.restrictPreimage_apply]; ext; simp [f, v']
      target' := by rw [comp_apply, ContinuousMap.restrictPreimage_apply]; ext; simp [f, v'] }
  have hs : SimplyConnectedSpace wCompl := inferInstance
  let incl : C(wCompl, euclideanUnitSphere n) := ⟨Subtype.val, continuous_subtype_val⟩
  exact Path.Homotopic.map
    ((simply_connected_iff_loops_nullhomotopic.mp hs).right v' γ') incl

/-- **Hatcher, Proposition 1.14 (page 35).** The Euclidean `(n + 2)`-sphere is
simply connected. The proof follows Hatcher's two-chart open-cover argument and is adapted from
[Mathlib PR #28246](https://github.com/leanprover-community/mathlib4/pull/28246). -/
theorem simplyConnectedSpace (n : ℕ) : SimplyConnectedSpace (euclideanUnitSphere (n + 2)) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  constructor
  · infer_instance
  · intro x p
    obtain ⟨v, hv⟩ := exists_cover_containing x
    obtain ⟨m, D, hDp, hDr⟩ := Hatcher.loop_homotopic_prod_of_isOpenCover
      (cover_isOpen v) (cover_iUnion v) (cover_inter_isPathConnected v) hv p
    apply Path.Homotopic.trans hDp.symm
    rw [← Path.concat_refl]
    apply Path.Homotopic.concat_hcomp
    intro k
    obtain ⟨i, hi⟩ := hDr k
    fin_cases i
    · simp only [zero_eta, cases_zero] at hi
      apply homotopic_refl_of_not_surjective
      exact fun h ↦ hi (h v) rfl
    · have hone : (1 : Fin 2) = succ 0 := rfl
      simp only [mk_one, hone, cases_succ] at hi
      apply homotopic_refl_of_not_surjective
      exact fun h ↦ hi (h (-v)) rfl

instance (n : ℕ) : SimplyConnectedSpace (euclideanUnitSphere (n + 2)) := simplyConnectedSpace n

end Hatcher.Sphere
end

namespace MO418506

abbrev Sphere4 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

theorem sphere4SimplyConnected : SimplyConnectedSpace Sphere4 :=
  Hatcher.Sphere.simplyConnectedSpace 2

end MO418506

namespace MO418506

open MeasureTheory Metric

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Exact square-integrability near a pole for the inverse-distance gradient bound. -/
theorem inverseDistanceEnergy (r : ℝ) :
    IntegrableOn (fun x : E4 => ‖x‖ ^ (-2 : ℝ)) (ball 0 r) volume := by
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) ?_ ?_ ?_ ?_
  · norm_num [finrank_euclideanSpace]
  · norm_num [finrank_euclideanSpace]
  · apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul]
  · exact (measurable_norm.pow_const _).aestronglyMeasurable

/-- The bound is enough for the exact L² exponent used for chart weak derivatives. -/
theorem memLp_of_poleBound {r C : ℝ} {f : E4 → ℝ}
    (hmeas : AEStronglyMeasurable f volume)
    (hbound : ∀ᵐ x ∂ (volume.restrict (ball 0 r)), ‖f x‖ ≤ C * ‖x‖ ^ (-1 : ℝ)) :
    MemLp f 2 (volume.restrict (ball 0 r)) := by
  apply (memLp_two_iff_integrable_sq_norm hmeas.restrict).mpr
  apply Integrable.mono' ((inverseDistanceEnergy r).const_mul (C ^ 2))
    (hmeas.restrict.norm.pow 2)
  filter_upwards [hbound] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (C * ‖x‖ ^ (-1 : ℝ)) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast (norm_nonneg x)]
      norm_num

end MO418506

namespace MO418506

open Bundle Manifold Metric
open scoped ContDiff Manifold RealInnerProductSpace

abbrev Ambient5 := EuclideanSpace ℝ (Fin 5)
abbrev SphereFour := sphere (0 : Ambient5) 1
local instance : Fact (Module.finrank ℝ Ambient5 = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

noncomputable def ambientTangent (X : (p : SphereFour) → TangentSpace (𝓡 4) p)
    (p : SphereFour) : Ambient5 :=
  mvfderiv (𝓡 4) ((↑) : SphereFour → Ambient5) p (X p)

theorem ambientTangent_orthogonal
    (X : (p : SphereFour) → TangentSpace (𝓡 4) p) (p : SphereFour) :
    ⟪(p : Ambient5), ambientTangent X p⟫ = 0 := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
  rw [← range_mvfderiv_subtypeVal (n := 4) p]
  exact ⟨X p,rfl⟩

theorem ambientTangent_nonzero
    (X : (p : SphereFour) → TangentSpace (𝓡 4) p) (p : SphereFour) (hp : X p ≠ 0) :
    ambientTangent X p ≠ 0 := by
  let D := mvfderiv (𝓡 4) ((↑) : SphereFour → Ambient5) p
  have hi : Function.Injective D := injective_mvfderiv_subtypeVal_sphere (n := 4) p
  change D (X p) ≠ 0
  exact fun hz => hp (hi (hz.trans D.map_zero.symm))

theorem ambientTangent_smooth
    (X : (p : SphereFour) → TangentSpace (𝓡 4) p)
    (hs : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p => TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) p (X p))) :
    ContMDiff (𝓡 4) 𝓘(ℝ, Ambient5) ∞ (ambientTangent X) := by
  let c : SphereFour → Ambient5 := Subtype.val
  have hc : ContMDiff (𝓡 4) 𝓘(ℝ, Ambient5) ∞ c := contMDiff_coe_sphere
  have hT := hc.contMDiff_tangentMap (m := ∞) (by simp)
  have hsnd := contMDiff_snd_tangentBundle_modelSpace (n := ∞) Ambient5 𝓘(ℝ, Ambient5)
  exact hsnd.comp (hT.comp hs)

theorem normalizedAmbientTangent
    (X : (p : SphereFour) → TangentSpace (𝓡 4) p)
    (hs : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p => TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) p (X p)))
    (hnz : ∀ p, X p ≠ 0) :
    ∃ V : SphereFour → Ambient5, ContMDiff (𝓡 4) 𝓘(ℝ, Ambient5) ∞ V ∧
      ∀ p : SphereFour, ⟪(p : Ambient5), V p⟫ = 0 ∧ ‖V p‖ = 1 := by
  let A := ambientTangent X
  have hA := ambientTangent_smooth X hs
  have hAnz (p : SphereFour) : A p ≠ 0 := ambientTangent_nonzero X p (hnz p)
  have hnorm : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => ‖A p‖) := by
    intro p
    exact (contDiffAt_norm ℝ (hAnz p)).contMDiffAt.comp p (hA p)
  refine ⟨fun p => (‖A p‖)⁻¹ • A p, ?_, ?_⟩
  · exact (hnorm.inv₀ (fun p => norm_ne_zero_iff.mpr (hAnz p))).smul hA
  · intro p
    refine ⟨?_,?_⟩
    · rw [real_inner_smul_right, ambientTangent_orthogonal X p, mul_zero]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hAnz p))),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hAnz p))]

end MO418506

namespace MO418506

open MeasureTheory Set

/-- If all failures of the slice derivative lie over a finite set of base
coordinates, they affect no integral along the base. Compactly supported test
functions can therefore be used across a finite set of poles. -/
theorem productIBPFiniteException
    {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [SigmaFinite μ] [NullSingletonClass μ]
    (bad : Finset E) {f df φ dφ : E × ℝ → ℝ}
    (hfφ : Integrable (fun x => f x * φ x) (μ.prod volume))
    (hdfφ : Integrable (fun x => df x * φ x) (μ.prod volume))
    (hfdφ : Integrable (fun x => f x * dφ x) (μ.prod volume))
    (hf : ∀ x ∉ bad, ∀ t ∈ tsupport (fun s => φ (x,s)),
      HasDerivAt (fun s => f (x,s)) (df (x,t)) t)
    (hφ : ∀ x ∉ bad, ∀ t ∈ tsupport (fun s => f (x,s)),
      HasDerivAt (fun s => φ (x,s)) (dφ (x,t)) t) :
    ∫ x, f x * dφ x ∂(μ.prod volume) = -∫ x, df x * φ x ∂(μ.prod volume) := by
  rw [integral_prod _ hfdφ, integral_prod _ hdfφ, ← integral_neg]
  apply integral_congr_ae
  have hbad : ∀ᵐ x ∂μ, x ∉ bad := bad.finite_toSet.countable.ae_notMem μ
  filter_upwards [hbad, hfφ.prod_right_ae, hdfφ.prod_right_ae, hfdφ.prod_right_ae]
    with x hx h₀ h₁ h₂
  exact integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := ContinuousLinearMap.mul ℝ ℝ) (hf x hx) (hφ x hx) h₂ h₁ h₀

end MO418506

namespace MO418506

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_partial {g : E → ℝ} (hg : ContDiff ℝ 1 g) (v : E) :
    Continuous (fun x => fderiv ℝ g x v) :=
  (hg.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const

private theorem integral_directional_derivative {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) (v : E) :
    (∫ x, fderiv ℝ g x v ∂μ) = 0 := by
  have h₀ := hg.continuous.integrable_of_hasCompactSupport hs (μ := μ)
  have h₁ := (continuous_partial hg v).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ v)
    (μ := μ)
  simpa using (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := μ) (f := fun _ : E => (1 : ℝ)) (g := g) (v := v)
    (by simp) (by simpa using h₁) (by simpa using h₀)
    (fun x _ => differentiableAt_const (1 : ℝ))
    (fun x _ => hg.differentiable (by norm_num) x))

/-- Stokes on a Euclidean space for the integral of a compactly supported
exact form, evaluated on a constant frame. -/
theorem integral_extDeriv_eq_zero {n : ℕ} {ω : E → E [⋀^Fin n]→L[ℝ] ℝ}
    (hω : ContDiff ℝ 1 ω) (hωc : HasCompactSupport ω) (v : Fin (n + 1) → E) :
    (∫ x, extDeriv ω x v ∂μ) = 0 := by
  let c (i : Fin (n + 1)) := ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth v)
  have hc (i : Fin (n + 1)) : ContDiff ℝ 1 (fun x => ω x (i.removeNth v)) :=
    (c i).contDiff.comp hω
  have hcc (i : Fin (n + 1)) : HasCompactSupport (fun x => ω x (i.removeNth v)) :=
    hωc.comp_left (g := c i) (map_zero (c i))
  have hf (i : Fin (n + 1)) :
      Integrable (fun x => (-1 : ℝ)^i.val * fderiv ℝ (fun y => ω y (i.removeNth v)) x (v i)) μ :=
    ((continuous_partial (hc i) (v i)).integrable_of_hasCompactSupport
      ((hcc i).fderiv_apply ℝ (v i))).const_mul _
  have hx (x : E) : extDeriv ω x v =
      ∑ i, (-1 : ℝ)^i.val * fderiv ℝ (fun y => ω y (i.removeNth v)) x (v i) := by
    simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using extDeriv_apply (hω.differentiable one_ne_zero x) v
  simp_rw [hx]
  rw [integral_finsetSum _ (fun i _ => hf i)]
  simp only [integral_const_mul, integral_directional_derivative (hc _) (hcc _), mul_zero,
    Finset.sum_const_zero]

end MO418506

namespace MO418506

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A smooth map cannot flip a nonzero exact-form integral when its change
to the primitive is compactly supported. This is the Euclidean alternative
to computing the sphere degree. -/
theorem no_flip_exact_integral {n : ℕ} {F : E → E} {ω : E → E [⋀^Fin n]→L[ℝ] ℝ}
    (v : Fin (n + 1) → E) (hF : ContDiff ℝ 2 F) (hω : ContDiff ℝ 1 ω)
    (hP : ContDiff ℝ 1 (fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)))
    (hc : HasCompactSupport (fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)
      + (-1 : ℝ) • ω x))
    (hflip : ∀ x, extDeriv ω (F x) (fun i => fderiv ℝ F x (v i)) = -extDeriv ω x v)
    (hn : (∫ x, extDeriv ω x v ∂μ) ≠ 0) : False := by
  let P := fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)
  let δ := fun x => P x + (-1 : ℝ) • ω x
  have hωneg : ContDiff ℝ 1 (fun x => (-1 : ℝ) • ω x) := hω.const_smul (-1 : ℝ)
  have hδ : ContDiff ℝ 1 δ := hP.add hωneg
  have h0 := integral_extDeriv_eq_zero (μ := μ) hδ hc v
  have hdiff (x : E) : extDeriv δ x v = (-2 : ℝ) * extDeriv ω x v := by
    have hpb : extDeriv P x = (extDeriv ω (F x)).compContinuousLinearMap (fderiv ℝ F x) :=
      extDeriv_pullback (hω.differentiable one_ne_zero (F x)) hF.contDiffAt (by simp)
    have hneg : extDeriv (fun y => (-1 : ℝ) • ω y) x = (-1 : ℝ) • extDeriv ω x :=
      extDeriv_fun_smul (-1 : ℝ) ω
    unfold δ
    rw [extDeriv_fun_add (hP.differentiable one_ne_zero x) (hωneg.differentiable one_ne_zero x)]
    change (extDeriv P x + extDeriv (fun y => (-1 : ℝ) • ω y) x) v = _
    rw [hneg, hpb]
    change extDeriv ω (F x) (fun i => fderiv ℝ F x (v i)) + (-1 : ℝ) * extDeriv ω x v = _
    rw [hflip]
    ring
  simp_rw [hdiff, integral_const_mul] at h0
  exact hn ((mul_eq_zero.mp h0).resolve_left (by norm_num))

end MO418506

namespace MO418506

open Set Metric Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology

local instance : Fact (Module.finrank ℝ Ambient5 = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

def Punctured5 : TopologicalSpace.Opens Ambient5 :=
  ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩

noncomputable def sphereDirection (x : Punctured5) : SphereFour :=
  ⟨‖(x : Ambient5)‖⁻¹ • (x : Ambient5), by
    have hx : (x : Ambient5) ≠ 0 := by exact x.property
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

private theorem smoothPuncturedNorm :
    ContMDiff 𝓘(ℝ, Ambient5) 𝓘(ℝ, ℝ) ∞ (fun x : Punctured5 => ‖(x : Ambient5)‖) := by
  intro x
  have hx : (x : Ambient5) ≠ 0 := x.property
  exact (contDiffAt_norm ℝ hx).contMDiffAt.comp x (contMDiff_subtype_val x)

theorem smoothSphereDirection :
    ContMDiff 𝓘(ℝ, Ambient5) (𝓡 4) ∞ sphereDirection := by
  apply ContMDiff.codRestrict_sphere
    (f := fun x : Punctured5 => ‖(x : Ambient5)‖⁻¹ • (x : Ambient5))
  · have hv : ContMDiff 𝓘(ℝ, Ambient5) 𝓘(ℝ, Ambient5) ∞
        (Subtype.val : Punctured5 → Ambient5) := contMDiff_subtype_val
    exact (smoothPuncturedNorm.inv₀ (fun x => norm_ne_zero_iff.mpr x.property)).smul hv

noncomputable def radialTurn (b : ContDiffBump (0 : ℝ)) (V : SphereFour → Ambient5)
    (x : Ambient5) : Ambient5 :=
  if hx : x = 0 then 0
  else
    let t := Real.pi * b ‖x‖
    Real.cos t • x + (Real.sin t * ‖x‖) • V (sphereDirection ⟨x, hx⟩)

theorem radialTurn_inner (b : ContDiffBump (0 : ℝ)) (V : SphereFour → Ambient5)
    {x : Ambient5} (hx : ‖x‖ ≤ b.rIn) : radialTurn b V x = -x := by
  by_cases h : x = 0
  · simp [radialTurn,h]
  · have hb : b ‖x‖ = 1 := b.one_of_mem_closedBall (by simpa using hx)
    simp [radialTurn,h,hb]

theorem radialTurn_outer (b : ContDiffBump (0 : ℝ)) (V : SphereFour → Ambient5)
    {x : Ambient5} (hx : b.rOut ≤ ‖x‖) : radialTurn b V x = x := by
  by_cases h : x = 0
  · simp [radialTurn,h]
  · have hb : b ‖x‖ = 0 := b.zero_of_le_dist (by simpa using hx)
    simp [radialTurn,h,hb]

theorem radialTurn_smooth (b : ContDiffBump (0 : ℝ)) {V : SphereFour → Ambient5}
    (hV : ContMDiff (𝓡 4) 𝓘(ℝ, Ambient5) ∞ V) : ContDiff ℝ ∞ (radialTurn b V) := by
  let a (x : Punctured5) := Real.pi * b ‖(x : Ambient5)‖
  have ha : ContMDiff 𝓘(ℝ, Ambient5) 𝓘(ℝ, ℝ) ∞ a :=
    contMDiff_const.mul (b.contDiff.contMDiff.comp smoothPuncturedNorm)
  have hR : ContMDiff 𝓘(ℝ, Ambient5) 𝓘(ℝ, Ambient5) ∞
      (fun x : Punctured5 => radialTurn b V x) := by
    have hc : ContMDiff 𝓘(ℝ, Ambient5) 𝓘(ℝ, ℝ) ∞ (fun x : Punctured5 => Real.cos (a x)) :=
      Real.contDiff_cos.contMDiff.comp ha
    have hs : ContMDiff 𝓘(ℝ, Ambient5) 𝓘(ℝ, ℝ) ∞ (fun x : Punctured5 => Real.sin (a x)) :=
      Real.contDiff_sin.contMDiff.comp ha
    have h := (hc.smul contMDiff_subtype_val).add
      ((hs.mul smoothPuncturedNorm).smul (hV.comp smoothSphereDirection))
    convert h using 1
    funext x
    have hx : (x : Ambient5) ≠ 0 := x.property
    rw [radialTurn, dif_neg hx]
    rfl
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply contDiff_id.neg.contDiffAt.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : Ambient5) b.rIn_pos] with y hy
    exact radialTurn_inner b V (by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le)
  · let p : Punctured5 := ⟨x, hx⟩
    exact (contMDiffAt_subtype_iff.mp (hR p)).contDiffAt

theorem radialTurn_norm (b : ContDiffBump (0 : ℝ)) {V : SphereFour → Ambient5}
    (hV : ∀ p : SphereFour, ⟪(p : Ambient5), V p⟫ = 0 ∧ ‖V p‖ = 1) (x : Ambient5) :
    ‖radialTurn b V x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [radialTurn,hx]
  let p := sphereDirection ⟨x,hx⟩
  have horth : ⟪x,V p⟫ = 0 := by
    have h := (hV p).1
    change ⟪‖x‖⁻¹ • x,V p⟫ = 0 at h
    rw [real_inner_smul_left] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hx))
  let t := Real.pi * b ‖x‖
  have hsq : ‖radialTurn b V x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [radialTurn, dif_neg hx]
    change ‖Real.cos t • x + (Real.sin t * ‖x‖) • V p‖ ^ 2 = _
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, horth, mul_zero,
      mul_zero, mul_zero, add_zero, norm_smul, norm_smul, (hV p).2, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg x),
      mul_pow, mul_pow, sq_abs, sq_abs, ← add_mul, Real.cos_sq_add_sin_sq, one_mul]
  nlinarith [norm_nonneg (radialTurn b V x), norm_nonneg x]

end MO418506

namespace MO418506

open MeasureTheory Set Metric
open scoped ContDiff

noncomputable def fixedFrame : Module.Basis (Fin 5) ℝ Ambient5 :=
  (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis

theorem fixedFrame_apply (i j : Fin 5) : fixedFrame i j = if j = i then 1 else 0 := by
  simp only [fixedFrame, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    PiLp.single_apply]

private noncomputable def lastCoordinates : Ambient5 →ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearMap.pi (fun j : Fin 4 => EuclideanSpace.projₗ j.succ)

set_option maxHeartbeats 800000 in
noncomputable def tailDeterminant : Ambient5 [⋀^Fin 4]→L[ℝ] ℝ := by
  let a := AlternatingMap.compLinearMap
    (Matrix.detRowAlternating : (Fin 4 → ℝ) [⋀^Fin 4]→ₗ[ℝ] ℝ) lastCoordinates
  have hv (i j : Fin 4) : Continuous (fun w : Fin 4 → Ambient5 => w i j.succ) :=
    (EuclideanSpace.proj j.succ).continuous.comp (continuous_apply i)
  have hm : Continuous (fun w : Fin 4 → Ambient5 => (fun i j => w i j.succ : Matrix (Fin 4) (Fin 4) ℝ)) :=
    continuous_pi (fun i => continuous_pi (hv i))
  exact { a with cont := hm.matrix_det }

theorem tailDeterminant_apply (w : Fin 4 → Ambient5) :
    tailDeterminant w = Matrix.det (fun i j => w i j.succ) := rfl

private theorem tailDeterminant_omit0 :
    tailDeterminant (Fin.removeNth 0 fixedFrame) = 1 := by
  rw [tailDeterminant_apply, show (fun i j : Fin 4 => Fin.removeNth 0 fixedFrame i j.succ) =
    (1 : Matrix (Fin 4) (Fin 4) ℝ) from ?_, Matrix.det_one]
  ext i j
  simp only [Fin.removeNth, Fin.zero_succAbove, fixedFrame_apply, Fin.succ_inj]
  simp [Matrix.one_apply, eq_comm]

private theorem tailDeterminant_other {i : Fin 5} (hi : i ≠ 0) :
    tailDeterminant (Fin.removeNth i fixedFrame) = 0 := by
  rw [tailDeterminant_apply]
  apply Matrix.det_eq_zero_of_row_eq_zero (i := 0)
  intro j
  simp [Fin.removeNth, Fin.succAbove_of_castSucc_lt i 0 (by simpa using Fin.pos_iff_ne_zero.mpr hi),
    fixedFrame_apply]

noncomputable def smallBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def bumpPrimitive (t : ℝ) := ∫ s in (0 : ℝ)..t, smallBump s

theorem bumpPrimitive_hasDeriv (t : ℝ) : HasDerivAt bumpPrimitive (smallBump t) t := by
  apply intervalIntegral.integral_hasDerivAt_right
  · exact smallBump.continuous.intervalIntegrable _ _
  · exact smallBump.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
  · exact smallBump.continuous.continuousAt

private theorem bumpPrimitive_smooth : ContDiff ℝ 1 bumpPrimitive := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun t => (bumpPrimitive_hasDeriv t).differentiableAt, ?_⟩
  have h (t : ℝ) : fderiv ℝ bumpPrimitive t =
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (smallBump t) :=
    (bumpPrimitive_hasDeriv t).hasFDerivAt.fderiv
  rw [show fderiv ℝ bumpPrimitive = fun t =>
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)) (smallBump t) from funext h]
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).continuous.comp
    smallBump.continuous

noncomputable def density5 (x : Ambient5) : ℝ := ∏ i : Fin 5, smallBump (x i)

noncomputable def primitiveCoefficient (x : Ambient5) : ℝ :=
    bumpPrimitive (x 0) * ∏ j : Fin 4, smallBump (x j.succ)

noncomputable def witnessPrimitive (x : Ambient5) : Ambient5 [⋀^Fin 4]→L[ℝ] ℝ :=
  primitiveCoefficient x • tailDeterminant

theorem primitiveCoefficient_smooth : ContDiff ℝ 1 primitiveCoefficient := by
  have hfirst : ContDiff ℝ 1 (fun x : Ambient5 => bumpPrimitive (x 0)) :=
    bumpPrimitive_smooth.comp ((EuclideanSpace.proj (0 : Fin 5)) : Ambient5 →L[ℝ] ℝ).contDiff
  have hrest : ContDiff ℝ 1 (fun x : Ambient5 => ∏ j : Fin 4, smallBump (x j.succ)) :=
    contDiff_prod (t := Finset.univ) (fun j _ =>
      smallBump.contDiff.comp ((EuclideanSpace.proj j.succ) : Ambient5 →L[ℝ] ℝ).contDiff)
  exact hfirst.mul hrest

theorem witnessPrimitive_smooth : ContDiff ℝ 1 witnessPrimitive :=
  primitiveCoefficient_smooth.smul contDiff_const

private theorem coefficient_direction (x : Ambient5) :
    fderiv ℝ primitiveCoefficient x (fixedFrame 0) = density5 x := by
  rw [← (primitiveCoefficient_smooth.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
  have hh (t : ℝ) : primitiveCoefficient (x + t • fixedFrame 0) =
      bumpPrimitive (x 0 + t) * ∏ j : Fin 4, smallBump (x j.succ) := by
    simp [primitiveCoefficient, PiLp.add_apply, PiLp.smul_apply, fixedFrame_apply]
  rw [lineDeriv, show (fun t : ℝ => primitiveCoefficient (x + t • fixedFrame 0)) =
      (fun t : ℝ => bumpPrimitive (x 0 + t) * ∏ j : Fin 4, smallBump (x j.succ))
      from funext hh]
  have hc := (hasDerivAt_const (0 : ℝ) (x 0)).add (hasDerivAt_id 0)
  have h := ((bumpPrimitive_hasDeriv (x 0 + 0)).comp 0 hc).mul_const
    (∏ j : Fin 4, smallBump (x j.succ))
  simpa [density5, Fin.prod_univ_succ] using h.deriv

theorem witnessDerivative_at_frame (x : Ambient5) :
    extDeriv witnessPrimitive x fixedFrame = density5 x := by
  rw [extDeriv_apply (witnessPrimitive_smooth.differentiable one_ne_zero x)]
  rw [Fin.sum_univ_succ]
  have h₀ : (fun y => witnessPrimitive y (Fin.removeNth 0 fixedFrame)) =
      primitiveCoefficient := by
    funext y
    change primitiveCoefficient y * tailDeterminant (Fin.removeNth 0 fixedFrame) = _
    rw [tailDeterminant_omit0, mul_one]
  rw [h₀, coefficient_direction]
  have hz (j : Fin 4) :
      (fun y => witnessPrimitive y (Fin.removeNth j.succ fixedFrame)) = fun _ => 0 := by
    funext y
    simp [witnessPrimitive, tailDeterminant_other j.succ_ne_zero]
  simp [hz]

theorem density5_neg (x : Ambient5) : density5 (-x) = density5 x := by
  simp [density5, PiLp.neg_apply, smallBump.neg]

theorem density5_eq_zero_of_one_le_norm {x : Ambient5} (hx : 1 ≤ ‖x‖) :
    density5 x = 0 := by
  by_contra hz
  have hi (i : Fin 5) : |x i| ≤ 1 / 4 := by
    have h : smallBump (x i) ≠ 0 := by
      intro zero
      apply hz
      exact Finset.prod_eq_zero (Finset.mem_univ i) zero
    have hm : x i ∈ Function.support smallBump := h
    rw [smallBump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hm
    exact hm.le
  have hsq (i : Fin 5) : (x i)^2 ≤ (1 / 4 : ℝ)^2 := by
    nlinarith [sq_abs (x i), (mul_self_le_mul_self (abs_nonneg (x i)) (hi i))]
  have ht : ‖x‖^2 ≤ (5 / 16 : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ i : Fin 5, (1 / 4 : ℝ)^2 := Finset.sum_le_sum (fun i _ => hsq i)
      _ = _ := by norm_num
  nlinarith

theorem derivative_eq_zero_of_one_le_norm {x : Ambient5} (hx : 1 ≤ ‖x‖) :
    extDeriv witnessPrimitive x = 0 := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply (AlternatingMap.map_basis_eq_zero_iff fixedFrame _).mp
  rw [ContinuousAlternatingMap.coe_toAlternatingMap, witnessDerivative_at_frame]
  exact density5_eq_zero_of_one_le_norm hx

theorem density5_integral_pos : 0 < ∫ x : Ambient5, density5 x := by
  have hc : Continuous density5 := continuous_finsetProd _ (fun i _ =>
    smallBump.continuous.comp (EuclideanSpace.proj i).continuous)
  have hk : HasCompactSupport density5 := by
    apply (isCompact_closedBall (0 : Ambient5) 1).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra h
    apply hx
    exact density5_eq_zero_of_one_le_norm (by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at h
      exact h.le)
  apply hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) hk
  · exact fun x => Finset.prod_nonneg (fun i _ => smallBump.nonneg)
  · have h : smallBump 0 = 1 := smallBump.one_of_mem_closedBall
        (Metric.mem_closedBall_self smallBump.rIn_pos.le)
    simp [density5, h]

end MO418506

namespace MO418506

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A C¹ family of forms pulled back along a C² map is C¹. -/
theorem smoothPullback {n : ℕ} {F : E → E} {ω : E → E [⋀^Fin n]→L[ℝ] ℝ}
    (hF : ContDiff ℝ 2 F) (hω : ContDiff ℝ 1 ω) :
    ContDiff ℝ 1 (fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)) := by
  let P : E → E [⋀^Fin n]→L[ℝ] ℝ :=
    fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)
  let j : (E [⋀^Fin n]→L[ℝ] ℝ) →ₗᵢ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ :=
    ContinuousAlternatingMap.toContinuousMultilinearMapLI
  have hA : ContDiff ℝ 1 (fun x => ω (F x)) := hω.comp (hF.of_le (by norm_num))
  have hL : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hP : Differentiable ℝ P := fun x =>
    (hA.differentiable one_ne_zero x).continuousAlternatingMapCompContinuousLinearMap
      (hL.differentiable one_ne_zero x)
  let g : ContinuousMultilinearMap ℝ (fun _ : Fin n => E →L[ℝ] E)
      ((ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
      ℝ (fun _ : Fin n => E) (fun _ : Fin n => E) ℝ
  have hg : ContDiff ℝ 1 (g : (Fin n → E →L[ℝ] E) → _) := by
    exact ContinuousMultilinearMap.contDiff (𝕜 := ℝ) (ι := Fin n)
      (E := fun _ => E →L[ℝ] E)
      (F := (ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) (n := 1) g
  have hArg : ContDiff ℝ 1 (fun x : E => (fun _ : Fin n => fderiv ℝ F x)) :=
    contDiff_pi.mpr (fun _ => hL)
  have hG : ContDiff ℝ 1 (fun x => g (fun _ => fderiv ℝ F x)) := hg.comp hArg
  have hC : ContDiff ℝ 1 (fun x => j (P x)) := by
    have hform : ContDiff ℝ 1 (fun x => j (ω (F x))) :=
      j.toContinuousLinearMap.contDiff.comp hA
    exact hG.clm_apply hform
  rw [contDiff_one_iff_fderiv]
  refine ⟨hP, ?_⟩
  apply j.postcomp.isometry.comp_continuous_iff.mp
  have he (x : E) : j.postcomp (fderiv ℝ P x) = fderiv ℝ (fun y => j (P y)) x :=
    ((j.toContinuousLinearMap.hasFDerivAt.comp x (hP x).hasFDerivAt).fderiv).symm
  change Continuous (fun x => j.postcomp (fderiv ℝ P x))
  simp_rw [he]
  exact (hC.fderiv_right (m := 0) (by norm_num)).continuous

end MO418506

namespace MO418506

open MeasureTheory Metric Set
open scoped Topology ContDiff Manifold RealInnerProductSpace

private noncomputable def rotationBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem inInnerCollar (V : SphereFour → Ambient5) (x : Ambient5) (hx : ‖x‖ < 1) :
    radialTurn rotationBump V =ᶠ[𝓝 x] (fun y => -y) := by
  have hopen : IsOpen {y : Ambient5 | ‖y‖ < 1} := isOpen_lt continuous_norm continuous_const
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact radialTurn_inner rotationBump V (show ‖y‖ ≤ 1 from hy.le)

private theorem inOuterCollar (V : SphereFour → Ambient5) (x : Ambient5) (hx : 2 < ‖x‖) :
    radialTurn rotationBump V =ᶠ[𝓝 x] id := by
  have hopen : IsOpen {y : Ambient5 | 2 < ‖y‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact radialTurn_outer rotationBump V (show 2 ≤ ‖y‖ from hy.le)

private theorem pullbackDifferenceCompact (V : SphereFour → Ambient5) :
    HasCompactSupport (fun x =>
      (witnessPrimitive (radialTurn rotationBump V x)).compContinuousLinearMap
        (fderiv ℝ (radialTurn rotationBump V) x) + (-1 : ℝ) • witnessPrimitive x) := by
  apply (isCompact_closedBall (0 : Ambient5) 2).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro x hs
  by_contra hx
  have h : 2 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hr := inOuterCollar V x h
  apply hs
  change (witnessPrimitive (radialTurn rotationBump V x)).compContinuousLinearMap
    (fderiv ℝ (radialTurn rotationBump V) x) + (-1 : ℝ) • witnessPrimitive x = 0
  rw [hr.eq_of_nhds, hr.fderiv_eq, fderiv_id]
  ext w
  simp

private theorem reflectedValue (V : SphereFour → Ambient5)
    (hV : ∀ p : SphereFour, ⟪(p : Ambient5), V p⟫ = 0 ∧ ‖V p‖ = 1)
    (x : Ambient5) :
    extDeriv witnessPrimitive (radialTurn rotationBump V x)
      (fun i => fderiv ℝ (radialTurn rotationBump V) x (fixedFrame i)) =
      -extDeriv witnessPrimitive x fixedFrame := by
  by_cases hx : ‖x‖ < 1
  · have hr := inInnerCollar V x hx
    rw [hr.eq_of_nhds, hr.fderiv_eq]
    have hd : fderiv ℝ (fun y : Ambient5 => -y) x = -(ContinuousLinearMap.id ℝ Ambient5) :=
      (hasFDerivAt_id x).neg.fderiv
    rw [hd]
    change extDeriv witnessPrimitive (-x) (fun i => -fixedFrame i) = _
    rw [show (fun i : Fin 5 => -fixedFrame i) = (fun i : Fin 5 => (-1 : ℝ) • fixedFrame i)
      from funext (fun i => (neg_one_smul ℝ (fixedFrame i)).symm)]
    rw [ContinuousAlternatingMap.map_smul_univ, witnessDerivative_at_frame,
      witnessDerivative_at_frame, density5_neg]
    norm_num
  · have hx' : 1 ≤ ‖x‖ := le_of_not_gt hx
    have hy : 1 ≤ ‖radialTurn rotationBump V x‖ := (radialTurn_norm rotationBump hV x).symm.rec hx'
    rw [derivative_eq_zero_of_one_le_norm hx', derivative_eq_zero_of_one_le_norm hy]
    simp

/-- Smooth hairy-ball theorem on the four-sphere using Euclidean Stokes. -/
theorem noSmoothNonvanishingTangentOnSphere4
    (X : (p : SphereFour) → TangentSpace (𝓡 4) p)
    (hs : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) p (X p))) :
    ∃ p, X p = 0 := by
  by_contra! hnz
  obtain ⟨V,hVs,hV⟩ := normalizedAmbientTangent X hs hnz
  have hFsmooth := radialTurn_smooth rotationBump hVs
  have hF : ContDiff ℝ 2 (radialTurn rotationBump V) := hFsmooth.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  apply no_flip_exact_integral (μ := volume) fixedFrame hF witnessPrimitive_smooth
    (smoothPullback hF witnessPrimitive_smooth) (pullbackDifferenceCompact V) (reflectedValue V hV)
  simp_rw [witnessDerivative_at_frame]
  exact density5_integral_pos.ne'


end MO418506

namespace MO418506

open MeasureTheory Metric

/-- Components of the unit radial field in an axial stereographic chart.
Mathlib's stereographic inverse has conformal factor 4/(‖x‖²+4). -/
noncomputable def poleChartComponent (i : Fin 4) (x : E4) : ℝ :=
  (‖x‖ / 4 + ‖x‖⁻¹) * x i

theorem poleChartComponent_differentiableAt (i : Fin 4) {x : E4} (hx : x ≠ 0) :
    DifferentiableAt ℝ (poleChartComponent i) x := by
  have h := (contDiffAt_norm ℝ (n := 1) hx).differentiableAt one_ne_zero
  have hl : DifferentiableAt ℝ (fun y : E4 => ‖y‖ / 4) x := by
    simpa only [div_eq_mul_inv, one_div, one_mul, mul_comm] using h.const_mul (1 / 4 : ℝ)
  exact (hl.add (h.inv (norm_ne_zero_iff.mpr hx))).mul
    ((EuclideanSpace.proj i : E4 →L[ℝ] ℝ).differentiableAt)

private theorem poleChartComponent_measurable (i : Fin 4) :
    Measurable (poleChartComponent i) :=
  ((measurable_norm.div_const 4).add measurable_norm.inv).mul
    (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).continuous.measurable

theorem poleChartComponent_bound (i : Fin 4) {x : E4} (hball : ‖x‖ ≤ 1) :
    ‖poleChartComponent i x‖ ≤ 2 := by
  by_cases hx : x = 0
  · simp [hx, poleChartComponent]
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [poleChartComponent, norm_mul, Real.norm_eq_abs (‖x‖ / 4 + ‖x‖⁻¹),
    abs_of_nonneg (by positivity : 0 ≤ ‖x‖ / 4 + ‖x‖⁻¹)]
  calc
    _ ≤ (‖x‖ / 4 + ‖x‖⁻¹) * ‖x‖ :=
      mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (by positivity)
    _ = ‖x‖ ^ 2 / 4 + 1 := by field_simp
    _ ≤ 2 := by nlinarith [mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hball)]

theorem poleChartComponent_memLp (i : Fin 4) :
    MemLp (poleChartComponent i) 2 (volume.restrict (ball 0 1)) := by
  let : IsFiniteMeasure (volume.restrict (ball (0 : E4) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  apply MemLp.of_bound (poleChartComponent_measurable i).aestronglyMeasurable 2
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [mem_ball, dist_zero_right] at hx
  exact poleChartComponent_bound i hx.le

theorem poleChartPartial_bound (i j : Fin 4) {x : E4} (hx : x ≠ 0) (hball : ‖x‖ ≤ 1) :
    ‖fderiv ℝ (poleChartComponent i) x (EuclideanSpace.single j 1)‖ ≤ 3 / ‖x‖ := by
  let e : E4 := EuclideanSpace.single j 1
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hd := (contDiffAt_norm ℝ (n := 1) hx).differentiableAt one_ne_zero
  have hn := hd.hasFDerivAt
  let N := fderiv ℝ (fun y : E4 => ‖y‖) x
  have hN : ‖N e‖ ≤ 1 := by
    calc
      _ ≤ ‖N‖ * ‖e‖ := N.le_opNorm e
      _ = 1 := by rw [norm_fderiv_norm hd]; simp [e]
  have hE : ‖e i‖ ≤ 1 := (PiLp.norm_apply_le e i).trans (by simp [e])
  have hX : ‖x i‖ ≤ r := PiLp.norm_apply_le x i
  have hl : HasFDerivAt (fun y : E4 => ‖y‖ / 4) ((1 / 4 : ℝ) • N) x := by
    simpa only [div_eq_mul_inv, one_div, one_mul, mul_comm] using hn.const_mul (1 / 4 : ℝ)
  have huv : HasFDerivAt (fun y : E4 => ‖y‖⁻¹)
      ((-(r ^ 2)⁻¹) • N) x := by
    have hh := (hasDerivAt_inv hr.ne').hasFDerivAt.comp x hn
    refine hh.congr_fderiv ?_
    ext e'
    simp [N, r, mul_comm]
  have hscale := hl.add huv
  have hp := (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).hasFDerivAt (x := x)
  have heq : fderiv ℝ (poleChartComponent i) x e =
      (r / 4 + r⁻¹) * e i + x i * (N e / 4 + (-(r ^ 2)⁻¹) * N e) := by
    have hprod : HasFDerivAt (poleChartComponent i) _ x := hscale.mul hp
    rw [hprod.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    change (r / 4 + r⁻¹) * e i + x i * (1 / 4 * N e + _) = _
    ring
  change ‖fderiv ℝ (poleChartComponent i) x e‖ ≤ 3 / r
  rw [heq]
  calc
    _ ≤ ‖(r / 4 + r⁻¹) * e i‖ + ‖x i * (N e / 4 + (-(r ^ 2)⁻¹) * N e)‖ :=
      norm_add_le _ _
    _ ≤ (r / 4 + r⁻¹) + r * (1 / 4 + (r ^ 2)⁻¹) := by
      rw [norm_mul, norm_mul, Real.norm_eq_abs (r / 4 + r⁻¹),
        abs_of_nonneg (by positivity : 0 ≤ r / 4 + r⁻¹)]
      apply add_le_add
      · calc
          _ ≤ (r / 4 + r⁻¹) * 1 := mul_le_mul_of_nonneg_left hE (by positivity)
          _ = _ := mul_one _
      · refine mul_le_mul hX ?_ (norm_nonneg _) hr.le
        calc
          _ ≤ ‖N e / 4‖ + ‖(-(r ^ 2)⁻¹) * N e‖ := norm_add_le _ _
          _ = ‖N e‖ / 4 + (r ^ 2)⁻¹ * ‖N e‖ := by
            rw [norm_div, norm_mul, norm_neg, Real.norm_eq_abs ((r ^ 2)⁻¹),
              abs_of_nonneg (by positivity : 0 ≤ (r ^ 2)⁻¹)]
            norm_num
          _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hN (by norm_num))
            (by simpa only [mul_one] using
              mul_le_mul_of_nonneg_left hN (show 0 ≤ (r ^ 2)⁻¹ by positivity))
    _ ≤ 3 / r := by
      apply (le_div_iff₀ hr).mpr
      have hr₁ : r ≤ 1 := hball
      field_simp
      nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr₁), sq_nonneg r]

theorem poleChartPartial_memLp (i j : Fin 4) :
    MemLp (fun x => fderiv ℝ (poleChartComponent i) x (EuclideanSpace.single j 1))
      2 (volume.restrict (ball 0 1)) := by
  apply memLp_of_poleBound
  · exact (measurable_fderiv_apply_const ℝ (poleChartComponent i)
      (EuclideanSpace.single j 1)).aestronglyMeasurable
  · have hne : ∀ᵐ x : E4 ∂volume, x ≠ 0 := by
      simpa only [Set.mem_singleton_iff] using (Set.countable_singleton (0 : E4)).ae_notMem volume
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne] with x hb hx
    rw [mem_ball, dist_zero_right] at hb
    simpa [Real.rpow_neg_one, div_eq_mul_inv] using poleChartPartial_bound i j hx hb.le

end MO418506

/-
The coordinate and measure transport adapts Sébastien Gouëzel's
Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts (copyright 2024,
Apache-2.0), at Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474.
-/

namespace MO418506

open MeasureTheory Measure Set Module Topology

/-- Integration by parts for the classical derivative away from finitely many
points. Transport to parallel lines and discard only the null set of lines
that meet an exceptional point. The coordinate and measure transport follows
Mathlib's line-derivative integration-by-parts proof. -/
theorem fderiv_ibp_finite_exception
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
    (h2 : 2 ≤ finrank ℝ E) (bad : Finset E) {f φ : E → ℝ} {v : E}
    (hfφ : Integrable (fun x => f x * φ x) μ)
    (hdfφ : Integrable (fun x => fderiv ℝ f x v * φ x) μ)
    (hfdφ : Integrable (fun x => f x * fderiv ℝ φ x v) μ)
    (hf : ∀ x ∉ bad, ∀ _ : x ∈ tsupport φ, DifferentiableAt ℝ f x)
    (hφ : Differentiable ℝ φ) :
    ∫ x, f x * fderiv ℝ φ x v ∂μ = -∫ x, fderiv ℝ f x v * φ x ∂μ := by
  classical
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have : Nontrivial E := nontrivial_iff.2 ⟨v, 0, hv⟩
  let n := finrank ℝ E
  let E' := Fin (n - 1) → ℝ
  have hn : 2 ≤ n := h2
  let : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  let : Nontrivial E' := by dsimp [E']; infer_instance
  obtain ⟨L, hL⟩ : ∃ L : E ≃L[ℝ] (E' × ℝ), L v = (0, 1) := by
    have hdim : finrank ℝ (E' × ℝ) = n := by
      simpa [n, E'] using Nat.sub_add_cancel (finrank_pos (R := ℝ) (M := E))
    let L₀ : E ≃L[ℝ] (E' × ℝ) := (ContinuousLinearEquiv.ofFinrankEq hdim).symm
    obtain ⟨M, hM⟩ : ∃ M : (E' × ℝ) ≃L[ℝ] (E' × ℝ), M (L₀ v) = (0, 1) := by
      apply SeparatingDual.exists_continuousLinearEquiv_apply_eq
      · simpa using hv
      · simp
    exact ⟨L₀.trans M, by simp [hM]⟩
  let ν := Measure.map L μ
  let m : Measure E' := addHaar
  have hm : m.prod volume = addHaarScalarFactor (m.prod volume) ν • ν :=
    isAddLeftInvariant_eq_smul _ _
  let F (x : E' × ℝ) := f (L.symm x)
  let P (x : E' × ℝ) := φ (L.symm x)
  let DF (x : E' × ℝ) := fderiv ℝ f (L.symm x) v
  let DP (x : E' × ℝ) := fderiv ℝ φ (L.symm x) v
  have hLemb : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have transport {g : E → ℝ} (hg : Integrable g μ) :
      Integrable (fun x => g (L.symm x)) (m.prod volume) := by
    rw [hm]
    apply Integrable.smul_measure_nnreal
    simpa [ν, hLemb.integrable_map_iff, Function.comp_def] using hg
  have hdir : L.symm (0, 1) = v := by rw [← hL]; exact L.symm_apply_apply v
  have line (x : E') (t : ℝ) : HasDerivAt (fun s : ℝ => L.symm (x, s)) v t := by
    rw [← hdir]
    exact (L.symm : (E' × ℝ) →L[ℝ] E).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  let excluded : Finset E' := bad.image (fun a => (L a).1)
  have hprod : ∫ x, F x * DP x ∂(m.prod volume) =
      -∫ x, DF x * P x ∂(m.prod volume) := by
    refine productIBPFiniteException m excluded (transport hfφ) (transport hdfφ)
      (transport hfdφ) ?_ ?_
    · intro x hx t ht
      have hxb : L.symm (x, t) ∉ bad := by
        intro h
        apply hx
        exact Finset.mem_image.mpr ⟨_, h, by simp⟩
      have hts : L.symm (x, t) ∈ tsupport φ :=
        (tsupport_comp_subset_preimage (f := fun t : ℝ => L.symm (x, t))
          φ (by fun_prop)) ht
      exact (hf _ hxb hts).hasFDerivAt.comp_hasDerivAt t (line x t)
    · intro x _ t _
      exact (hφ _).hasFDerivAt.comp_hasDerivAt t (line x t)
  have hν : ν = addHaarScalarFactor ν (m.prod volume) • (m.prod volume) :=
    isAddLeftInvariant_eq_smul _ _
  have hprod' : ∫ x, F x * DP x ∂ν = -∫ x, DF x * P x ∂ν := by
    rw [hν, integral_smul_nnreal_measure, integral_smul_nnreal_measure, hprod, smul_neg]
  have hμ : μ = Measure.map L.symm ν := by
    simp [ν, Measure.map_map L.symm.continuous.measurable L.continuous.measurable]
  have hS : IsClosedEmbedding L.symm := L.symm.toHomeomorph.isClosedEmbedding
  simpa [hμ, hS.integral_map, F, P, DF, DP] using hprod'


end MO418506

namespace MO418506

open MeasureTheory Set Metric
open scoped ContDiff

/-- Locally square-integrable classical derivatives give the required
integration by parts across finitely many points, on any patch in E4. -/
theorem restricted_fderiv_ibp_finite_exception
    (U : Set E4) (bad : Finset E4) {f φ : E4 → ℝ} (v : E4)
    (hf : ∀ x ∈ U, x ∉ bad → DifferentiableAt ℝ f x)
    (hLf : MemLp f 2 (volume.restrict U))
    (hLd : MemLp (fun x => fderiv ℝ f x v) 2 (volume.restrict U))
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    (∫ x in U, f x * fderiv ℝ φ x v) = -∫ x in U, fderiv ℝ f x v * φ x := by
  have hdφ : Continuous fun x => fderiv ℝ φ x v :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hLφ : MemLp φ 2 (volume.restrict U) :=
    (hφ.continuous.memLp_of_hasCompactSupport (μ := volume) hc).restrict U
  have hLφ' : MemLp (fun x => fderiv ℝ φ x v) 2 (volume.restrict U) :=
    (hdφ.memLp_of_hasCompactSupport (μ := volume) (hc.fderiv_apply ℝ v)).restrict U
  have hzφ (x : E4) (hx : x ∉ U) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hx (hs hm))
  have hzdφ (x : E4) (hx : x ∉ U) : fderiv ℝ φ x v = 0 := by
    simp only [fderiv_of_notMem_tsupport ℝ (fun hm => hx (hs hm)), zero_apply]
  have I0 : Integrable (fun x => f x * φ x) volume :=
    IntegrableOn.integrable_of_forall_notMem_eq_zero (hLf.integrable_mul hLφ)
      (fun x hx => mul_eq_zero.mpr (Or.inr (hzφ x hx)))
  have I1 : Integrable (fun x => fderiv ℝ f x v * φ x) volume :=
    IntegrableOn.integrable_of_forall_notMem_eq_zero (hLd.integrable_mul hLφ)
      (fun x hx => mul_eq_zero.mpr (Or.inr (hzφ x hx)))
  have I2 : Integrable (fun x => f x * fderiv ℝ φ x v) volume :=
    IntegrableOn.integrable_of_forall_notMem_eq_zero (hLf.integrable_mul hLφ')
      (fun x hx => mul_eq_zero.mpr (Or.inr (hzdφ x hx)))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => mul_eq_zero.mpr (Or.inr (hzdφ x hx))),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => mul_eq_zero.mpr (Or.inr (hzφ x hx)))]
  exact fderiv_ibp_finite_exception volume (by simp [E4]) bad I0 I1 I2
    (fun x hxb hxt => hf x (hs hxt) hxb) (hφ.differentiable (by simp))

/-- The coordinate model at one stereographic pole has all components and all
weak first partials in L² on the unit ball, including at the pole. -/
theorem poleChart_weak_partials (i : Fin 4) :
    MemLp (poleChartComponent i) 2 (volume.restrict (ball 0 1)) ∧
      ∀ j, MemLp (fun x => fderiv ℝ (poleChartComponent i) x (EuclideanSpace.single j 1))
          2 (volume.restrict (ball 0 1)) ∧
        ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 1 →
          (∫ x in ball 0 1, poleChartComponent i x *
              fderiv ℝ φ x (EuclideanSpace.single j 1)) =
            -∫ x in ball 0 1, fderiv ℝ (poleChartComponent i) x
                (EuclideanSpace.single j 1) * φ x := by
  classical
  refine ⟨poleChartComponent_memLp i, fun j => ⟨poleChartPartial_memLp i j, ?_⟩⟩
  intro φ hφ hc hs
  refine restricted_fderiv_ibp_finite_exception (ball 0 1) {0}
    (EuclideanSpace.single j 1) ?_ (poleChartComponent_memLp i)
    (poleChartPartial_memLp i j) hφ hc hs
  exact fun x _ hx => poleChartComponent_differentiableAt i (by simpa using hx)


end MO418506

namespace MO418506

open Bundle Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold

local instance : Fact (Module.finrank ℝ Ambient5 = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

noncomputable def axialVector (y : E4) : E4 := (‖y‖ / 4 + ‖y‖⁻¹) • y

/-- Transport the explicit radial field by the inverse of the chart centered
at the pole p. The chart excludes the antipode; set the field to zero there. -/
noncomputable def axialTangent (p : SphereFour) (q : SphereFour) :
    TangentSpace (𝓡 4) q := by
  classical
  let c := extChartAt (𝓡 4) p
  exact if q ∈ c.source then
    (mfderivWithin 𝓘(ℝ, E4) (𝓡 4) c.symm (range (𝓡 4)) (c q))
      (axialVector (c q))
    else 0

theorem axialChart_target (p : SphereFour) :
    (extChartAt (𝓡 4) p).target = univ := by
  rw [extChartAt_target]
  have ht : (chartAt E4 p).target = univ := stereographic'_target (-p)
  simp [ht]

/-- The literal tangent-bundle trivialization used in the registered problem,
evaluated at the axial chart, recovers the explicit radial component. -/
theorem axialTangent_in_trivialization (p : SphereFour) (y : E4) :
    let q := (extChartAt (𝓡 4) p).symm y
    (trivializationAt E4 (TangentSpace (𝓡 4)) p
      (TotalSpace.mk' E4 q (axialTangent p q))).2 = axialVector y := by
  classical
  let c := extChartAt (𝓡 4) p
  let q := c.symm y
  have hy : y ∈ c.target := by
    change y ∈ (extChartAt (𝓡 4) p).target
    rw [axialChart_target]
    exact mem_univ _
  have hq : q ∈ c.source := c.map_target hy
  have hq' : q ∈ (chartAt E4 p).source := by
    rw [← extChartAt_source (𝓡 4) p]
    exact hq
  have hcq : c q = y := c.right_inv hy
  have hcoord :
      tangentCoordChange (𝓡 4) q p q = mfderiv (𝓡 4) 𝓘(ℝ,E4) c q := by
    exact (mfderiv_chartAt_eq_tangentCoordChange hq').symm.trans
      (hasMFDerivAt_extChartAt hq').mfderiv.symm
  have hax :
      axialTangent p q =
        mfderivWithin 𝓘(ℝ, E4) (𝓡 4) c.symm (range (𝓡 4)) y (axialVector y) := by
    change (if q ∈ c.source then
      (mfderivWithin 𝓘(ℝ, E4) (𝓡 4) c.symm (range (𝓡 4)) (c q))
        (axialVector (c q)) else 0) = _
    rw [if_pos hq, hcq]
  have hinv := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 4) hy
  have hvec := congrArg (fun m : E4 →L[ℝ] E4 => m (axialVector y)) hinv
  change (trivializationAt E4 (TangentSpace (𝓡 4)) p (TotalSpace.mk' E4 q
    (axialTangent p q))).2 = _
  rw [TangentBundle.trivializationAt_apply]
  change (tangentCoordChange (𝓡 4) q p q (axialTangent p q)) = _
  rw [hcoord, hax]
  exact hvec


end MO418506

namespace MO418506

open Bundle Manifold Metric
open scoped ContDiff Manifold RealInnerProductSpace

local instance : Fact (Module.finrank ℝ Ambient5 = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

noncomputable def axialIsometry (a : SphereFour) : E4 →L[ℝ] Ambient5 :=
  (ℝ ∙ (a : Ambient5))ᗮ.subtypeL.comp
    (OrthonormalBasis.fromOrthogonalSpanSingleton 4
      (ne_zero_of_mem_unit_sphere a)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem axialIsometry_norm (a : SphereFour) (y : E4) : ‖axialIsometry a y‖ = ‖y‖ :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton 4
    (ne_zero_of_mem_unit_sphere a)).repr.symm.norm_map y

theorem axialIsometry_orthogonal (a : SphereFour) (y : E4) :
    ⟪(a : Ambient5), axialIsometry a y⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    ((OrthonormalBasis.fromOrthogonalSpanSingleton 4
      (ne_zero_of_mem_unit_sphere a)).repr.symm y).property

private noncomputable def stereoAmbient (a : SphereFour) (y : E4) : Ambient5 :=
  (4 / (‖y‖ ^ 2 + 4)) • axialIsometry a y +
    (1 - 8 / (‖y‖ ^ 2 + 4)) • (a : Ambient5)

theorem stereographic_inverse_ambient (a : SphereFour) (y : E4) :
    ((stereographic' 4 a).symm y : Ambient5) = stereoAmbient a y := by
  rw [stereographic'_symm_apply]
  change (‖axialIsometry a y‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • axialIsometry a y +
    (‖axialIsometry a y‖ ^ 2 + 4)⁻¹ • (‖axialIsometry a y‖ ^ 2 - 4) • (a : Ambient5) = _
  rw [axialIsometry_norm]
  unfold stereoAmbient
  simp only [smul_smul]
  have h : ‖y‖ ^ 2 + 4 ≠ 0 := by positivity
  congr 2 <;> field_simp
  ring

private theorem stereoAmbient_differentiable (a : SphereFour) :
    Differentiable ℝ (stereoAmbient a) := by
  have hq : Differentiable ℝ (fun y : E4 => ‖y‖ ^ 2 + 4) :=
    (contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero |>.add_const 4
  have hz (y : E4) : ‖y‖ ^ 2 + 4 ≠ 0 := by positivity
  have hk (k : ℝ) : Differentiable ℝ (fun y : E4 => k / (‖y‖ ^ 2 + 4)) := by
    have hc : Differentiable ℝ (fun _ : E4 => k) := differentiable_const _
    have heq : (fun y : E4 => k / (‖y‖ ^ 2 + 4)) =
        (fun _ : E4 => k) * (fun y : E4 => ‖y‖ ^ 2 + 4)⁻¹ := by
      funext y
      change k / (‖y‖ ^ 2 + 4) = k * (‖y‖ ^ 2 + 4)⁻¹
      exact div_eq_mul_inv _ _
    rw [heq]
    exact hc.mul (hq.inv hz)
  exact ((hk 4).smul (axialIsometry a).differentiable).add
    (((differentiable_const 1).sub (hk 8)).smul (differentiable_const (a : Ambient5)))

/-- The pushforward of the radial vector is the unnormalized height gradient.
Only differentiation along a single radial line is used here. -/
theorem stereo_radial_fderiv (a : SphereFour) (y : E4) :
    fderiv ℝ (fun w : E4 => ((stereographic' 4 a).symm w : Ambient5)) y y =
      let p : Ambient5 := (stereographic' 4 a).symm y
      (a : Ambient5) - ⟪(a : Ambient5), p⟫ • p := by
  simp_rw [stereographic_inverse_ambient]
  let s := ‖y‖ ^ 2
  let d := s + 4
  have hd : d ≠ 0 := by dsimp [d, s]; positivity
  have ht : HasDerivAt (fun t : ℝ => t ^ 2 * s + 4) (2 * s) 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const s).add_const 4
  have hden : (1 : ℝ) ^ 2 * s + 4 ≠ 0 := by simpa [d] using hd
  have hnum : HasDerivAt (fun t : ℝ => 4 * t) 4 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_mul 4
  have hk : HasDerivAt (fun t : ℝ => 4 * t / (t ^ 2 * s + 4))
      (4 * (4 - s) / d ^ 2) 1 := by
    apply (hnum.fun_div ht hden).congr_deriv
    simp only [one_pow, one_mul, mul_one, d]
    ring
  have hl : HasDerivAt (fun t : ℝ => 1 - 8 / (t ^ 2 * s + 4))
      (16 * s / d ^ 2) 1 := by
    apply ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub
      ((hasDerivAt_const (1 : ℝ) (8 : ℝ)).fun_div ht hden)).congr_deriv
    simp only [one_pow, one_mul, zero_mul, zero_sub, d]
    ring
  have hcurv : (fun t : ℝ => stereoAmbient a (t • y)) =
      fun t => (4 * t / (t ^ 2 * s + 4)) • axialIsometry a y +
        (1 - 8 / (t ^ 2 * s + 4)) • (a : Ambient5) := by
    funext t
    have hn : ‖t • y‖ ^ 2 = t ^ 2 * s := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [stereoAmbient, hn, map_smul, smul_smul, div_mul_eq_mul_div]
  have hrad : HasDerivAt (fun t : ℝ => t • y) y 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
  have ha : HasDerivAt (fun t : ℝ => stereoAmbient a (t • y))
      (fderiv ℝ (stereoAmbient a) y y) 1 := by
    exact (stereoAmbient_differentiable a y).hasFDerivAt.comp_hasDerivAt_of_eq 1 hrad
      (one_smul ℝ y).symm
  have hb := (hk.smul_const (axialIsometry a y)).add (hl.smul_const (a : Ambient5))
  rw [hcurv] at ha
  rw [ha.unique hb]
  have hheight : ⟪(a : Ambient5), stereoAmbient a y⟫ = 1 - 8 / d := by
    have haOne : ‖(a : Ambient5)‖ = 1 := norm_eq_of_mem_sphere a
    simp [stereoAmbient, d, s, real_inner_smul_right, inner_add_right,
      axialIsometry_orthogonal, haOne]
  rw [hheight, stereoAmbient, smul_add]
  have equ : 4 * (4 - s) / d ^ 2 = -(1 - 8 / d) * (4 / d) := by
    field_simp
    dsimp [d]
    ring
  have hradial : 16 * s / d ^ 2 = 1 - (1 - 8 / d) ^ 2 := by
    field_simp
    dsimp [d]
    ring
  rw [equ, hradial]
  rw [sub_add_eq_sub_sub]
  change _ • axialIsometry a y + _ • (a : Ambient5) =
    (a : Ambient5) - (1 - 8 / d) • ((4 / d) • axialIsometry a y) -
      (1 - 8 / d) • ((1 - 8 / d) • (a : Ambient5))
  module

/-- The exact normalization needed by the local Sobolev field. -/
theorem stereo_radial_fderiv_norm (a : SphereFour) (y : E4) :
    ‖fderiv ℝ (fun w : E4 => ((stereographic' 4 a).symm w : Ambient5)) y y‖ =
      4 * ‖y‖ / (‖y‖ ^ 2 + 4) := by
  rw [stereo_radial_fderiv]
  let p : Ambient5 := (stereographic' 4 a).symm y
  let d : ℝ := ‖y‖ ^ 2 + 4
  let h : ℝ := ⟪(a : Ambient5), p⟫
  have ha : ‖(a : Ambient5)‖ = 1 := norm_eq_of_mem_sphere a
  have hp : ‖p‖ = 1 := norm_eq_of_mem_sphere ((stereographic' 4 a).symm y)
  have hh : h = 1 - 8 / d := by
    dsimp [h, p]
    rw [stereographic_inverse_ambient]
    simp [stereoAmbient, d, real_inner_smul_right, inner_add_right,
      axialIsometry_orthogonal, ha]
  have hd : 0 < d := by dsimp [d]; positivity
  change ‖(a : Ambient5) - h • p‖ = 4 * ‖y‖ / d
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real, norm_smul, hp, ha, mul_one,
    real_inner_smul_right, Real.norm_eq_abs, sq_abs]
  change 1 ^ 2 - 2 * (h * h) + h ^ 2 = _
  rw [hh]
  field_simp
  dsimp [d]
  ring


end MO418506

namespace MO418506

open Bundle Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold

local instance : Fact (Module.finrank ℝ Ambient5 = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

theorem axialTangent_ambient_unit_in_chart (p : SphereFour) (y : E4) (hy0 : y ≠ 0) :
    ‖ambientTangent (axialTangent p) ((extChartAt (𝓡 4) p).symm y)‖ = 1 := by
  classical
  let c := extChartAt (𝓡 4) p
  let q := c.symm y
  have hy : y ∈ c.target := by
    change y ∈ (extChartAt (𝓡 4) p).target
    rw [axialChart_target]
    exact mem_univ _
  have hq : q ∈ c.source := c.map_target hy
  have hcq : c q = y := c.right_inv hy
  have hax :
      axialTangent p q =
        mfderivWithin 𝓘(ℝ, E4) (𝓡 4) c.symm (range (𝓡 4)) y (axialVector y) := by
    change (if q ∈ c.source then
      (mfderivWithin 𝓘(ℝ, E4) (𝓡 4) c.symm (range (𝓡 4)) (c q))
        (axialVector (c q)) else 0) = _
    rw [if_pos hq, hcq]
  have hc : MDifferentiableWithinAt 𝓘(ℝ,E4) (𝓡 4) c.symm (range (𝓡 4)) y :=
    mdifferentiableWithinAt_extChartAt_symm hy
  have hinc : MDifferentiableAt (𝓡 4) 𝓘(ℝ,Ambient5)
      ((↑) : SphereFour → Ambient5) q :=
    (contMDiff_coe_sphere q).mdifferentiableAt one_ne_zero
  have hu : UniqueMDiffWithinAt 𝓘(ℝ,E4) (range (𝓡 4)) y := by
    apply (𝓡 4).uniqueMDiffOn
    exact extChartAt_target_subset_range p hy
  have hchain := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ,E4)) (I' := 𝓡 4) (I'' := 𝓘(ℝ, Ambient5))
    (f := (c.symm : E4 → SphereFour)) (g := ((↑) : SphereFour → Ambient5)) y hinc hc hu
  rw [mfderivWithin_eq_fderivWithin, ModelWithCorners.range_eq_univ,
    fderivWithin_univ] at hchain
  have hv := congrArg (fun m : E4 →L[ℝ] Ambient5 => m (axialVector y)) hchain
  change ‖ambientTangent (axialTangent p) q‖ = 1
  rw [ambientTangent, hax]
  rw [← show fderiv ℝ (fun w : E4 => (c.symm w : Ambient5)) y (axialVector y) =
      (mvfderiv (𝓡 4) ((↑) : SphereFour → Ambient5) q)
        (mfderivWithin 𝓘(ℝ,E4) (𝓡 4) c.symm (range (𝓡 4)) y (axialVector y)) by
      rw [mvfderiv, ContinuousLinearMap.comp_apply, ModelWithCorners.range_eq_univ]
      exact hv]
  change ‖fderiv ℝ (fun w : E4 => ((stereographic' 4 (-p)).symm w : Ambient5)) y
      (axialVector y)‖ = 1
  rw [axialVector, map_smul, norm_smul, stereo_radial_fderiv_norm]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖y‖ / 4 + ‖y‖⁻¹)]
  have hr : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
  field_simp


end MO418506

namespace MO418506

open Bundle Filter Function Manifold Metric Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

local instance : Fact (Module.finrank ℝ Ambient5 = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

abbrev SphereTangent := TangentSpace (𝓡 4) (M := SphereFour)

noncomputable def roundD (p : SphereFour) : SphereTangent p →L[ℝ] Ambient5 :=
  mvfderiv (𝓡 4) ((↑) : SphereFour → Ambient5) p

private noncomputable def ambientBilin : Ambient5 →L[ℝ] Ambient5 →L[ℝ] ℝ :=
  innerSL ℝ

private noncomputable def roundInnerModel (A : E4 →L[ℝ] Ambient5) :
    E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  ambientBilin.bilinearComp A A

noncomputable def roundInner (p : SphereFour) :
    SphereTangent p →L[ℝ] SphereTangent p →L[ℝ] ℝ :=
  show E4 →L[ℝ] E4 →L[ℝ] ℝ from roundInnerModel (roundD p)

theorem roundInner_apply (p : SphereFour) (v w : SphereTangent p) :
    roundInner p v w = ⟪roundD p v, roundD p w⟫ := rfl

private theorem roundInner_bounded (p : SphereFour) :
    Bornology.IsVonNBounded ℝ {v : SphereTangent p | roundInner p v v < 1} := by
  let A : E4 →L[ℝ] Ambient5 := roundD p
  have hA : Injective A := injective_mvfderiv_subtypeVal_sphere p
  obtain ⟨K, _, hK⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hA
  change Bornology.IsVonNBounded ℝ {v : E4 | roundInner p v v < 1}
  apply (NormedSpace.isVonNBounded_iff ℝ).2
  refine (hK.isBounded_preimage (s := ball 0 1) isBounded_ball).subset ?_
  intro v hv
  have hv' : ⟪A v, A v⟫ < 1 := hv
  rw [real_inner_self_eq_norm_sq] at hv' 
  change A v ∈ ball (0 : Ambient5) 1
  rw [mem_ball, dist_zero_right]
  change ‖A v‖ < 1
  nlinarith [norm_nonneg (A v)]

private noncomputable def roundDInChart (p q : SphereFour) : E4 →L[ℝ] Ambient5 :=
  (roundD q).comp ((trivializationAt E4 SphereTangent p).symmL ℝ q)

theorem roundDInChart_contMDiffAt (p : SphereFour) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, E4 →L[ℝ] Ambient5) ∞ (roundDInChart p) p := by
  let f : SphereFour → Ambient5 := Subtype.val
  have hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, Ambient5) ∞ f p := contMDiff_coe_sphere p
  have h := hf.mfderiv_const (m := ∞) (by simp)
  apply h.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro q
  change roundDInChart p q =
    ContinuousLinearMap.inCoordinates E4 SphereTangent Ambient5
      (TangentSpace 𝓘(ℝ, Ambient5)) p q (f p) (f q)
      (mfderiv (𝓡 4) 𝓘(ℝ, Ambient5) f q)
  rw [ContinuousLinearMap.inCoordinates, TangentBundle.continuousLinearMapAt_model_space]
  rfl

set_option synthInstance.maxHeartbeats 180000 in
private theorem roundInnerInChart_contMDiffAt (p : SphereFour) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ) ∞
      (fun q => roundInnerModel (roundDInChart p q)) p := by
  have hA := roundDInChart_contMDiffAt p
  have hB : ContMDiffAt (𝓡 4) 𝓘(ℝ, Ambient5 →L[ℝ] E4 →L[ℝ] ℝ) ∞
      (fun q => ContinuousLinearMap.precompL E4 ambientBilin (roundDInChart p q)) p := by
    let L : (E4 →L[ℝ] Ambient5) →L[ℝ] Ambient5 →L[ℝ] E4 →L[ℝ] ℝ :=
      ContinuousLinearMap.precompL E4 ambientBilin
    have hL : ContDiff ℝ ∞ L :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E4 →L[ℝ] Ambient5)
        (F := Ambient5 →L[ℝ] E4 →L[ℝ] ℝ) (n := ∞) L
    exact hL.contDiffAt.contMDiffAt.comp p hA
  have hC := hB.clm_comp hA
  convert hC using 1
  funext q
  ext v w
  change ⟪roundDInChart p q v, roundDInChart p q w⟫ =
    ⟪roundDInChart p q w, roundDInChart p q v⟫
  exact real_inner_comm _ _

/-- The pullback of the ambient Euclidean metric by the sphere inclusion. -/
noncomputable def roundMetric :
    ContMDiffRiemannianMetric (𝓡 4) ∞ E4 SphereTangent where
  inner := roundInner
  symm := fun p v w => by rw [roundInner_apply, roundInner_apply, real_inner_comm]
  pos := fun p v hv => by
    rw [roundInner_apply, real_inner_self_eq_norm_sq]
    have hi : Injective (roundD p) := injective_mvfderiv_subtypeVal_sphere (n := 4) p
    have h : roundD p v ≠ 0 :=
      fun hz => hv (hi (hz.trans ((roundD p).map_zero).symm))
    exact pow_pos (norm_pos_iff.mpr h) _
  isVonNBounded := roundInner_bounded
  contMDiff := by
    intro p
    rw [contMDiffAt_section p]
    apply (roundInnerInChart_contMDiffAt p).congr_of_eventuallyEq
    filter_upwards [(chartAt E4 p).open_source.mem_nhds (mem_chart_source E4 p)] with q hq
    have hb : q ∈ (trivializationAt E4 SphereTangent p).baseSet := hq
    rw [hom_trivializationAt_apply]
    ext v w
    change ContinuousLinearMap.inCoordinates E4 SphereTangent (E4 →L[ℝ] ℝ)
      (fun x => SphereTangent x →L[ℝ] ℝ) p q p q (roundInner q) v w = _
    rw [inCoordinates_apply_eq₂ hb hb
      (show q ∈ (trivializationAt ℝ (Bundle.Trivial SphereFour ℝ) p).baseSet by simp)]
    simp only [roundInner_apply, roundDInChart, roundInnerModel,
      ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply]
    rw [← Trivialization.symmL_apply (R := ℝ) _ hb v, ← Trivialization.symmL_apply (R := ℝ) _ hb w]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
    rfl


end MO418506

namespace MO418506

open Bundle Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold RealInnerProductSpace

local instance : Fact (Module.finrank ℝ Ambient5 = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

theorem axialChart_source (p : SphereFour) :
    (extChartAt (𝓡 4) p).source = {-p}ᶜ := by
  rw [extChartAt_source]
  exact stereographic'_source (-p)

theorem axialChart_center (p : SphereFour) :
    extChartAt (𝓡 4) p p = 0 := by
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 4
    (ne_zero_of_mem_unit_sphere (-p))).repr
  change U (stereographic (norm_eq_of_mem_sphere (-p)) p) = 0
  rw [stereographic_neg_apply, map_zero]

theorem axialChart_center_iff (p : SphereFour) (y : E4) :
    (extChartAt (𝓡 4) p).symm y = p ↔ y = 0 := by
  let c := extChartAt (𝓡 4) p
  have hy : y ∈ c.target := by
    change y ∈ (extChartAt (𝓡 4) p).target
    rw [axialChart_target]
    exact mem_univ _
  constructor
  · intro h
    rw [← c.right_inv hy, h]
    exact axialChart_center p
  · intro h
    rw [h, ← axialChart_center p]
    exact extChartAt_to_inv p

theorem axialTangent_ambient_in_chart (p : SphereFour) (y : E4) :
    ambientTangent (axialTangent p) ((extChartAt (𝓡 4) p).symm y) =
      fderiv ℝ (fun w : E4 => ((stereographic' 4 (-p)).symm w : Ambient5)) y (axialVector y) := by
  classical
  let c := extChartAt (𝓡 4) p
  let q := c.symm y
  have hy : y ∈ c.target := by
    change y ∈ (extChartAt (𝓡 4) p).target
    rw [axialChart_target]
    exact mem_univ _
  have hq : q ∈ c.source := c.map_target hy
  have hcq : c q = y := c.right_inv hy
  have hax :
      axialTangent p q =
        mfderivWithin 𝓘(ℝ, E4) (𝓡 4) c.symm (range (𝓡 4)) y (axialVector y) := by
    change (if q ∈ c.source then
      (mfderivWithin 𝓘(ℝ, E4) (𝓡 4) c.symm (range (𝓡 4)) (c q))
        (axialVector (c q)) else 0) = _
    rw [if_pos hq, hcq]
  have hc : MDifferentiableWithinAt 𝓘(ℝ,E4) (𝓡 4) c.symm (range (𝓡 4)) y :=
    mdifferentiableWithinAt_extChartAt_symm hy
  have hinc : MDifferentiableAt (𝓡 4) 𝓘(ℝ,Ambient5)
      ((↑) : SphereFour → Ambient5) q :=
    (contMDiff_coe_sphere q).mdifferentiableAt one_ne_zero
  have hu : UniqueMDiffWithinAt 𝓘(ℝ,E4) (range (𝓡 4)) y := by
    apply (𝓡 4).uniqueMDiffOn
    exact extChartAt_target_subset_range p hy
  have hchain := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ,E4)) (I' := 𝓡 4) (I'' := 𝓘(ℝ, Ambient5))
    (f := (c.symm : E4 → SphereFour)) (g := ((↑) : SphereFour → Ambient5)) y hinc hc hu
  rw [mfderivWithin_eq_fderivWithin, ModelWithCorners.range_eq_univ,
    fderivWithin_univ] at hchain
  have hv := congrArg (fun m : E4 →L[ℝ] Ambient5 => m (axialVector y)) hchain
  change ambientTangent (axialTangent p) q = _
  rw [ambientTangent, hax, mvfderiv, ContinuousLinearMap.comp_apply,
    ModelWithCorners.range_eq_univ]
  exact hv.symm

noncomputable def heightDirection (p q : SphereFour) : Ambient5 :=
  (p : Ambient5) - ⟪(p : Ambient5), (q : Ambient5)⟫ • (q : Ambient5)

theorem ambientTangent_axial (p q : SphereFour) :
    ambientTangent (axialTangent p) q =
      ‖heightDirection (-p) q‖⁻¹ • heightDirection (-p) q := by
  classical
  let c := extChartAt (𝓡 4) p
  by_cases hq : q ∈ c.source
  · let y := c q
    have hqy : c.symm y = q := c.left_inv hq
    have hrad :
        fderiv ℝ (fun w : E4 => ((stereographic' 4 (-p)).symm w : Ambient5)) y y =
          heightDirection (-p) q := by
      rw [stereo_radial_fderiv]
      have hm : (stereographic' 4 (-p)).symm y = q := hqy
      simp only [heightDirection, hm]
    have hpush := axialTangent_ambient_in_chart p y
    change ambientTangent (axialTangent p) (c.symm y) = _ at hpush
    rw [hqy, axialVector, map_smul, hrad] at hpush
    rw [hpush]
    by_cases hy : y = 0
    · have hh : heightDirection (-p) q = 0 := by
        rw [hy, map_zero] at hrad
        exact hrad.symm
      rw [hh, smul_zero, smul_zero]
    · have hunit := axialTangent_ambient_unit_in_chart p y hy
      change ‖ambientTangent (axialTangent p) (c.symm y)‖ = 1 at hunit
      rw [hqy, hpush, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ ‖y‖ / 4 + ‖y‖⁻¹)] at hunit
      have hn : ‖heightDirection (-p) q‖ ≠ 0 := by
        intro h
        rw [h, mul_zero] at hunit
        exact zero_ne_one hunit
      have he : ‖y‖ / 4 + ‖y‖⁻¹ = ‖heightDirection (-p) q‖⁻¹ := by
        rw [← one_div (‖heightDirection (-p) q‖)]
        exact (eq_div_iff hn).mpr hunit
      rw [he]
  · have hq' : q = -p := by
      have := hq
      change q ∉ (extChartAt (𝓡 4) p).source at this
      rw [axialChart_source] at this
      simpa only [mem_compl_iff, mem_singleton_iff, not_not] using this
    have hzero : axialTangent p q = 0 := by
      unfold axialTangent
      change (if q ∈ c.source then _ else 0) = 0
      exact if_neg hq
    rw [ambientTangent, hzero, map_zero, hq']
    simp [heightDirection]

theorem axialTangent_opp (p q : SphereFour) :
    axialTangent p q = -axialTangent (-p) q := by
  apply injective_mvfderiv_subtypeVal_sphere q
  rw [map_neg]
  change ambientTangent (axialTangent p) q = -ambientTangent (axialTangent (-p)) q
  rw [ambientTangent_axial, ambientTangent_axial, neg_neg]
  have hneg : heightDirection (-p) q = -heightDirection p q := by
    simp only [heightDirection, coe_neg_sphere, inner_neg_left, neg_smul]
    abel
  simp [hneg]

theorem axialTangent_ambient_unit_off_poles (p q : SphereFour)
    (hp : q ≠ p) (hnp : q ≠ -p) :
    ‖ambientTangent (axialTangent p) q‖ = 1 := by
  let c := extChartAt (𝓡 4) p
  have hq : q ∈ c.source := by
    change q ∈ (extChartAt (𝓡 4) p).source
    rw [axialChart_source]
    exact hnp
  have hv : c.symm (c q) = q := c.left_inv hq
  have hn : c q ≠ 0 := fun h => hp (hv ▸ (axialChart_center_iff p (c q)).2 h)
  have h := axialTangent_ambient_unit_in_chart p (c q) hn
  change ‖ambientTangent (axialTangent p) (c.symm (c q))‖ = 1 at h
  rwa [hv] at h


end MO418506

namespace MO418506

open Filter MeasureTheory Metric Set
open scoped Topology

theorem norm_eventually_bounded {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    {f : X → F} {x : X} (hf : ContinuousAt f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ C := by
  refine ⟨‖f x‖ + 1, by positivity, ?_⟩
  have ht : ∀ᶠ y in 𝓝 x, ‖f y‖ < ‖f x‖ + 1 :=
    hf.norm (Iio_mem_nhds (show ‖f x‖ < ‖f x‖ + 1 by linarith))
  exact ht.mono fun _ h => h.le

private theorem inverseDistanceEnergy_center (z : E4) (r : ℝ) :
    IntegrableOn (fun x : E4 => ‖x - z‖ ^ (-2 : ℝ)) (ball z r) volume := by
  let e : E4 ≃ₜ E4 := Homeomorph.addRight (-z)
  have he : (e : E4 → E4) = fun x => x - z := by funext x; simp [e, sub_eq_add_neg]
  have hPres : MeasurePreserving e volume volume := by
    rw [he]
    exact measurePreserving_sub_right volume z
  have hball : e ⁻¹' ball 0 r = ball z r := by
    ext x
    simp [he, mem_ball, dist_eq_norm]
  have h := (hPres.integrableOn_comp_preimage e.measurableEmbedding).2 (inverseDistanceEnergy r)
  rw [hball] at h
  simpa only [Function.comp_def, he] using h

private theorem integrable_square_poles
    (bad : Finset E4) {f : E4 → ℝ} (hf : ∀ x ∉ bad, ContinuousAt f x)
    (hs : ∀ z ∈ bad, ∃ r > 0, ∃ C : ℝ,
      ∀ x ∈ ball z r, x ∉ bad → ‖f x‖ ≤ C / ‖x - z‖) :
    LocallyIntegrable (fun x => ‖f x‖ ^ 2) volume := by
  have hm : Measurable f := by
    refine measurable_of_countable_not_continuousAt
      (bad.finite_toSet.countable.mono ?_)
    intro x hx
    by_contra hn
    exact hx (hf x hn)
  intro z
  by_cases hz : z ∈ bad
  · obtain ⟨r, hr, C, hC⟩ := hs z hz
    refine ⟨ball z r, ball_mem_nhds z hr, ?_⟩
    apply Integrable.mono' ((inverseDistanceEnergy_center z r).const_mul (C ^ 2))
      (hm.aestronglyMeasurable.restrict.norm.pow 2)
    have hae : ∀ᵐ x ∂(volume : Measure E4), x ∉ bad := bad.finite_toSet.countable.ae_notMem _
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hae] with x hxb hxn
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (C / ‖x - z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC x hxb hxn) 2
      _ = _ := by
        rw [div_eq_mul_inv, mul_pow]
        congr 1
        rw [← Real.rpow_neg_one (‖x - z‖), ← Real.rpow_mul_natCast (norm_nonneg _)]
        norm_num
  · obtain ⟨C, _, hC⟩ := norm_eventually_bounded ((hf z hz).norm.pow 2)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hC
    refine ⟨ball z r, ball_mem_nhds z hr, ?_⟩
    refine Measure.integrableOn_of_bounded (M := C) measure_ball_lt_top.ne
      (hm.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hsub hx

/-- Continuous away from finitely many poles and O(1/r) at each pole implies
square integrability on every relatively compact patch in dimension four. -/
theorem memLp_of_compact_poles
    (bad : Finset E4) {f : E4 → ℝ} (hf : ∀ x ∉ bad, ContinuousAt f x)
    (hs : ∀ z ∈ bad, ∃ r > 0, ∃ C : ℝ,
      ∀ x ∈ ball z r, x ∉ bad → ‖f x‖ ≤ C / ‖x - z‖)
    {U : Set E4} (hU : IsCompact (closure U)) : MemLp f 2 (volume.restrict U) := by
  have hm : Measurable f := by
    refine measurable_of_countable_not_continuousAt
      (bad.finite_toSet.countable.mono ?_)
    intro x hx
    by_contra hn
    exact hx (hf x hn)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable.restrict).mpr
  exact ((integrable_square_poles bad hf hs).integrableOn_isCompact hU).mono_set subset_closure


end MO418506

namespace MO418506

open Filter Function Metric Set
open scoped ContDiff Topology

theorem axialVector_contDiffAt {x : E4} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ axialVector x := by
  have hn := contDiffAt_norm ℝ (n := ∞) hx
  exact ((hn.div_const 4).add (hn.inv (norm_ne_zero_iff.mpr hx))).smul contDiffAt_id

theorem axialVector_norm_le {x : E4} (hx : ‖x‖ ≤ 1) :
    ‖axialVector x‖ ≤ 2 := by
  by_cases hz : x = 0
  · simp [hz, axialVector]
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hz
  rw [axialVector, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ‖x‖ / 4 + ‖x‖⁻¹)]
  calc
    _ = ‖x‖ ^ 2 / 4 + 1 := by field_simp
    _ ≤ 2 := by nlinarith [mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hx)]

theorem axialVector_fderiv_norm_le {x : E4} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1) :
    ‖fderiv ℝ axialVector x‖ ≤ 3 / ‖x‖ := by
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx0
  let N := fderiv ℝ (fun y : E4 => ‖y‖) x
  have hd := (contDiffAt_norm ℝ (n := 1) hx0).differentiableAt one_ne_zero
  have hN : ‖N‖ = 1 := norm_fderiv_norm hd
  have hl : HasFDerivAt (fun y : E4 => ‖y‖ / 4) ((1 / 4 : ℝ) • N) x := by
    simpa only [div_eq_mul_inv, one_div, one_mul, mul_comm] using
      hd.hasFDerivAt.const_mul (1 / 4 : ℝ)
  have hi : HasFDerivAt (fun y : E4 => ‖y‖⁻¹) (-(r ^ 2)⁻¹ • N) x := by
    refine ((hasDerivAt_inv hr.ne').hasFDerivAt.comp x hd.hasFDerivAt).congr_fderiv ?_
    ext v
    simp [N, r, mul_comm]
  have h := (hl.add hi).fun_smul (hasFDerivAt_id x)
  have heq : HasFDerivAt axialVector _ x := h
  rw [heq.fderiv]
  change ‖(r / 4 + r⁻¹) • ContinuousLinearMap.id ℝ E4 +
    (((1 / 4 : ℝ) • N) + (-(r ^ 2)⁻¹) • N).smulRight x‖ ≤ 3 / r
  calc
    _ ≤ ‖(r / 4 + r⁻¹) • ContinuousLinearMap.id ℝ E4‖ +
      ‖(((1 / 4 : ℝ) • N) + (-(r ^ 2)⁻¹) • N).smulRight x‖ := norm_add_le _ _
    _ ≤ (r / 4 + r⁻¹) + (1 / 4 + (r ^ 2)⁻¹) * r := by
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ r / 4 + r⁻¹)]
      apply add_le_add_right
      rw [ContinuousLinearMap.norm_smulRight_apply]
      apply mul_le_mul_of_nonneg_right _ hr.le
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, hN, mul_one, mul_one, norm_neg]
      norm_num [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (r ^ 2)⁻¹ by positivity)]
    _ ≤ 3 / r := by
      apply (le_div_iff₀ hr).mpr
      have hr₁ : r ≤ 1 := hx
      field_simp
      nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr₁), sq_nonneg r]

/-- Expressing a radial field in other coordinates preserves the pole bound.
The hypothesis with K is supplied by the Lipschitz bound for the inverse
transition; the two smooth factors control the remaining terms. -/
theorem radial_transfer_bound {f : E4 → E4} {ψ : E4 → E4} {A : E4 → E4 →L[ℝ] E4}
    {z : E4} (hψ : ContDiffAt ℝ 1 ψ z) (hA : ContDiffAt ℝ 1 A z) (hzero : ψ z = 0)
    (heq : f =ᶠ[𝓝 z] fun x => A x (axialVector (ψ x)))
    (K : ℝ) (hK : 0 < K) (hsep : ∀ᶠ x in 𝓝 z, ‖x - z‖ ≤ K * ‖ψ x‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 z, x ≠ z →
      ‖f x‖ ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C / ‖x - z‖ := by
  obtain ⟨BA, hBA, bA⟩ := norm_eventually_bounded hA.continuousAt
  obtain ⟨DA, hDA, dA⟩ := norm_eventually_bounded (hA.continuousAt_fderiv one_ne_zero)
  obtain ⟨DP, hDP, dP⟩ := norm_eventually_bounded (hψ.continuousAt_fderiv one_ne_zero)
  have hψball : ∀ᶠ x in 𝓝 z, ‖ψ x‖ ≤ 1 := by
    have hmem : ball 0 1 ∈ 𝓝 (ψ z) := by
      rw [hzero]
      exact ball_mem_nhds _ (by norm_num)
    have h : ∀ᶠ x in 𝓝 z, ψ x ∈ ball 0 1 := hψ.continuousAt hmem
    filter_upwards [h] with x hx
    exact (mem_ball_zero_iff.mp hx).le
  have hzball : ∀ᶠ x in 𝓝 z, ‖x - z‖ ≤ 1 := by
    filter_upwards [ball_mem_nhds z (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact (show ‖x - z‖ < 1 from by simpa only [mem_ball, dist_eq_norm] using hx).le
  refine ⟨2 * BA + 2 * DA + 3 * BA * DP * K, by positivity, ?_⟩
  filter_upwards [bA, dA, dP, hsep, hψball, hzball, hA.eventually (by simp),
    hψ.eventually (by simp), heq, heq.eventuallyEq_nhds] with
    x hxA hxDA hxDP hxsep hxP hxz hxAc hxPc hxEq hxEqN hx
  have ht : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hψ0 : ψ x ≠ 0 := by
    intro hz
    rw [hz, norm_zero, mul_zero] at hxsep
    exact ht.not_ge hxsep
  have hu := axialVector_norm_le hxP
  have hD := axialVector_fderiv_norm_le hψ0 hxP
  have hU := ((axialVector_contDiffAt hψ0).differentiableAt (by simp)).hasFDerivAt.comp x
    (hxPc.differentiableAt one_ne_zero).hasFDerivAt
  have hprod := (hxAc.differentiableAt one_ne_zero).hasFDerivAt.clm_apply hU
  have hfd := hprod.congr_of_eventuallyEq hxEqN
  constructor
  · rw [hxEq]
    calc
      _ ≤ ‖A x‖ * ‖axialVector (ψ x)‖ := (A x).le_opNorm _
      _ ≤ BA * 2 := mul_le_mul hxA hu (norm_nonneg _) hBA.le
      _ ≤ _ := by nlinarith [mul_nonneg hBA.le (mul_nonneg hDP.le hK.le)]
  · rw [hfd.fderiv]
    let P : E4 →L[ℝ] E4 := fderiv ℝ ψ x
    let W : E4 →L[ℝ] E4 := fderiv ℝ axialVector (ψ x)
    let B : E4 →L[ℝ] E4 →L[ℝ] E4 := fderiv ℝ A x
    let u := axialVector (ψ x)
    change ‖(A x).comp (W.comp P) + B.flip u‖ ≤ _
    have hTerm₁ : ‖(A x).comp (W.comp P)‖ ≤ BA * (3 / ‖ψ x‖) * DP := by
      calc
        _ ≤ ‖A x‖ * ‖W.comp P‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖A x‖ * (‖W‖ * ‖P‖) := mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ BA * ((3 / ‖ψ x‖) * DP) := by
          exact mul_le_mul hxA (mul_le_mul hD hxDP (norm_nonneg _) (by positivity))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hBA.le
        _ = _ := by ring
    have hTerm₂ : ‖B.flip u‖ ≤ 2 * DA := by
      calc
        _ ≤ ‖B.flip‖ * ‖u‖ := B.flip.le_opNorm _
        _ = ‖B‖ * ‖u‖ := by rw [ContinuousLinearMap.opNorm_flip]
        _ ≤ DA * 2 := mul_le_mul hxDA hu (norm_nonneg _) hDA.le
        _ = _ := mul_comm _ _
    have hdiv : 1 / ‖ψ x‖ ≤ K / ‖x - z‖ :=
      (div_le_div_iff₀ (norm_pos_iff.mpr hψ0) ht).mpr (by simpa only [one_mul] using hxsep)
    have step₁ : BA * (3 / ‖ψ x‖) * DP ≤ (3 * BA * DP * K) / ‖x - z‖ := by
      calc
        _ = (3 * BA * DP) * (1 / ‖ψ x‖) := by ring
        _ ≤ (3 * BA * DP) * (K / ‖x - z‖) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = _ := by ring
    have step₂ : 2 * DA ≤ 2 * DA / ‖x - z‖ :=
      (le_div_iff₀ ht).mpr (by simpa using mul_le_mul_of_nonneg_left hxz (by positivity : 0 ≤ 2 * DA))
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ (BA * (3 / ‖ψ x‖) * DP) + (2 * DA) := add_le_add hTerm₁ hTerm₂
      _ ≤ (3 * BA * DP * K) / ‖x - z‖ + (2 * DA / ‖x - z‖) := add_le_add step₁ step₂
      _ ≤ _ := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith [hBA.le]) ht.le


end MO418506

namespace MO418506

open Bundle Filter Function Manifold Metric Set
open scoped ContDiff Manifold Topology

noncomputable abbrev C4 (p : SphereFour) := extChartAt (𝓡 4) p

theorem C4_mem_target (p : SphereFour) (y : E4) : y ∈ (C4 p).target := by
  change y ∈ (extChartAt (𝓡 4) p).target
  rw [axialChart_target]
  exact mem_univ _

theorem C4_sourceOpen (p : SphereFour) : IsOpen (C4 p).source := by
  rw [extChartAt_source]
  exact (chartAt E4 p).open_source

theorem C4_source_of_ne {p q : SphereFour} (h : q ≠ -p) :
    q ∈ (C4 p).source := by
  rw [axialChart_source]
  exact h

theorem C4_smooth_inv (p : SphereFour) :
    ContMDiff 𝓘(ℝ, E4) (𝓡 4) ∞ (C4 p).symm := by
  rw [← contMDiffOn_univ]
  have h := contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) p
  rw [axialChart_target] at h
  exact h

noncomputable def chartChange (a b : SphereFour) (y : E4) : E4 :=
  C4 b ((C4 a).symm y)

theorem chartChange_smoothAt {a b : SphereFour} {y : E4}
    (h : (C4 a).symm y ∈ (C4 b).source) :
    ContDiffAt ℝ ∞ (chartChange a b) y := by
  have ht : (C4 a).symm y ∈ (chartAt E4 b).source := by
    rw [← extChartAt_source (𝓡 4) b]
    exact h
  exact ((contMDiffAt_extChartAt' (I := 𝓡 4) ht).comp y
    (C4_smooth_inv a y)).contDiffAt

theorem chartChange_inv {a b : SphereFour} {y : E4}
    (h : (C4 a).symm y ∈ (C4 b).source) :
    chartChange b a (chartChange a b y) = y := by
  unfold chartChange
  rw [(C4 b).left_inv h, (C4 a).right_inv (C4_mem_target a y)]

noncomputable def sectionCoords
    (X : (q : SphereFour) → TangentSpace (𝓡 4) q) (x : SphereFour) (y : E4) : E4 :=
  let q := (C4 x).symm y
  (trivializationAt E4 (TangentSpace (𝓡 4)) x (TotalSpace.mk' E4 q (X q))).2

theorem sectionCoords_mfderiv
    (X : (q : SphereFour) → TangentSpace (𝓡 4) q) (a : SphereFour) (y : E4) :
    sectionCoords X a y =
      mfderiv (𝓡 4) 𝓘(ℝ, E4) (C4 a) ((C4 a).symm y) (X ((C4 a).symm y)) := by
  let q := (C4 a).symm y
  have hq : q ∈ (C4 a).source := (C4 a).map_target (C4_mem_target a y)
  have hq' : q ∈ (chartAt E4 a).source := by
    rw [← extChartAt_source (𝓡 4) a]
    exact hq
  change (trivializationAt E4 (TangentSpace (𝓡 4)) a (TotalSpace.mk' E4 q (X q))).2 = _
  rw [TangentBundle.trivializationAt_apply]
  change tangentCoordChange (𝓡 4) q a q (X q) = _
  rw [← mfderiv_chartAt_eq_tangentCoordChange hq', (hasMFDerivAt_extChartAt hq').mfderiv]
  rfl

theorem axialCoords_transition {p x : SphereFour} {y : E4}
    (hq : (C4 x).symm y ∈ (C4 p).source) :
    sectionCoords (axialTangent p) x y =
      fderiv ℝ (chartChange p x) (chartChange x p y) (axialVector (chartChange x p y)) := by
  let q := (C4 x).symm y
  let w := C4 p q
  have hxq : q ∈ (C4 x).source := (C4 x).map_target (C4_mem_target x y)
  have hqw : (C4 p).symm w = q := (C4 p).left_inv hq
  have hOld := axialTangent_in_trivialization p w
  change (trivializationAt E4 (TangentSpace (𝓡 4)) p
    (TotalSpace.mk' E4 ((C4 p).symm w) (axialTangent p ((C4 p).symm w)))).2 = _ at hOld
  rw [hqw, TangentBundle.trivializationAt_apply] at hOld
  change tangentCoordChange (𝓡 4) q p q (axialTangent p q) = axialVector w at hOld
  have hQ : q ∈ (C4 q).source := mem_extChartAt_source q
  have hcomp := tangentCoordChange_comp (I := 𝓡 4) (w := q) (x := p) (y := x)
    (z := q) (v := axialTangent p q) ⟨⟨hQ, hq⟩, hxq⟩
  rw [hOld] at hcomp
  change tangentCoordChange (𝓡 4) q x q (axialTangent p q) =
    fderiv ℝ (chartChange p x) w (axialVector w)
  rw [← hcomp, tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl

theorem axialCoords_opp (p x : SphereFour) :
    sectionCoords (axialTangent p) x = fun y => -sectionCoords (axialTangent (-p)) x y := by
  funext y
  simp only [sectionCoords_mfderiv]
  rw [axialTangent_opp p ((C4 x).symm y), map_neg]
  rfl

theorem axialCoords_smoothAt {p x : SphereFour} {y : E4}
    (hp : (C4 x).symm y ≠ p) (hn : (C4 x).symm y ≠ -p) :
    ContDiffAt ℝ ∞ (sectionCoords (axialTangent p) x) y := by
  let ψ := chartChange x p
  let φ := chartChange p x
  have hs : (C4 x).symm y ∈ (C4 p).source := C4_source_of_ne hn
  have ht : (C4 p).symm (ψ y) ∈ (C4 x).source := by
    change (C4 p).symm (C4 p ((C4 x).symm y)) ∈ _
    rw [(C4 p).left_inv hs]
    exact (C4 x).map_target (C4_mem_target x y)
  have hψ := chartChange_smoothAt hs
  have hφ := chartChange_smoothAt ht
  have hψ0 : ψ y ≠ 0 := by
    intro hz
    apply hp
    have he := (C4 p).left_inv hs
    rw [← he]
    exact (axialChart_center_iff p (ψ y)).2 hz
  have hA : ContDiffAt ℝ ∞ (fun z => fderiv ℝ φ (ψ z)) y :=
    (hφ.fderiv_right (by simp)).comp y hψ
  have hV : ContDiffAt ℝ ∞ (fun z => axialVector (ψ z)) y :=
    (axialVector_contDiffAt hψ0).comp y hψ
  apply (hA.clm_apply hV).congr_of_eventuallyEq
  filter_upwards [(C4_smooth_inv x y).continuousAt ((C4_sourceOpen p).mem_nhds hs)] with z hz
  exact axialCoords_transition hz

/-- Near the pole p, the arbitrary chart has the same inverse-distance bound
as the axial chart. A Lipschitz bound for the inverse chart change provides
the required lower bound on the distance in axial coordinates. -/
theorem axialCoords_bound_near_center {p x : SphereFour} {y : E4}
    (hp : (C4 x).symm y = p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 y, z ≠ y →
      ‖sectionCoords (axialTangent p) x z‖ ≤ C ∧
      ‖fderiv ℝ (sectionCoords (axialTangent p) x) z‖ ≤ C / ‖z - y‖ := by
  let ψ := chartChange x p
  let φ := chartChange p x
  have hs : (C4 x).symm y ∈ (C4 p).source := by
    rw [hp, extChartAt_source]
    exact mem_chart_source E4 p
  have ht : (C4 p).symm (ψ y) ∈ (C4 x).source := by
    change (C4 p).symm (C4 p ((C4 x).symm y)) ∈ _
    rw [(C4 p).left_inv hs]
    exact (C4 x).map_target (C4_mem_target x y)
  have hψ := chartChange_smoothAt hs
  have hφ := chartChange_smoothAt ht
  have hy0 : ψ y = 0 := by
    change C4 p ((C4 x).symm y) = 0
    rw [hp]
    exact axialChart_center p
  have hn1 : (1 : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl 1
  have hn2 : (1 : ℕ∞ω) + 1 ≤ ∞ := by
    change (2 : ℕ∞ω) ≤ ∞
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  have hψ1 : ContDiffAt ℝ 1 ψ y := hψ.of_le hn1
  have hA : ContDiffAt ℝ 1 (fun z => fderiv ℝ φ (ψ z)) y :=
    (hφ.fderiv_right hn2).comp y hψ1
  have hsource : ∀ᶠ z in 𝓝 y, (C4 x).symm z ∈ (C4 p).source :=
    (C4_smooth_inv x y).continuousAt ((C4_sourceOpen p).mem_nhds hs)
  have heq : sectionCoords (axialTangent p) x =ᶠ[𝓝 y]
      fun z => fderiv ℝ φ (ψ z) (axialVector (ψ z)) :=
    hsource.mono (fun _ hz => axialCoords_transition hz)
  obtain ⟨K, t, htn, hLip⟩ := (hφ.of_le hn1).exists_lipschitzOnWith
  have hsep : ∀ᶠ z in 𝓝 y, ‖z - y‖ ≤ ((K : ℝ) + 1) * ‖ψ z‖ := by
    filter_upwards [hsource, hψ.continuousAt htn] with z hz hzt
    have hzT : ψ z ∈ t := hzt
    have hyT : ψ y ∈ t := mem_of_mem_nhds htn
    have h := hLip.dist_le_mul (ψ z) hzT (ψ y) hyT
    have hiz : chartChange p x (ψ z) = z := chartChange_inv hz
    have hiy : chartChange p x (ψ y) = y := chartChange_inv hs
    rw [hiz, hiy, hy0, dist_zero_right, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  exact radial_transfer_bound hψ1 hA hy0 heq _ (by positivity) hsep


end MO418506

namespace MO418506

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology

noncomputable def chartPoles (p x : SphereFour) : Finset E4 := by
  classical
  exact ({C4 x p, C4 x (-p)} : Finset E4).filter
    (fun y => (C4 x).symm y = p ∨ (C4 x).symm y = -p)

theorem mem_chartPoles {p x : SphereFour} {y : E4} :
    y ∈ chartPoles p x ↔ (C4 x).symm y = p ∨ (C4 x).symm y = -p := by
  classical
  unfold chartPoles
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  have he := (C4 x).right_inv (C4_mem_target x y)
  rcases h with h | h
  · rw [h] at he
    rw [← he]
    exact Finset.mem_insert_self _ _
  · rw [h] at he
    exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr he.symm)

private theorem coords_smooth_off_bad (p x : SphereFour) {y : E4}
    (hy : y ∉ chartPoles p x) : ContDiffAt ℝ ∞ (sectionCoords (axialTangent p) x) y :=
  axialCoords_smoothAt
    (fun h => hy (mem_chartPoles.mpr (Or.inl h)))
    (fun h => hy (mem_chartPoles.mpr (Or.inr h)))

private theorem coords_bound_at_bad (p x : SphereFour) {y : E4}
    (hy : y ∈ chartPoles p x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 y, z ≠ y →
      ‖sectionCoords (axialTangent p) x z‖ ≤ C ∧
      ‖fderiv ℝ (sectionCoords (axialTangent p) x) z‖ ≤ C / ‖z - y‖ := by
  rcases mem_chartPoles.mp hy with h | h
  · exact axialCoords_bound_near_center h
  · rw [axialCoords_opp]
    simp only [norm_neg, fderiv_fun_neg]
    exact axialCoords_bound_near_center h

noncomputable abbrev axialComponent (p x : SphereFour) (i : Fin 4) (y : E4) : ℝ :=
  sectionCoords (axialTangent p) x y i

noncomputable abbrev axialPartial (p x : SphereFour) (i j : Fin 4) (y : E4) : ℝ :=
  fderiv ℝ (axialComponent p x i) y (EuclideanSpace.single j 1)

private theorem axialComponent_smooth (p x : SphereFour) (i : Fin 4) {y : E4}
    (hy : y ∉ chartPoles p x) : ContDiffAt ℝ ∞ (axialComponent p x i) y :=
  ((EuclideanSpace.proj i : E4 →L[ℝ] ℝ).contDiff.comp_contDiffAt y
    (coords_smooth_off_bad p x hy))

private theorem axialComponent_fderiv (p x : SphereFour) (i : Fin 4) {y : E4}
    (hy : y ∉ chartPoles p x) :
    fderiv ℝ (axialComponent p x i) y =
      (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).comp (fderiv ℝ (sectionCoords (axialTangent p) x) y) := by
  exact ((EuclideanSpace.proj i : E4 →L[ℝ] ℝ).hasFDerivAt.comp y
    ((coords_smooth_off_bad p x hy).differentiableAt (by simp)).hasFDerivAt).fderiv

private theorem axialComponentLp (p x : SphereFour) (i : Fin 4)
    {U : Set E4} (hU : IsCompact (closure U)) :
    MemLp (axialComponent p x i) 2 (volume.restrict U) := by
  apply memLp_of_compact_poles (chartPoles p x)
  · exact fun y hy => (axialComponent_smooth p x i hy).continuousAt
  · intro y hy
    obtain ⟨C, hC, h⟩ := coords_bound_at_bad p x hy
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp h
    refine ⟨min r 1, lt_min hr one_pos, C, ?_⟩
    intro z hz hzb
    have hzNe : z ≠ y := fun h => hzb (h.symm ▸ hy)
    have hsmall : ‖z - y‖ ≤ 1 := by
      rw [mem_ball, dist_eq_norm] at hz
      exact hz.le.trans (min_le_right _ _)
    have hvec := (hsub (ball_subset_ball (min_le_left _ _) hz)) hzNe
    calc
      _ ≤ ‖sectionCoords (axialTangent p) x z‖ := PiLp.norm_apply_le _ _
      _ ≤ C := hvec.1
      _ ≤ C / ‖z - y‖ := (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hzNe))).mpr
        (by simpa using mul_le_mul_of_nonneg_left hsmall hC.le)
  · exact hU

private theorem axialPartialLp (p x : SphereFour) (i j : Fin 4)
    {U : Set E4} (hU : IsCompact (closure U)) :
    MemLp (axialPartial p x i j) 2 (volume.restrict U) := by
  apply memLp_of_compact_poles (chartPoles p x)
  · intro y hy
    exact ((axialComponent_smooth p x i hy).continuousAt_fderiv (by simp)).clm_apply
      continuousAt_const
  · intro y hy
    obtain ⟨C, _, h⟩ := coords_bound_at_bad p x hy
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp h
    refine ⟨r, hr, C, ?_⟩
    intro z hz hzb
    have hzNe : z ≠ y := fun h => hzb (h.symm ▸ hy)
    let e : E4 := EuclideanSpace.single j 1
    have he : ‖e‖ = 1 := by simp [e]
    unfold axialPartial
    change ‖fderiv ℝ (axialComponent p x i) z e‖ ≤ _
    rw [axialComponent_fderiv p x i hzb]
    calc
      _ ≤ ‖fderiv ℝ (sectionCoords (axialTangent p) x) z e‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖fderiv ℝ (sectionCoords (axialTangent p) x) z‖ * ‖e‖ :=
        (fderiv ℝ (sectionCoords (axialTangent p) x) z).le_opNorm e
      _ ≤ _ := by simpa only [he, mul_one] using (hsub hz hzNe).2
  · exact hU

/-- All relatively compact patches in every registered sphere chart have
the weak derivatives stipulated by the problem. -/
theorem axialChart_isSobolev (p x : SphereFour) (i : Fin 4)
    {U : Set E4} (hU : IsCompact (closure U)) :
    MemLp (axialComponent p x i) 2 (volume.restrict U) ∧
      ∀ j, MemLp (axialPartial p x i j) 2 (volume.restrict U) ∧
        ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
          (∫ y in U, axialComponent p x i y * fderiv ℝ φ y (EuclideanSpace.single j 1)) =
            -(∫ y in U, axialPartial p x i j y * φ y) := by
  refine ⟨axialComponentLp p x i hU, fun j => ⟨axialPartialLp p x i j hU, ?_⟩⟩
  intro φ hφ hc hs
  exact restricted_fderiv_ibp_finite_exception U (chartPoles p x) (EuclideanSpace.single j 1)
    (fun y _ hy => (axialComponent_smooth p x i hy).differentiableAt (by simp))
    (axialComponentLp p x i hU) (axialPartialLp p x i j hU) hφ hc hs


end MO418506

namespace MO418506

open Bundle Function Manifold Set
open scoped ContDiff Manifold Topology

universe u v

abbrev LiftModelSpace := ULift.{u} E4
abbrev LiftSphere := ULift.{v} SphereFour

noncomputable def liftEHomeo : LiftModelSpace.{u} ≃ₜ E4 := Homeomorph.ulift
noncomputable def liftSHomeo : LiftSphere.{v} ≃ₜ SphereFour := Homeomorph.ulift

noncomputable def liftModel : ModelWithCorners ℝ E4 LiftModelSpace.{u} :=
  ModelWithCorners.ofTargetUniv ℝ liftEHomeo.toEquiv.toPartialEquiv rfl rfl
    liftEHomeo.continuous liftEHomeo.symm.continuous

@[simp] theorem liftModel_range : range (liftModel.{u}) = univ :=
  liftEHomeo.surjective.range_eq

noncomputable def liftChart (e : OpenPartialHomeomorph SphereFour E4) :
    OpenPartialHomeomorph LiftSphere.{v} LiftModelSpace.{u} :=
  liftSHomeo.toOpenPartialHomeomorph.trans (e.trans liftEHomeo.symm.toOpenPartialHomeomorph)

@[simp] theorem liftChart_apply (e : OpenPartialHomeomorph SphereFour E4)
    (x : LiftSphere.{v}) : liftChart.{u,v} e x = ULift.up (e x.down) := rfl

@[simp] theorem liftChart_symm_apply (e : OpenPartialHomeomorph SphereFour E4)
    (y : LiftModelSpace.{u}) : (liftChart.{u,v} e).symm y = ULift.up (e.symm y.down) := rfl

@[simp] theorem liftChart_source (e : OpenPartialHomeomorph SphereFour E4) :
    (liftChart.{u,v} e).source = ULift.down ⁻¹' e.source := by
  simp [liftChart, liftSHomeo]
  rfl

@[simp] theorem liftChart_target (e : OpenPartialHomeomorph SphereFour E4) :
    (liftChart.{u,v} e).target = ULift.down ⁻¹' e.target := by
  simp [liftChart, liftEHomeo]
  rfl

noncomputable instance liftChartedSpace : ChartedSpace LiftModelSpace.{u} LiftSphere.{v} where
  atlas := liftChart '' atlas E4 SphereFour
  chartAt x := liftChart (chartAt E4 x.down)
  mem_chart_source x := by
    simpa only [liftChart_source, mem_preimage] using (mem_chart_source E4 x.down)
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas E4 x.down)

instance liftSmoothManifold : IsManifold liftModel.{u} ∞ LiftSphere.{v} := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  have hold := (contDiffGroupoid ∞ (𝓡 4)).compatible he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hold
  have hf := hold.1
  have hs : (⇑liftModel.{u}.symm ⁻¹' ((liftChart.{u,v} e).symm ≫ₕ liftChart.{u,v} e').source
      ∩ range (liftModel.{u})) =
      (⇑(𝓡 4).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range (𝓡 4)) := by
    ext y
    simp only [liftModel_range, ModelWithCorners.range_eq_univ, inter_univ,
      mem_preimage, OpenPartialHomeomorph.trans_source, mem_inter_iff,
      OpenPartialHomeomorph.symm_source, liftChart_target, liftChart_source, liftChart_symm_apply]
    rfl
  rw [hs]
  exact hf

instance liftSimplyConnected : SimplyConnectedSpace LiftSphere.{v} := by
  exact (liftSHomeo.toHomotopyEquiv.simplyConnectedSpace_iff).2 sphere4SimplyConnected

theorem lift_ext_apply (p q : LiftSphere.{v}) :
    extChartAt liftModel.{u} p q = C4 p.down q.down := rfl

theorem lift_ext_symm (p : LiftSphere.{v}) (y : E4) :
    (extChartAt liftModel.{u} p).symm y = ULift.up ((C4 p.down).symm y) := rfl

theorem lift_ext_source (p : LiftSphere.{v}) :
    (extChartAt liftModel.{u} p).source = ULift.down ⁻¹' (C4 p.down).source := by
  rw [extChartAt_source, extChartAt_source]
  exact liftChart_source _

theorem lift_ext_target (p : LiftSphere.{v}) :
    (extChartAt liftModel.{u} p).target = (C4 p.down).target := by
  rw [extChartAt_target, extChartAt_target]
  simp only [liftModel_range, ModelWithCorners.range_eq_univ, inter_univ]
  change (liftModel.{u}.symm ⁻¹' (liftChart.{u,v} (chartAt E4 p.down)).target : Set E4) =
    (𝓡 4).symm ⁻¹' (chartAt E4 p.down).target
  rw [liftChart_target]
  rfl

theorem lift_tangentCoordChange (a b q : LiftSphere.{v}) :
    tangentCoordChange liftModel.{u} a b q = tangentCoordChange (𝓡 4) a.down b.down q.down := by
  rw [tangentCoordChange_def, tangentCoordChange_def,
    liftModel_range, ModelWithCorners.range_eq_univ, lift_ext_apply]
  rfl

theorem lift_contMDiffAt_vector_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ∞ω) {f : LiftSphere.{v} → F} (p : LiftSphere.{v}) :
    ContMDiffAt liftModel.{u} 𝓘(ℝ,F) n f p ↔
      ContMDiffAt (𝓡 4) 𝓘(ℝ,F) n (fun q : SphereFour => f (ULift.up q)) p.down := by
  rw [contMDiffAt_iff_source, contMDiffAt_iff_source, liftModel_range,
    ModelWithCorners.range_eq_univ, lift_ext_apply]
  rfl


end MO418506

namespace MO418506

open Bundle Filter Function Manifold Set
open scoped ContDiff Manifold Topology

universe u v

abbrev LiftTangent := TangentSpace liftModel.{u} (M := LiftSphere.{v})

def upField (X : (p : SphereFour) → TangentSpace (𝓡 4) p)
    (q : LiftSphere.{v}) : LiftTangent.{u,v} q := X q.down

def downField (X : (p : LiftSphere.{v}) → LiftTangent.{u,v} p)
    (q : SphereFour) : TangentSpace (𝓡 4) q := X (ULift.up q)

theorem lift_trivialization_vector
    (X : (p : LiftSphere.{v}) → LiftTangent.{u,v} p) (p q : LiftSphere.{v}) :
    (trivializationAt E4 LiftTangent.{u,v} p (TotalSpace.mk' E4 q (X q))).2 =
      (trivializationAt E4 SphereTangent p.down
        (TotalSpace.mk' E4 q.down (downField.{u,v} X q.down))).2 := by
  rw [TangentBundle.trivializationAt_apply, TangentBundle.trivializationAt_apply]
  change tangentCoordChange liftModel.{u} q p q (X q) =
    tangentCoordChange (𝓡 4) q.down p.down q.down (downField.{u,v} X q.down)
  rw [lift_tangentCoordChange]
  rfl

theorem downField_smooth (X : (p : LiftSphere.{v}) → LiftTangent.{u,v} p)
    (hX : ContMDiff liftModel.{u} (liftModel.{u}.prod 𝓘(ℝ,E4)) ∞
      (fun q => TotalSpace.mk' E4 q (X q))) :
    ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => TotalSpace.mk' E4 q (downField.{u,v} X q)) := by
  intro p
  have h := (contMDiffAt_section (ULift.up p : LiftSphere.{v})).1 (hX (ULift.up p))
  rw [contMDiffAt_section p]
  apply ((lift_contMDiffAt_vector_iff ∞ (ULift.up p : LiftSphere.{v})).1 h).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro q
  exact (lift_trivialization_vector X (ULift.up p) (ULift.up q)).symm

noncomputable def liftRoundInner (q : LiftSphere.{v}) :
    LiftTangent.{u,v} q →L[ℝ] LiftTangent.{u,v} q →L[ℝ] ℝ :=
  roundInner q.down

private theorem lift_frame_inverse (p q : LiftSphere.{v})
    (h : q ∈ (extChartAt liftModel.{u} p).source) (w : E4) :
    (trivializationAt E4 LiftTangent.{u,v} p).symm q w =
      (trivializationAt E4 SphereTangent p.down).symm q.down w := by
  have h' : q.down ∈ (chartAt E4 p.down).source := by
    rw [← extChartAt_source (𝓡 4) p.down]
    rw [lift_ext_source] at h
    exact h
  have hL : q ∈ (chartAt LiftModelSpace.{u} p).source := by
    rw [← extChartAt_source liftModel.{u} p]
    exact h
  rw [← Trivialization.symmL_apply (R := ℝ) (trivializationAt E4 LiftTangent.{u,v} p) hL w,
    ← Trivialization.symmL_apply (R := ℝ) (trivializationAt E4 SphereTangent p.down) h' w]
  rw [TangentBundle.symmL_trivializationAt_eq_core hL, TangentBundle.symmL_trivializationAt_eq_core h']
  exact congrArg (fun L : E4 →L[ℝ] E4 => L w) (lift_tangentCoordChange p q q)

private theorem liftRoundCoordinates (p q : LiftSphere.{v})
    (h : q ∈ (extChartAt liftModel.{u} p).source) :
    (trivializationAt (E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (fun z : LiftSphere.{v} => LiftTangent.{u,v} z →L[ℝ] LiftTangent.{u,v} z →L[ℝ] ℝ) p
        (TotalSpace.mk' (E4 →L[ℝ] E4 →L[ℝ] ℝ) q (liftRoundInner.{u,v} q))).2 =
    (trivializationAt (E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (fun z : SphereFour => SphereTangent z →L[ℝ] SphereTangent z →L[ℝ] ℝ) p.down
        (TotalSpace.mk' (E4 →L[ℝ] E4 →L[ℝ] ℝ) q.down (roundInner q.down))).2 := by
  have ho : q.down ∈ (trivializationAt E4 SphereTangent p.down).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (𝓡 4) p.down]
    rw [lift_ext_source] at h
    exact h
  have hl : q ∈ (trivializationAt E4 LiftTangent.{u,v} p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source liftModel.{u} p]
    exact h
  rw [hom_trivializationAt_apply, hom_trivializationAt_apply]
  ext w z
  change ContinuousLinearMap.inCoordinates E4 LiftTangent.{u,v} (E4 →L[ℝ] ℝ)
      (fun b => LiftTangent.{u,v} b →L[ℝ] ℝ) p q p q (liftRoundInner.{u,v} q) w z =
    ContinuousLinearMap.inCoordinates E4 SphereTangent (E4 →L[ℝ] ℝ)
      (fun b => SphereTangent b →L[ℝ] ℝ) p.down q.down p.down q.down (roundInner q.down) w z
  rw [inCoordinates_apply_eq₂ hl hl (show q ∈
        (trivializationAt ℝ (Bundle.Trivial LiftSphere.{v} ℝ) p).baseSet by simp),
    inCoordinates_apply_eq₂ ho ho (show q.down ∈
        (trivializationAt ℝ (Bundle.Trivial SphereFour ℝ) p.down).baseSet by simp),
    lift_frame_inverse p q h w, lift_frame_inverse p q h z]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq, liftRoundInner]
  rfl

/-- The same round metric, transported through the identity coordinate maps of
the universe-lifted charts. -/
noncomputable def liftRoundMetric :
    ContMDiffRiemannianMetric liftModel.{u} ∞ E4 LiftTangent.{u,v} where
  inner := liftRoundInner.{u,v}
  symm p := roundMetric.symm p.down
  pos p := roundMetric.pos p.down
  isVonNBounded p := roundMetric.isVonNBounded p.down
  contMDiff := by
    intro p
    rw [contMDiffAt_section p, lift_contMDiffAt_vector_iff]
    apply ((contMDiffAt_section p.down).1 (roundMetric.contMDiff p.down)).congr_of_eventuallyEq
    filter_upwards [(isOpen_extChartAt_source (I := 𝓡 4) p.down).mem_nhds (mem_extChartAt_source (I := 𝓡 4) p.down)] with q hq
    exact liftRoundCoordinates p (ULift.up q) (by rwa [lift_ext_source])


end MO418506

namespace MO418506

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

universe u v

theorem liftedAxial_isSobolev (p : SphereFour) :
    OMA.S_mo_418506.IsSobolev liftModel.{u} (upField.{u,v} (axialTangent p)) := by
  intro x U hU i
  have hcompact : IsCompact (closure U) := hU.2.1
  refine ⟨axialPartial p x.down i, ?_⟩
  have hcoord :
      OMA.S_mo_418506.ChartComponent liftModel.{u} (upField.{u,v} (axialTangent p)) x i =
        axialComponent p x.down i := by
    funext y
    let q := (extChartAt liftModel.{u} x).symm y
    change (trivializationAt E4 LiftTangent.{u,v} x
      (TotalSpace.mk' E4 q (upField.{u,v} (axialTangent p) q))).2 i = _
    change _ = sectionCoords (axialTangent p) x.down y i
    have he := lift_trivialization_vector (upField.{u,v} (axialTangent p)) x q
    have hq : q.down = (C4 x.down).symm y := by
      change ((extChartAt liftModel.{u} x).symm y).down = _
      rw [lift_ext_symm]
    rw [hq] at he
    exact congrArg (fun w : E4 => w i) he
  rw [hcoord, liftModel_range, interior_univ, inter_univ]
  exact axialChart_isSobolev p x.down i hcompact

theorem liftedAxial_isAEUnit (p : SphereFour) :
    OMA.S_mo_418506.IsAEUnitField liftModel.{u} liftRoundMetric.{u,v}
      (upField.{u,v} (axialTangent p)) := by
  intro x
  have hAE : ∀ᵐ y : E4 ∂volume, y ∉ chartPoles p x.down :=
    (chartPoles p x.down).finite_toSet.countable.ae_notMem _
  filter_upwards [ae_restrict_of_ae hAE] with y hyv
  let q := (C4 x.down).symm y
  have h₁ : q ≠ p := fun h => hyv (mem_chartPoles.mpr (Or.inl h))
  have h₂ : q ≠ -p := fun h => hyv (mem_chartPoles.mpr (Or.inr h))
  change liftRoundInner.{u,v} ((extChartAt liftModel.{u} x).symm y) _ _ = 1
  rw [lift_ext_symm]
  change roundInner q (axialTangent p q) (axialTangent p q) = 1
  rw [roundInner_apply, real_inner_self_eq_norm_sq]
  change ‖ambientTangent (axialTangent p) q‖ ^ 2 = 1
  rw [axialTangent_ambient_unit_off_poles p q h₁ h₂, one_pow]

noncomputable def counterexamplePole : SphereFour :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

end MO418506

open scoped ContDiff Manifold

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418506.main) := by
  intro h
  obtain ⟨v, hV, _⟩ := h 4 MO418506.LiftModelSpace MO418506.LiftSphere
    MO418506.liftModel MO418506.liftRoundMetric
    (Or.inl MO418506.liftModel_range) (MO418506.upField (MO418506.axialTangent MO418506.counterexamplePole))
    (MO418506.liftedAxial_isSobolev _) (MO418506.liftedAxial_isAEUnit _)
  obtain ⟨q, hq⟩ := MO418506.noSmoothNonvanishingTangentOnSphere4
    (MO418506.downField (v 0)) (MO418506.downField_smooth (v 0) (hV 0).2)
  have hv := (hV 0).1 (ULift.up q)
  change MO418506.roundInner q (MO418506.downField (v 0) q)
    (MO418506.downField (v 0) q) = 1 at hv
  rw [hq, map_zero] at hv
  exact zero_ne_one hv
