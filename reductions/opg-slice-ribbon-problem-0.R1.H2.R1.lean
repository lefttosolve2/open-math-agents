import OMAReductions.R_opg_slice_ribbon_problem_0_R1

/- Finiteness and descent for the Morse slice–ribbon problem.
Credit: @billylubanski. -/
namespace OMA.R_opg_slice_ribbon_problem_0_R1_H2_R1

open OMA.S_opg_slice_ribbon_problem_0
open scoped ContDiff

/-- A relative perturbation separating the heights of the maxima. It may
keep their positions fixed, and need not distinguish other critical values. -/
def H1 : Prop :=
  let D := Metric.ball (0 : Euclidean 2) 1
  let M := fun f => {x ∈ D | IsLocalMax (radialHeight f) x}
  let regular := fun f => IsSliceDisk f ∧
    ∀ x ∈ D, fderiv ℝ (radialHeight f) x = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight f)) x)
  ∀ f, regular f → ∃ g, regular g ∧ g '' BoundaryCircle = f '' BoundaryCircle ∧
    M g ⊆ M f ∧ Set.InjOn (radialHeight g) (M g)

/-- Cancellation at a single distinguished peak. Other maxima can remain.
Only the boundary image is fixed, so reparametrization is allowed. -/
def H2 : Prop :=
  let D := Metric.ball (0 : Euclidean 2) 1
  let M := fun f => {x ∈ D | IsLocalMax (radialHeight f) x}
  let regular := fun f => IsSliceDisk f ∧
    ∀ x ∈ D, fderiv ℝ (radialHeight f) x = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight f)) x)
  ∀ f, regular f → ∀ x ∈ M f,
    (∀ y ∈ M f, y ≠ x → radialHeight f y < radialHeight f x) →
    ∃ g, regular g ∧ g '' BoundaryCircle = f '' BoundaryCircle ∧ M g ⊆ M f \ {x}

/-- The derivative has no boundary zeros. Its zeros form a compact set,
locally discrete by invertibility of the Hessian. -/
theorem critical_finite (f : Euclidean 2 → Euclidean 4) (hf : IsSliceDisk f)
    (hm : ∀ x ∈ Metric.ball (0 : Euclidean 2) 1, fderiv ℝ (radialHeight f) x = 0 →
       Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight f)) x)) :
    (UnitDisk ∩ {x | fderiv ℝ (radialHeight f) x = 0}).Finite := by
  let F := fderiv ℝ (radialHeight f)
  have hh : ContDiff ℝ ∞ (radialHeight f) := hf.1.norm_sq ℝ
  have hc : ContDiff ℝ ∞ F := (contDiff_infty_iff_fderiv.mp hh).2
  have hcompact : IsCompact (UnitDisk ∩ {x | F x = 0}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_eq hc.continuous continuous_const)
  apply hcompact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  have hz : F x = 0 := hx.2
  have hi : x ∈ Metric.ball (0 : Euclidean 2) 1 := by
    rw [← Metric.closedBall_sdiff_sphere]
    exact ⟨hx.1,fun hb => (hf.2.2 x hx.1).2.2.2 hb hz⟩
  let L := (fderiv ℝ F x).toLinearMap
  have hinj : Function.Injective L := hm x hi hz
  have he : Module.finrank ℝ (Euclidean 2) =
      Module.finrank ℝ (Euclidean 2 →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (Euclidean 2)).toLinearEquiv.finrank_eq
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hinj
  let e := (LinearEquiv.ofBijective L ⟨hinj,hsurj⟩).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt F (e : Euclidean 2 →L[ℝ] (Euclidean 2 →L[ℝ] ℝ)) x :=
    hc.contDiffAt.hasStrictFDerivAt (by simp)
  let p := hd.toOpenPartialHomeomorph F
  have hpx : x ∈ p.source := hd.mem_toOpenPartialHomeomorph_source
  refine ⟨p.source,p.open_source,?_⟩
  ext y
  constructor
  · rintro ⟨hy,_,hy0⟩
    exact Set.mem_singleton_iff.mpr (p.injOn hy hpx ((show F y = 0 from hy0).trans hz.symm))
  · rintro rfl
    exact ⟨hpx,hx⟩

theorem maxima_finite (f : Euclidean 2 → Euclidean 4) (hf : IsSliceDisk f)
    (hm : ∀ x ∈ Metric.ball (0 : Euclidean 2) 1, fderiv ℝ (radialHeight f) x = 0 →
       Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight f)) x)) :
    {x ∈ Metric.ball (0 : Euclidean 2) 1 | IsLocalMax (radialHeight f) x}.Finite := by
  exact (critical_finite f hf hm).subset fun x hx =>
    ⟨Metric.ball_subset_closedBall hx.1,hx.2.fderiv_eq_zero⟩

theorem main : H1 → H2 → OMA.R_opg_slice_ribbon_problem_0_R1.H2 := by
  classical
  intro perturb remove K _ hK
  let D := Metric.ball (0 : Euclidean 2) 1
  let M := fun f => {x ∈ D | IsLocalMax (radialHeight f) x}
  let regular := fun f => IsSliceDisk f ∧
    ∀ x ∈ D, fderiv ℝ (radialHeight f) x = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight f)) x)
  let P := fun n : ℕ => ∃ f, regular f ∧ f '' BoundaryCircle = K ∧ (M f).ncard = n
  have h : ∃ n, P n := by
    obtain ⟨f,hf,hb,hm⟩ := hK
    exact ⟨_,f,⟨hf,hm⟩,hb,rfl⟩
  obtain ⟨f,hf,hb,hmin⟩ := Nat.find_spec h
  obtain ⟨g,hg,hgb,hsub,hsep⟩ := perturb f hf
  have hboundary : g '' BoundaryCircle = K := hgb.trans hb
  have hfg : (M g).Finite := maxima_finite g hg.1 hg.2
  have hle : (M g).ncard ≤ (M f).ncard :=
    Set.ncard_le_ncard hsub (maxima_finite f hf.1 hf.2)
  refine ⟨g,hg.1,hboundary,?_⟩
  intro u hu huz
  refine ⟨hg.2 u hu huz,?_⟩
  intro huMax
  obtain ⟨x,hx,htop⟩ := Set.exists_max_image (M g) (radialHeight g) hfg ⟨u,hu,huMax⟩
  have hhighest (y : Euclidean 2) (hy : y ∈ M g) (hne : y ≠ x) :
      radialHeight g y < radialHeight g x :=
    (htop y hy).lt_of_ne (fun e => hne (hsep hy hx e))
  obtain ⟨q,hq,hqb,hqsub⟩ := remove g hg x hx hhighest
  have hsmall : (M q).ncard ≤ (M g \ {x}).ncard := Set.ncard_le_ncard hqsub hfg.sdiff
  rw [Set.ncard_sdiff_singleton_of_mem hx] at hsmall
  have hpos : 0 < (M g).ncard := (Set.ncard_pos hfg).mpr ⟨x,hx⟩
  have hlow : Nat.find h ≤ (M q).ncard :=
    Nat.find_min' h ⟨q,hq,hqb.trans hboundary,rfl⟩
  omega

end OMA.R_opg_slice_ribbon_problem_0_R1_H2_R1

