import OMAStatements.S_mo_315224
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Algebra.OpenSubgroup

open Set

private def mapsWithRealLift : Subgroup C(Circle, Circle) where
  carrier := {f | ∃ l : C(Circle, ℝ), ∀ z, Circle.exp (l z) = f z}
  one_mem' := ⟨0, fun _ => Circle.exp_zero⟩
  mul_mem' := by
    rintro f g ⟨l, hl⟩ ⟨m, hm⟩
    exact ⟨l + m, fun z => (Circle.exp_add _ _).trans (congrArg₂ (· * ·) (hl z) (hm z))⟩
  inv_mem' := by
    rintro f ⟨l, hl⟩
    exact ⟨-l, fun z => (Circle.exp_neg _).trans (congrArg Inv.inv (hl z))⟩

private theorem mapsWithRealLift_clopen : IsClopen (mapsWithRealLift : Set C(Circle, Circle)) := by
  obtain ⟨e, hzero, he⟩ := isLocalHomeomorph_circleExp 0
  have htarget : (1 : Circle) ∈ e.target := by
    simpa only [← he, Circle.exp_zero] using e.map_source hzero
  have hneighborhood : (mapsWithRealLift : Set C(Circle, Circle)) ∈ nhds 1 := by
    have hone : range (1 : C(Circle, Circle)) ⊆ e.target := by
      rintro _ ⟨z, rfl⟩
      exact htarget
    refine Filter.mem_of_superset
      ((ContinuousMap.isOpen_setOfPred_range_subset e.open_target).mem_nhds hone) ?_
    intro f hf
    have hm : MapsTo f univ e.target := fun z _ => hf (mem_range_self z)
    refine ⟨⟨e.symm ∘ f, continuousOn_univ.mp
      (e.continuousOn_symm.comp f.continuous.continuousOn hm)⟩, fun z => ?_⟩
    change Circle.exp (e.symm (f z)) = f z
    rw [he]
    exact e.right_inv (hf (mem_range_self z))
  let H : OpenSubgroup C(Circle, Circle) :=
    { toSubgroup := mapsWithRealLift
      isOpen' := mapsWithRealLift.isOpen_of_mem_nhds hneighborhood }
  exact H.isClopen

private theorem identity_has_no_real_lift : ContinuousMap.id Circle ∉ mapsWithRealLift := by
  rintro ⟨l, hl⟩
  let d : ℝ → ℝ := fun x => x - l (Circle.exp x) + l 1
  have hd : Continuous d :=
    (continuous_id.sub (l.continuous.comp Circle.exp.continuous)).add continuous_const
  have hd_zero : d 0 = 0 := by simp [d]
  have hd_period : d (2 * Real.pi) = 2 * Real.pi := by simp [d]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm : Real.pi ∈ Icc (d 0) (d (2 * Real.pi)) := by
    rw [hd_zero, hd_period]
    exact ⟨hpi.le, by linarith⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by positivity) hd.continuousOn hm
  have hexp (z : Circle) : Circle.exp (l z) = z := hl z
  apply Circle.exp_pi_ne_one
  rw [← hx]
  simp [d, Circle.exp_add, hexp]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315224.main) := by
  intro h
  obtain ⟨t, ht⟩ := h 1 Circle
  have hone : (1 : C(Circle, Circle)) ∈ connectedComponent t := by
    simpa using ht t⁻¹
  have hid : ContinuousMap.id Circle ∈ connectedComponent (1 : C(Circle, Circle)) := by
    rw [← connectedComponent_eq hone]
    simpa using ht (ContinuousMap.id Circle * t⁻¹)
  exact identity_has_no_real_lift (mapsWithRealLift_clopen.connectedComponent_subset
    mapsWithRealLift.one_mem hid)
