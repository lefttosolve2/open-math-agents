import OMAStatements.S_mo_315224

open Set Filter
open scoped Topology

namespace OMA.S_mo_315224

private def liftable : Subgroup C(Circle, Circle) where
  carrier := {f | ∃ a : C(Circle, ℝ), ∀ x, Circle.exp (a x) = f x}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, fun x => by simp [Circle.exp_add, ha x, hb x]⟩
  inv_mem' := by
    rintro f ⟨a, ha⟩
    exact ⟨-a, fun x => by simp [Circle.exp_neg, ha x]⟩

private theorem liftable_clopen : IsClopen (liftable : Set C(Circle, Circle)) := by
  let U : Set Circle := ((↑) : Circle → ℂ) ⁻¹' Complex.slitPlane
  have hU : IsOpen U := Complex.isOpen_slitPlane.preimage continuous_subtype_val
  have hopen : IsOpen {f : C(Circle, Circle) | MapsTo f univ U} :=
    ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hU
  have h1 : (1 : C(Circle, Circle)) ∈ {f : C(Circle, Circle) | MapsTo f univ U} := by
    intro x _
    change (1 : ℂ) ∈ Complex.slitPlane
    simp
  have hsub : {f : C(Circle, Circle) | MapsTo f univ U} ⊆ liftable := by
    intro f hf
    refine ⟨⟨fun x => Complex.arg (f x), continuous_iff_continuousAt.mpr ?_⟩,
      fun x => Circle.exp_arg (f x)⟩
    intro x
    have ha : ContinuousAt (fun z : Circle => Complex.arg (z : ℂ)) (f x) :=
      (Complex.continuousAt_arg (hf (mem_univ x))).comp continuous_subtype_val.continuousAt
    exact ha.comp f.continuous.continuousAt
  have h := liftable.isOpen_of_mem_nhds (Filter.mem_of_superset (hopen.mem_nhds h1) hsub)
  exact ⟨liftable.isClosed_of_isOpen h, h⟩

private theorem id_not_liftable : ContinuousMap.id Circle ∉ liftable := by
  rintro ⟨a, ha⟩
  let b : ℝ → ℝ := fun x => a (Circle.exp x) - a 1
  have hb : Circle.exp ∘ b = Circle.exp ∘ id := by
    funext x
    simp [b, Circle.exp_sub, ha]
  have he := Circle.isCoveringMap_exp.eq_of_comp_eq
    ((a.continuous.comp Circle.exp.continuous).sub continuous_const)
    continuous_id hb 0 (by simp)
  have hperiod : Circle.exp (2 * Real.pi) = 1 :=
    Circle.exp_eq_one.mpr ⟨1, by simp⟩
  have h := congrFun he (2 * Real.pi)
  change b (2 * Real.pi) = 2 * Real.pi at h
  simp only [b, hperiod, sub_self] at h
  linarith [Real.pi_pos]

end OMA.S_mo_315224

open OMA.S_mo_315224 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315224.main) := by
  intro h
  obtain ⟨t, ht⟩ := h 1 Circle
  let V : Set C(Circle, Circle) := (fun f => f * t⁻¹) ⁻¹' liftable
  have hV : IsClopen V := liftable_clopen.preimage (continuous_mul_const _)
  have htV : t ∈ V := by
    change t * t⁻¹ ∈ liftable
    rw [mul_inv_cancel]
    exact liftable.one_mem
  have hh := hV.connectedComponent_subset htV (ht (ContinuousMap.id Circle))
  change (ContinuousMap.id Circle * t) * t⁻¹ ∈ liftable at hh
  exact id_not_liftable (by simpa [mul_assoc] using hh)
