import OMAStatements.S_mo_333880

noncomputable section
open OMA.S_mo_333880

private theorem traceProj {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (U D : Submodule ℂ W) (h : IsCompl U D) :
    LinearMap.trace ℂ W (U.projection D h) = (Module.finrank ℂ U : ℂ) := by
  have e := DFunLike.congr_fun (DFunLike.congr_fun
    (LinearMap.trace_comp_comm ℂ W U) U.subtype) (U.projectionOnto D h)
  change LinearMap.trace ℂ W (U.projection D h) =
    LinearMap.trace ℂ U ((U.projectionOnto D h).comp U.subtype) at e
  have hi : (U.projectionOnto D h).comp U.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Submodule.projectionOnto_apply_left h x
  rw [e, hi, LinearMap.trace_id]

theorem OMA.solution : type_of% @OMA.S_mo_333880.main := by
  intro H V _ _ _ _ E O ρ μ hc he ho W U D
  have hw (x : V) : x ∈ W ↔ ∀ h, ρ h x = μ h • x := by
    simp only [W, weight, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  have hd := Submodule.disjoint_def.mp hc.disjoint
  have split : IsCompl U D := by
    constructor
    · apply Submodule.disjoint_def.mpr
      intro x hx hy
      exact Subtype.ext (hd x.val hx hy)
    · apply codisjoint_iff.mpr
      apply top_unique
      intro x _
      have hx : x.val ∈ E ⊔ O := by rw [hc.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
      have both (h : H) : ρ h a = μ h • a ∧ ρ h b = μ h • b := by
        have eq := (hw x.val).mp x.property h
        rw [← hab, map_add, smul_add] at eq
        have diff : ρ h a - μ h • a = μ h • b - ρ h b := by
          rw [sub_eq_sub_iff_add_eq_add, add_comm (μ h • b)]
          exact eq
        have z := hd _ (E.sub_mem (he h a ha) (E.smul_mem (μ h) ha))
          (diff.symm ▸ O.sub_mem (O.smul_mem (μ h) hb) (ho h b hb))
        exact ⟨sub_eq_zero.mp z, (sub_eq_zero.mp (diff.symm.trans z)).symm⟩
      exact Submodule.mem_sup.mpr
        ⟨⟨a, (hw a).mpr fun h => (both h).1⟩, ha,
         ⟨b, (hw b).mpr fun h => (both h).2⟩, hb, Subtype.ext hab⟩
  refine ⟨hw, split, ?_⟩
  intro hfin
  let P := U.projection D split - D.projection U split.symm
  refine ⟨P, ?_, ?_, LinearMap.trace_id ℂ W, ?_, ?_, ?_⟩
  · intro x hx
    exact (show U.projection D split x - D.projection U split.symm x = x by
      rw [Submodule.projection_apply_left split ⟨x,hx⟩,
        Submodule.projection_apply_right split.symm ⟨x,hx⟩, sub_zero])
  · intro x hx
    exact (show U.projection D split x - D.projection U split.symm x = -x by
      rw [Submodule.projection_apply_right split ⟨x,hx⟩,
        Submodule.projection_apply_left split.symm ⟨x,hx⟩, zero_sub])
  · unfold strace P
    rw [mul_one, map_sub, traceProj, traceProj]
  · intro A B ha
    unfold strace
    rw [mul_sub, map_sub, ← mul_assoc, ha, mul_assoc, LinearMap.trace_mul_comm ℂ A, mul_assoc,
      sub_self]
  · intro A B ha
    unfold strace
    have negComp : -(A * P) * B = -((A * P) * B) := by
      apply LinearMap.ext
      intro x
      rfl
    rw [mul_add, map_add, ← mul_assoc, ha, negComp, map_neg, mul_assoc,
      LinearMap.trace_mul_comm ℂ A, mul_assoc, neg_add_cancel]
