import OMAStatements.S_mo_457481

open OMA.S_mo_457481

lemma OMA.aux_homeo (F : Set Plane) (v : Plane) (hv : ‖v‖ = 1) :
    ∃ h : Plane ≃ₜ Plane, ∀ x, h x = x + (Metric.infDist x F / 2) • v := by
  have hL : ApproximatesLinearOn (fun x : Plane => x + (Metric.infDist x F / 2) • v)
      ((ContinuousLinearEquiv.refl ℝ Plane : Plane ≃L[ℝ] Plane) : Plane →L[ℝ] Plane)
      Set.univ (1/2) := by
    rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith]
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have e0 : ∀ z : Plane, ((ContinuousLinearEquiv.refl ℝ Plane : Plane ≃L[ℝ] Plane) :
      Plane →L[ℝ] Plane) z = z := fun _ => rfl
    simp only [Pi.sub_apply, e0, add_sub_cancel_left]
    rw [dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs]
    have := Metric.lipschitz_infDist_pt (s := F) |>.dist_le_mul x y
    rw [Real.dist_eq] at this
    simp only [NNReal.coe_one, one_mul] at this
    have e : Metric.infDist x F / 2 - Metric.infDist y F / 2
      = (Metric.infDist x F - Metric.infDist y F) / 2 := by ring
    rw [e, abs_div]
    push_cast
    rw [abs_two]; linarith
  refine ⟨hL.toHomeomorph _ (Or.inr ?_), fun x => rfl⟩
  have : ‖((ContinuousLinearEquiv.refl ℝ Plane).symm : Plane →L[ℝ] Plane)‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    exact ContinuousLinearMap.norm_id_le
  have hpos : 0 < ‖((ContinuousLinearEquiv.refl ℝ Plane).symm : Plane →L[ℝ] Plane)‖₊ := by
    rw [ContinuousLinearEquiv.refl_symm]
    have : ((ContinuousLinearEquiv.refl ℝ Plane : Plane ≃L[ℝ] Plane) : Plane →L[ℝ] Plane)
      = ContinuousLinearMap.id ℝ Plane := rfl
    rw [this, ← NNReal.coe_pos, coe_nnnorm, ContinuousLinearMap.norm_id]
    norm_num
  calc (1/2 : NNReal) < 1 := by norm_num
    _ ≤ _ := (one_le_inv₀ hpos).mpr this

lemma OMA.fix_closed (U : Subgroup OriginGroup) :
    IsClosed (MulAction.fixedPoints U Plane) := by
  have : MulAction.fixedPoints U Plane = ⋂ u : U, {x | ((u : OriginGroup) : Plane ≃ₜ Plane) x = x} := by
    ext x; simp only [MulAction.mem_fixedPoints, Set.mem_iInter, Set.mem_setOf_eq]; rfl
  rw [this]
  exact isClosed_iInter fun u => isClosed_eq (Homeomorph.continuous _) continuous_id

lemma OMA.zero_mem (U : Subgroup OriginGroup) : (0 : Plane) ∈ MulAction.fixedPoints U Plane := by
  intro u
  exact ((u : OriginGroup)).2

def OMA.Vsub (U : Subgroup OriginGroup) (i : Bool) : Subgroup OriginGroup where
  carrier := {g | g ∈ U ∧ ∀ p : Plane, (if i then ((g : Plane ≃ₜ Plane) p).1 else ((g : Plane ≃ₜ Plane) p).2) = (if i then p.1 else p.2)}
  one_mem' := ⟨U.one_mem, fun p => rfl⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨U.mul_mem ha hb, fun p => ?_⟩
    have := ha' ((b : Plane ≃ₜ Plane) p)
    have h2 := hb' p
    exact this.trans h2
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨U.inv_mem ha, fun p => ?_⟩
    have := ha' (((a⁻¹ : OriginGroup) : Plane ≃ₜ Plane) p)
    have e : ((a : Plane ≃ₜ Plane)) (((a⁻¹ : OriginGroup) : Plane ≃ₜ Plane) p) = p := by
      change ((a * a⁻¹ : OriginGroup) : Plane ≃ₜ Plane) p = p
      rw [mul_inv_cancel]; rfl
    rw [e] at this
    exact this.symm

theorem OMA.solution : type_of% @OMA.S_mo_457481.main := by
  intro U hU
  set F := MulAction.fixedPoints U Plane with hF
  have hFc : IsClosed F := OMA.fix_closed U
  have hF0 : (0 : Plane) ∈ F := OMA.zero_mem U
  have hFn : F.Nonempty := ⟨0, hF0⟩
  -- key: for each i, Vsub U i is in the set
  have key : ∀ i : Bool, OMA.Vsub U i ≤ U ∧ galoisClosure (OMA.Vsub U i) = U := by
    intro i
    refine ⟨fun g hg => hg.1, ?_⟩
    obtain ⟨h, hh⟩ := OMA.aux_homeo F (if i then ((0 : ℝ), (1 : ℝ)) else ((1 : ℝ), (0 : ℝ)))
      (by cases i <;> simp)
    have h0 : h ∈ MulAction.stabilizer (Plane ≃ₜ Plane) (0 : Plane) := by
      change h 0 = 0
      rw [hh, Metric.infDist_zero_of_mem hF0]; simp
    set hg : OriginGroup := ⟨h, h0⟩
    have hgU : hg ∈ U := by
      rw [← hU]
      unfold galoisClosure
      rw [mem_fixingSubgroup_iff]
      intro y hy
      change h y = y
      rw [hh, Metric.infDist_zero_of_mem hy]; simp
    have hgV : hg ∈ OMA.Vsub U i := by
      refine ⟨hgU, fun p => ?_⟩
      change (if i then (h p).1 else (h p).2) = _
      rw [hh]; cases i <;> simp
    have hfix : MulAction.fixedPoints (OMA.Vsub U i) Plane = F := by
      ext x
      constructor
      · intro hx
        have := hx ⟨hg, hgV⟩
        change h x = x at this
        rw [hh] at this
        rw [hFc.mem_iff_infDist_zero hFn]
        have h2 : (Metric.infDist x F / 2) • (if i then ((0 : ℝ), (1 : ℝ)) else ((1 : ℝ), (0 : ℝ))) = 0 := by
          simpa using this
        cases i <;> simp at h2 <;> linarith
      · intro hx v
        exact hx ⟨(v : OriginGroup), v.2.1⟩
    unfold galoisClosure
    rw [hfix]
    exact hU
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_sInf] at hg
  have h1 := (hg _ (key true)).2
  have h2 := (hg _ (key false)).2
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  ext p
  · simpa using h1 p
  · simpa using h2 p
