import OMAStatements.S_mo_313448

/-!
Independent proof for the one-element-group witness already fixed by the target.
Source: Ali Taghavi, MathOverflow313448 (CC BY-SA, unrefereed, no DOI).
The witness and statement are due to @Aryan-Poonacha, PR87204.
Evaluation identifies Chars with the torsion subgroup of the circle.
It is dense and proper; local compactness would imply completeness and
closedness. This is a standard counterexample, not new mathematical discovery.
No external Lean proof or answer proof of this target was copied.
-/

namespace D8Chars
open OMA.S_mo_313448 Set

abbrev H := AddCommGroup.torsion Torus

lemma torsion_dense : Dense (H : Set Torus) := by
  letI : Fact (0<(1 : ℝ)) := ⟨zero_lt_one⟩
  have hsur : Function.Surjective (fun x : ℝ => (x : Torus)) :=
    QuotientAddGroup.mk_surjective
  have hcoe : Continuous (fun x : ℝ => (x : Torus)) :=
    AddCircle.continuous_mk' (1 : ℝ)
  have hd : DenseRange (fun q : ℚ => ((q : ℝ) : Torus)) :=
    hsur.denseRange.comp (Rat.denseRange_cast (𝕜 := ℝ)) hcoe
  apply Dense.mono (s₁ := range (fun q : ℚ => ((q : ℝ) : Torus))) ?_ hd
  rintro x ⟨q,rfl⟩
  change IsOfFinAddOrder ((q : ℝ) : Torus)
  exact AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mpr ⟨q,by simp⟩

lemma sqrt_not_mem : ((Real.sqrt 2 : ℝ) : Torus)∉H := by
  letI : Fact (0<(1 : ℝ)) := ⟨zero_lt_one⟩
  intro h
  change IsOfFinAddOrder ((Real.sqrt 2 : ℝ) : Torus) at h
  obtain ⟨q,hq⟩ := AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mp h
  exact irrational_sqrt_two ⟨q,by simpa using hq⟩

lemma torsion_not_locally_compact : ¬ LocallyCompactSpace H := by
  intro h
  letI : LocallyCompactSpace H := h
  letI : CompleteSpace H :=
    IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace
  have hc : IsComplete (H : Set Torus) :=
    (completeSpace_coe_iff_isComplete (s := (H : Set Torus))).mp inferInstance
  have ht : (H : Set Torus)=univ := hc.isClosed.closure_eq.symm.trans torsion_dense.closure_eq
  apply sqrt_not_mem
  change ((Real.sqrt 2 : ℝ) : Torus)∈(H : Set Torus)
  rw [ht]
  trivial

noncomputable def charsHomeomorph : Chars ≃ₜ H where
  toFun f := ⟨f.val (),by
    have h := f.property () ()
    simpa using H.neg_mem h⟩
  invFun x := ⟨ContinuousMap.const Unit x.val,by
    intro a b
    simpa using H.neg_mem x.property⟩
  left_inv f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro a
    cases a
    rfl
  right_inv x := by
    apply Subtype.ext
    rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_eval_const ()).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ContinuousMap.continuous_const'.comp continuous_subtype_val

lemma full : ¬ LocallyCompactSpace Chars := by
  intro h
  exact torsion_not_locally_compact (charsHomeomorph.locallyCompactSpace_iff.mp h)

end D8Chars


theorem OMA.solution : type_of% @OMA.S_mo_313448.main := by
  exact D8Chars.full
