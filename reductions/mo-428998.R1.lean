import OMAStatements.S_mo_428998

-- Reduction mo-428998.R1 of Subsets of $\mathbb{S}^n$ fixed by an orientation-reversing self-homeomorphism — Part 1
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_428998_R1

open OMA.S_mo_428998

private theorem conjugate_reversing (e r : S2 ≃ₜ S2) (hr : IsOrientationReversing r) :
    IsOrientationReversing ((e.trans r).trans e.symm) := by
  unfold IsOrientationReversing at hr ⊢
  intro h
  apply hr
  let a : C(S2, S2) := e
  let b : C(S2, S2) := e.symm
  have h' := (ContinuousMap.Homotopic.refl a).comp
    (h.comp (ContinuousMap.Homotopic.refl b))
  convert h' using 1 <;> ext x <;> simp [a, b]

-- The fixed point set of a reversing homeomorphism lies on a Jordan curve.
def H1 : Prop :=
  ∀ h : S2 ≃ₜ S2, IsOrientationReversing h →
    ∃ j : S1 → S2, Topology.IsEmbedding j ∧ ∀ x, h x = x → x ∈ Set.range j

-- An abstract circle embedding of a closed subset can be extended to an ambient Jordan curve.
def H2 : Prop :=
  ∀ Z : Set S2, IsClosed Z → (∃ f : Z → S1, Topology.IsEmbedding f) →
    ∃ j : S1 → S2, Topology.IsEmbedding j ∧ Z ⊆ Set.range j

-- The Jordan-Schoenflies straightening moves an embedded circle to the equator.
def H3 : Prop :=
  ∀ j : S1 → S2, Topology.IsEmbedding j →
    ∃ e : S2 ≃ₜ S2, ∀ x : S1, ((e (j x) : S2) : EuclideanSpace ℝ (Fin 3)) 2 = 0

-- Reflection across the equator is in the nonidentity homotopy class.
def H4 : Prop :=
  ∃ r : S2 ≃ₜ S2, IsOrientationReversing r ∧
    ∀ x : S2, (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 → r x = x

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_428998.main := by
  intro hFixedCurve hExtend hStraighten hReflection Z hZ
  constructor
  · rintro ⟨h, hh, hfix⟩
    obtain ⟨j, hj, hmem⟩ := hFixedCurve h hh
    let lift : Z → Set.range j := fun z => ⟨z, hmem z (hfix z z.property)⟩
    have hlift : Topology.IsEmbedding lift :=
      Topology.IsEmbedding.subtypeVal.of_comp_iff.mp Topology.IsEmbedding.subtypeVal
    exact ⟨hj.toHomeomorph.symm ∘ lift, hj.toHomeomorph.symm.isEmbedding.comp hlift⟩
  · intro h
    obtain ⟨j, hj, hsub⟩ := hExtend Z hZ h
    obtain ⟨e, he⟩ := hStraighten j hj
    obtain ⟨r, hr, hfix⟩ := hReflection
    refine ⟨(e.trans r).trans e.symm, conjugate_reversing e r hr, ?_⟩
    intro z hzZ
    obtain ⟨x, hx⟩ := hsub hzZ
    have hz : ((e z : S2) : EuclideanSpace ℝ (Fin 3)) 2 = 0 := hx ▸ he x
    change e.symm (r (e z)) = z
    rw [hfix _ hz, e.symm_apply_apply]

end OMA.R_mo_428998_R1
