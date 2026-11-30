import OMAReductions.R_mo_218298_R1

namespace A9MO218298

open Polynomial IntermediateField

theorem gen (x : AlgebraicClosure ℚ) : ∃ g : ℚ[X], g.Monic ∧ Irreducible g ∧
    ∀ y : AlgebraicClosure ℚ, aeval y g = 0 → x ∈ IntermediateField.adjoin ℚ {y} := by
  classical
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have hint : ∀ z : AlgebraicClosure ℚ, IsIntegral ℚ z := fun z => Algebra.IsIntegral.isIntegral z
  have hsplit : ((minpoly ℚ x).map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits :=
    IsAlgClosed.splits _
  obtain ⟨L, hL⟩ : ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      L = IntermediateField.adjoin ℚ ((minpoly ℚ x).rootSet (AlgebraicClosure ℚ)) := ⟨_, rfl⟩
  have hspl : IsSplittingField ℚ L (minpoly ℚ x) := by
    rw [hL]; exact IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have hnorm : Normal ℚ L := Normal.of_isSplittingField (minpoly ℚ x)
  have hfd : FiniteDimensional ℚ L := IsSplittingField.finiteDimensional L (minpoly ℚ x)
  have hxL : x ∈ L := by
    rw [hL]
    apply IntermediateField.subset_adjoin
    rw [mem_rootSet]
    exact ⟨minpoly.ne_zero (hint x), minpoly.aeval ℚ x⟩
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ L
  have hθi : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  have hmin : minpoly ℚ θ = minpoly ℚ (θ : AlgebraicClosure ℚ) :=
    (minpoly.algebraMap_eq (algebraMap L (AlgebraicClosure ℚ)).injective θ).symm
  have hfinL : Module.finrank ℚ L = (minpoly ℚ θ).natDegree := by
    rw [← IntermediateField.adjoin.finrank hθi, hθ, IntermediateField.finrank_top']
  refine ⟨minpoly ℚ (θ : AlgebraicClosure ℚ), minpoly.monic (hint _), minpoly.irreducible (hint _), ?_⟩
  intro y hy
  have hgy : minpoly ℚ (θ : AlgebraicClosure ℚ) = minpoly ℚ y :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (hint _)) hy (minpoly.monic (hint _))
  have hyL : y ∈ L := by
    apply IsIntegral.mem_intermediateField_of_minpoly_splits (hint y)
    rw [← hgy, ← hmin]
    exact Normal.splits hnorm θ
  have hle : IntermediateField.adjoin ℚ {y} ≤ L := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact hyL
  have heq : IntermediateField.adjoin ℚ {y} = L := by
    apply IntermediateField.eq_of_le_of_finrank_eq hle
    rw [IntermediateField.adjoin.finrank (hint y), hfinL, hmin, hgy]
  rw [heq]
  exact hxL

end A9MO218298

theorem OMA.solution : OMA.R_mo_218298_R1.H2 := by
  unfold OMA.R_mo_218298_R1.H2
  exact A9MO218298.gen
