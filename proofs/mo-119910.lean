import OMAStatements.S_mo_119910
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_119910.main := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set a : AddCircle (1 : ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) with ha
  have hdense_a : DenseRange (· • a : ℤ → AddCircle (1 : ℝ)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by rw [div_one]; exact irrational_sqrt_two)
  have hord : addOrderOf a = 0 := AddCircle.denseRange_zsmul_iff.mp hdense_a
  let f : ℚ →+ AddCircle (1 : ℝ) :=
    (QuotientAddGroup.mk' _).comp (Rat.castHom ℝ).toAddMonoidHom
  have hfd : Dense (f.range : Set (AddCircle (1 : ℝ))) := by
    rw [AddMonoidHom.coe_range]
    exact (QuotientAddGroup.mk'_surjective _).denseRange.comp Rat.denseRange_cast
      continuous_quotient_mk'
  have hΓinf : Infinite (AddSubgroup.zmultiples a) := by
    have h := Nat.card_zmultiples a
    rw [hord] at h
    rcases Nat.card_eq_zero.mp h with h | h
    · exact absurd h (not_isEmpty_of_nonempty _)
    · exact h
  refine ⟨AddSubgroup.zmultiples a, f.range, ?_, hfd, ?_, hΓinf, ?_, ?_,
    ⟨a, AddSubgroup.mem_zmultiples a, hord, rfl⟩, ?_⟩
  · rw [AddSubgroup.coe_zmultiples]
    exact hdense_a
  · have hc : ((AddSubgroup.zmultiples a : AddSubgroup _) : Set (AddCircle (1 : ℝ))).Countable := by
      rw [AddSubgroup.coe_zmultiples]
      exact Set.countable_range _
    exact hc.to_subtype
  · have hc : (f.range : Set (AddCircle (1 : ℝ))).Countable := by
      rw [AddMonoidHom.coe_range]
      exact Set.countable_range _
    exact hc.to_subtype
  · by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hfs : (f.range : Set (AddCircle (1 : ℝ))).Finite := Set.toFinite _
    have huniv : (f.range : Set (AddCircle (1 : ℝ))) = Set.univ := by
      rw [← hfd.closure_eq, hfs.isClosed.closure_eq]
    have hΓfin : ((AddSubgroup.zmultiples a : AddSubgroup _) : Set (AddCircle (1 : ℝ))).Finite :=
      hfs.subset (by rw [huniv]; exact Set.subset_univ _)
    exact (Set.infinite_coe_iff.mp hΓinf) hΓfin
  · rintro _ ⟨q, rfl⟩
    have h := AddCircle.addOrderOf_coe_rat (p := (1 : ℝ)) (q := q)
    rw [mul_one] at h
    apply addOrderOf_pos_iff.mp
    show 0 < addOrderOf (((q : ℝ)) : AddCircle (1 : ℝ))
    rw [h]
    exact q.pos
