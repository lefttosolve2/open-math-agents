import OMAStatements.S_mo_119910

open OMA.S_mo_119910

namespace OMA.P_mo_119910
end OMA.P_mo_119910

theorem OMA.solution : type_of% @OMA.S_mo_119910.main := by
  have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  let a : AddCircle (1:ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1:ℝ))
  have hd : DenseRange (· • a : ℤ → AddCircle (1:ℝ)) := by
    rw [AddCircle.denseRange_zsmul_coe_iff]
    simpa using irrational_sqrt_two
  have ho : addOrderOf a = 0 := AddCircle.denseRange_zsmul_iff.1 hd
  let φ : ℚ →+ AddCircle (1:ℝ) :=
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))).comp (Rat.castHom ℝ).toAddMonoidHom
  have hφ : ∀ q : ℚ, φ q = ((q : ℝ) : AddCircle (1:ℝ)) := fun q => rfl
  have hΓinf : Infinite (AddSubgroup.zmultiples a) := by
    exact Set.infinite_coe_iff.2 (infinite_zmultiples.2 (addOrderOf_eq_zero_iff.1 ho))
  have hΛd : Dense (φ.range : Set (AddCircle (1:ℝ))) := by
    rw [AddMonoidHom.coe_range]
    have h1 : DenseRange ((QuotientAddGroup.mk : ℝ → AddCircle (1:ℝ)) ∘ ((↑) : ℚ → ℝ)) :=
      DenseRange.comp (QuotientAddGroup.mk_surjective.denseRange) Rat.denseRange_cast
        continuous_quot_mk
    exact h1
  refine ⟨AddSubgroup.zmultiples a, φ.range, ?_, hΛd, ?_, hΓinf, ?_, ?_, ⟨a, ?_, ho, rfl⟩, ?_⟩
  · rw [AddSubgroup.coe_zmultiples]; exact hd
  · have : (Set.range (· • a : ℤ → AddCircle (1:ℝ))).Countable := Set.countable_range _
    rw [← AddSubgroup.coe_zmultiples] at this
    exact this.to_subtype
  · have : (Set.range φ).Countable := Set.countable_range _
    rw [← AddMonoidHom.coe_range] at this
    exact this.to_subtype
  · by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hf : (φ.range : Set (AddCircle (1:ℝ))).Finite := Set.toFinite _
    have hu : (φ.range : Set (AddCircle (1:ℝ))) = Set.univ := by
      rw [← hf.isClosed.closure_eq]; exact hΛd.closure_eq
    have : Finite (AddCircle (1:ℝ)) := by
      rw [← Set.finite_univ_iff, ← hu]; exact hf
    exact not_finite (AddSubgroup.zmultiples a)
  · exact AddSubgroup.mem_zmultiples a
  · rintro _ ⟨q, rfl⟩
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨q.den, q.den_pos, ?_⟩
    rw [← map_nsmul, nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num, hφ, AddCircle.coe_eq_zero_iff]
    exact ⟨q.num, by simp⟩
