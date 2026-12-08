import OMAStatements.S_mo_458564

open OMA.S_mo_458564

namespace OMA.S_mo_458564

theorem ideal_eq_span_idempotent_of_semisimple_module
    (R : Type*) [Ring R] [IsSemisimpleModule R R] (I : Ideal R) :
    ∃ e : R, e * e = e ∧ I = Ideal.span {e} := by
  let S : Submodule R R := I
  obtain ⟨T, hT⟩ := (inferInstance : IsSemisimpleModule R R).exists_isCompl S
  have htop : (1 : R) ∈ S ⊔ T := by
    rw [hT.sup_eq_top]
    simp
  obtain ⟨e, heS, t, htT, h1⟩ := Submodule.mem_sup.mp htop
  have hsum : e + t = 1 := by rw [h1]
  have ht_eq : t = 1 - e := by
    rw [← hsum]
    abel
  have hzero : ∀ x : R, x ∈ S → x * t = 0 := by
    intro x hxS
    have hxeS : x * e ∈ S := by
      simpa [smul_eq_mul] using S.smul_mem x heS
    have hsubS : x - x * e ∈ S := S.sub_mem hxS hxeS
    have hxteq : x * t = x - x * e := by
      rw [ht_eq, mul_sub, mul_one]
    have hmemS : x * t ∈ S := by
      rw [hxteq]
      exact hsubS
    have hmemT : x * t ∈ T := by
      simpa [smul_eq_mul] using T.smul_mem x htT
    have hmem : x * t ∈ S ⊓ T := ⟨hmemS, hmemT⟩
    rw [hT.inf_eq_bot] at hmem
    exact (Submodule.mem_bot R).mp hmem
  have heq : e * e = e := by
    have het : e * t = 0 := hzero e heS
    calc
      e * e = e * e + e * t := by rw [het, add_zero]
      _ = e * (e + t) := by rw [mul_add]
      _ = e * 1 := by rw [hsum]
      _ = e := by rw [mul_one]
  let J : Ideal R := Ideal.span ({e} : Set R)
  have hI_le : I ≤ J := by
    intro x hxI
    have hxS : x ∈ S := by
      simpa [S] using hxI
    have hxeq : x = x * e := by
      calc
        x = x * 1 := by rw [mul_one]
        _ = x * (e + t) := by rw [hsum]
        _ = x * e + x * t := by rw [mul_add]
        _ = x * e + 0 := by rw [hzero x hxS]
        _ = x * e := by rw [add_zero]
    have heJ : e ∈ J := by
      dsimp [J]
      exact Ideal.subset_span (by simp)
    have hxeJ : x * e ∈ J := by
      simpa [smul_eq_mul] using J.smul_mem x heJ
    rw [hxeq]
    exact hxeJ
  have heI : e ∈ I := by
    simpa [S] using heS
  have hspan_le : J ≤ I := by
    dsimp [J]
    refine Ideal.span_le.2 ?_
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    exact heI
  refine ⟨e, heq, ?_⟩
  have hIeq : I = J := le_antisymm hI_le hspan_le
  simpa [J] using hIeq

end OMA.S_mo_458564

theorem OMA.solution : type_of% @OMA.S_mo_458564.main := by
  intro R _ _ I
  exact OMA.S_mo_458564.ideal_eq_span_idempotent_of_semisimple_module R I
