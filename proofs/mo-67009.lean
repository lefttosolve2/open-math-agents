import OMAStatements.S_mo_67009

namespace OMA.X_mo_67009

open OMA.S_mo_67009

private def leftIdeal {R : Type*} [Ring R] (I : TwoSidedIdeal R) : Ideal R where
  carrier := I
  zero_mem' := I.zero_mem
  add_mem' := I.add_mem
  smul_mem' := fun {r x} hx => I.mul_mem_left r x hx

private def rightAnn {R : Type*} [Ring R] (I : TwoSidedIdeal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x | ∀ y ∈ I, y*x = 0}
    (fun y _ => mul_zero y)
    (fun {x z} hx hz y hy => by rw [mul_add, hx y hy, hz y hy, add_zero])
    (fun {x} hx y hy => by rw [mul_neg, hx y hy, neg_zero])
    (fun {r x} hx y hy => by rw [← mul_assoc, hx _ (I.mul_mem_right y r hy)])
    (fun {x r} hx y hy => by rw [← mul_assoc, hx y hy, zero_mul])

private theorem mem_rightAnn {R : Type*} [Ring R] {I : TwoSidedIdeal R} {x : R} :
    x ∈ rightAnn I ↔ ∀ y ∈ I, y*x = 0 := by
  unfold rightAnn
  rw [TwoSidedIdeal.mem_mk']
  rfl

private theorem semisimple_complement (R : Type*) [Ring R] [IsSemisimpleRing R]
    (I : TwoSidedIdeal R) : IsCompl (rightAnn I) I := by
  constructor
  · apply disjoint_iff_inf_le.mpr
    let K := rightAnn I ⊓ I
    obtain ⟨e, he, hgen⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (leftIdeal K)
    have heK : e ∈ K := by
      change e ∈ leftIdeal K
      rw [hgen]
      exact Ideal.mem_span_singleton_self e
    have heI : e ∈ I := (inf_le_right : K ≤ I) heK
    have heL : e ∈ rightAnn I := (inf_le_left : K ≤ rightAnn I) heK
    have hzero : e = 0 := he.eq.symm.trans (mem_rightAnn.mp heL e heI)
    intro x hx
    change x ∈ leftIdeal K at hx
    rw [hgen, Ideal.mem_span_singleton'] at hx
    obtain ⟨r, hr⟩ := hx
    have h : x = 0 := hr.symm.trans (by simp [hzero])
    rw [h]
    exact (⊥ : TwoSidedIdeal R).zero_mem
  · apply codisjoint_iff.mpr
    apply (TwoSidedIdeal.one_mem_iff _).mp
    obtain ⟨e, he, hgen⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (leftIdeal I)
    have heI : e ∈ I := by
      change e ∈ leftIdeal I
      rw [hgen]
      exact Ideal.mem_span_singleton_self e
    have hx : (1-e) ∈ rightAnn I := mem_rightAnn.mpr fun x hx => by
      change x ∈ leftIdeal I at hx
      rw [hgen, Ideal.mem_span_singleton'] at hx
      obtain ⟨a, rfl⟩ := hx
      rw [mul_sub, mul_one, mul_assoc, he.eq, sub_self]
    exact TwoSidedIdeal.mem_sup.mpr ⟨1-e, hx, e, heI, sub_add_cancel _ _⟩

end OMA.X_mo_67009

open OMA.S_mo_67009 OMA.X_mo_67009 in
theorem OMA.solution : type_of% @OMA.S_mo_67009.main := by
  intro k G V _ _ _ _ _ _ ρ hG
  let _ : NeZero (Nat.card G : k) := ⟨by simpa [Nat.card_eq_fintype_card] using hG⟩
  let _ : IsSemisimpleRing (QuotAlg ρ) :=
    RingHom.isSemisimpleRing_of_surjective (annEnd ρ).ringCon.mk'
      (annEnd ρ).ringCon.mk'_surjective
  exact ⟨_, semisimple_complement _ (annI ρ)⟩
