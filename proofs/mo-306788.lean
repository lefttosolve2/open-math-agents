import OMAStatements.S_mo_306788
import Mathlib

namespace OMA.P_mo_306788

@[simp] lemma rq_mk {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) (r : R) :
    OMA.S_mo_306788.restrictQuotient h (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J r := rfl

lemma helper {R : Type*} [CommRing R] (A B : Ideal R) :
    Function.Injective
        ((OMA.S_mo_306788.restrictQuotient (inf_le_left : A ⊓ B ≤ A)).prod
          (OMA.S_mo_306788.restrictQuotient (inf_le_right : A ⊓ B ≤ B))) ∧
      Function.Exact
        ((OMA.S_mo_306788.restrictQuotient (inf_le_left : A ⊓ B ≤ A)).prod
          (OMA.S_mo_306788.restrictQuotient (inf_le_right : A ⊓ B ≤ B)))
        ((OMA.S_mo_306788.restrictQuotient (le_sup_left : A ≤ A ⊔ B)).coprod
          (-(OMA.S_mo_306788.restrictQuotient (le_sup_right : B ≤ A ⊔ B)))) ∧
      Function.Surjective
        ((OMA.S_mo_306788.restrictQuotient (le_sup_left : A ≤ A ⊔ B)).coprod
          (-(OMA.S_mo_306788.restrictQuotient (le_sup_right : B ≤ A ⊔ B)))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [AddMonoidHom.prod_apply, rq_mk, Prod.mk_eq_zero,
      Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_inf.mpr hx)
  · intro y
    obtain ⟨u, v⟩ := y
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective v
    constructor
    · intro h
      simp only [AddMonoidHom.coprod_apply, AddMonoidHom.neg_apply, rq_mk] at h
      rw [← sub_eq_add_neg, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_sup] at h
      obtain ⟨a, ha, b, hb, hab⟩ := h
      refine ⟨Ideal.Quotient.mk _ (a' - a), ?_⟩
      simp only [AddMonoidHom.prod_apply, rq_mk]
      refine Prod.ext ?_ ?_
      · show Ideal.Quotient.mk A (a' - a) = Ideal.Quotient.mk A a'
        rw [Ideal.Quotient.eq]
        have h1 : a' - a - a' = -a := by ring
        rw [h1]
        exact A.neg_mem ha
      · show Ideal.Quotient.mk B (a' - a) = Ideal.Quotient.mk B b'
        rw [Ideal.Quotient.eq]
        have h2 : a' - a - b' = b := by linear_combination -hab
        rw [h2]
        exact hb
    · rintro ⟨z, hz⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      simp only [AddMonoidHom.prod_apply, rq_mk, Prod.mk.injEq] at hz
      obtain ⟨h1, h2⟩ := hz
      simp only [AddMonoidHom.coprod_apply, AddMonoidHom.neg_apply]
      rw [← h1, ← h2, rq_mk, rq_mk, add_neg_cancel]
  · intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨(Ideal.Quotient.mk A r, 0), ?_⟩
    simp only [AddMonoidHom.coprod_apply, AddMonoidHom.neg_apply, rq_mk, map_zero, neg_zero,
      add_zero]

end OMA.P_mo_306788

theorem OMA.solution : type_of% @OMA.S_mo_306788.main := by
  intro X I J U
  exact OMA.P_mo_306788.helper _ _
