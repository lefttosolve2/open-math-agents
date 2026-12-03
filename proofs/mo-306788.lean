import OMAStatements.S_mo_306788

open OMA.S_mo_306788

namespace OMA.X_mo_306788

lemma restrict_mk {R : Type*} [CommRing R] {A B : Ideal R} (h : A ≤ B) (x : R) :
    restrictQuotient h (Ideal.Quotient.mk A x) = Ideal.Quotient.mk B x := by
  change Ideal.quotientMap B (RingHom.id R) h (Ideal.Quotient.mk A x) = _
  exact Ideal.quotientMap_mk

end OMA.X_mo_306788

open OMA.X_mo_306788

theorem OMA.solution : type_of% @OMA.S_mo_306788.main := by
  intro X I J U
  let A := I.ideal U
  let B := J.ideal U
  dsimp only
  constructor
  · intro x y h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    have e₁ := congrArg Prod.fst h
    have e₂ := congrArg Prod.snd h
    simp only [AddMonoidHom.prod_apply, restrict_mk] at e₁ e₂
    exact Ideal.Quotient.eq.mpr ⟨Ideal.Quotient.eq.mp e₁, Ideal.Quotient.eq.mp e₂⟩
  constructor
  · rintro ⟨x,y⟩
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [AddMonoidHom.coprod_apply, AddMonoidHom.neg_apply, restrict_mk, ← sub_eq_add_neg,
      sub_eq_zero]
    constructor
    · intro h
      have hm := Ideal.Quotient.eq.mp h
      obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hm
      refine ⟨Ideal.Quotient.mk _ (a-u), ?_⟩
      simp only [AddMonoidHom.prod_apply, restrict_mk, Prod.mk.injEq]
      exact ⟨Ideal.Quotient.eq.mpr (by simpa using A.neg_mem hu),
        Ideal.Quotient.eq.mpr (by
          have e : a-u-b = v := by linear_combination -he
          exact e ▸ hv)⟩
    · rintro ⟨x,hx⟩
      obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective x
      simp only [AddMonoidHom.prod_apply, restrict_mk, Prod.mk.injEq] at hx
      have h1 := congrArg (restrictQuotient (le_sup_left : A ≤ A ⊔ B)) hx.1
      have h2 := congrArg (restrictQuotient (le_sup_right : B ≤ A ⊔ B)) hx.2
      have h' := h1.symm.trans h2
      change restrictQuotient (le_sup_left : A ≤ A ⊔ B) (Ideal.Quotient.mk A a) =
        restrictQuotient (le_sup_right : B ≤ A ⊔ B) (Ideal.Quotient.mk B b) at h'
      rw [restrict_mk,restrict_mk] at h'
      exact h'
  · intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨(Ideal.Quotient.mk _ a, 0), by simp [AddMonoidHom.coprod_apply, restrict_mk]⟩
