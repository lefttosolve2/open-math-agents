import OMAStatements.S_mo_306788

namespace OMA.P_mo_306788

open OMA.S_mo_306788 AlgebraicGeometry

private lemma restrictQuotient_mk {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) (r : R) :
    restrictQuotient h (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J r :=
  rfl

theorem solution : type_of% @OMA.S_mo_306788.main := by
  intro X I J U
  let R := Γ(X, U.1)
  let A : Ideal R := I.ideal U
  let B : Ideal R := J.ideal U
  let d := (restrictQuotient (inf_le_left : A ⊓ B ≤ A)).prod
    (restrictQuotient (inf_le_right : A ⊓ B ≤ B))
  let f := (restrictQuotient (le_sup_left : A ≤ A ⊔ B)).coprod
    (-(restrictQuotient (le_sup_right : B ≤ A ⊔ B)))
  refine ⟨?_, ?_, ?_⟩
  · -- Injectivity of diagonal
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : Ideal.Quotient.mk A r = 0 := congrArg Prod.fst hx
    have h2 : Ideal.Quotient.mk B r = 0 := congrArg Prod.snd hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at h1 h2 ⊢
    exact ⟨h1, h2⟩
  · -- Exactness at R/A × R/B
    intro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    constructor
    · intro hxy
      simp only [AddMonoidHom.coprod_apply, AddMonoidHom.neg_apply, restrictQuotient_mk,
        ← sub_eq_add_neg] at hxy
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_sup] at hxy
      obtain ⟨u, huA, v, hvB, huv⟩ := hxy
      refine ⟨Ideal.Quotient.mk (A ⊓ B) (a - u), ?_⟩
      ext
      · change Ideal.Quotient.mk A (a - u) = Ideal.Quotient.mk A a
        rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr huA, sub_zero]
      · change Ideal.Quotient.mk B (a - u) = Ideal.Quotient.mk B b
        have heq : a - u = b + v := by
          have : u + v = a - b := huv
          linear_combination -this
        rw [heq, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hvB, add_zero]
    · rintro ⟨z, hz⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      have h1 : Ideal.Quotient.mk A r = Ideal.Quotient.mk A a := congrArg Prod.fst hz
      have h2 : Ideal.Quotient.mk B r = Ideal.Quotient.mk B b := congrArg Prod.snd hz
      simp only [AddMonoidHom.coprod_apply, AddMonoidHom.neg_apply, restrictQuotient_mk,
        ← sub_eq_add_neg]
      have hrA : Ideal.Quotient.mk (A ⊔ B) r = Ideal.Quotient.mk (A ⊔ B) a := by
        have := congrArg (restrictQuotient (le_sup_left : A ≤ A ⊔ B)) h1
        exact this
      have hrB : Ideal.Quotient.mk (A ⊔ B) r = Ideal.Quotient.mk (A ⊔ B) b := by
        have := congrArg (restrictQuotient (le_sup_right : B ≤ A ⊔ B)) h2
        exact this
      rw [← hrA, ← hrB, sub_self]
  · -- Surjectivity of difference
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨(Ideal.Quotient.mk A r, 0), ?_⟩
    simp only [AddMonoidHom.coprod_apply, map_zero, add_zero]
    rfl

end OMA.P_mo_306788

theorem OMA.solution : type_of% @OMA.S_mo_306788.main :=
  OMA.P_mo_306788.solution
