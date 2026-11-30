import OMAStatements.S_mo_306788

open AlgebraicGeometry
open OMA.S_mo_306788

theorem OMA.solution : type_of% @OMA.S_mo_306788.main := by
  intro X I J U
  dsimp
  let A := I.ideal U
  let B := J.ideal U
  have restrict_mk {P Q : Ideal Γ(X, U.1)} (h : P ≤ Q) (x : Γ(X, U.1)) :
      restrictQuotient h (Ideal.Quotient.mk P x) = Ideal.Quotient.mk Q x := rfl
  refine ⟨?_, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).2
    intro t ht
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
    apply Ideal.Quotient.eq_zero_iff_mem.2
    exact ⟨Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Prod.fst ht),
      Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Prod.snd ht)⟩
  · intro t
    obtain ⟨x, y⟩ := t
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [AddMonoidHom.coprod_apply, restrict_mk, AddMonoidHom.neg_apply,
      ← sub_eq_add_neg, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
      refine ⟨Ideal.Quotient.mk _ (x - a), ?_⟩
      apply Prod.ext
      · simp [restrict_mk, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      · have e : x - a = y + b := by
          rw [sub_eq_iff_eq_add]
          rw [eq_sub_iff_add_eq] at hab
          rw [← hab]
          abel
        simp [restrict_mk, e, Ideal.Quotient.eq_zero_iff_mem.mpr hb]
    · rintro ⟨z, h⟩
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hA : z - x ∈ A := Ideal.Quotient.eq_zero_iff_mem.1 (by
        rw [map_sub, sub_eq_zero]
        exact congrArg Prod.fst h)
      have hB : z - y ∈ B := Ideal.Quotient.eq_zero_iff_mem.1 (by
        rw [map_sub, sub_eq_zero]
        exact congrArg Prod.snd h)
      exact Submodule.mem_sup.2 ⟨x - z, by simpa using A.neg_mem hA, z - y, hB, by abel⟩
  · intro t
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
    refine ⟨(Ideal.Quotient.mk A x, 0), ?_⟩
    simp only [AddMonoidHom.coprod_apply, map_zero, add_zero]
    exact restrict_mk (le_sup_left : A ≤ A ⊔ B) x
