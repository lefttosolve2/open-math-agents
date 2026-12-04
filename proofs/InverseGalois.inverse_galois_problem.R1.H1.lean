import OMAReductions.R_InverseGalois_inverse_galois_problem_R1

open InverseGalois

theorem OMA.solution : OMA.R_InverseGalois_inverse_galois_problem_R1.H1 := by
  intro hcore G _ _
  by_cases htriv : Fintype.card G ≤ 1
  · have hsubG : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp htriv
    have hsubGal : Subsingleton (ℚ ≃ₐ[ℚ] ℚ) := by
      constructor
      intro a b
      ext x
      have hx : x = algebraMap ℚ ℚ x := rfl
      rw [hx, AlgEquiv.commutes, AlgEquiv.commutes]
    let e : G ≃* (ℚ ≃ₐ[ℚ] ℚ) :=
      { toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun x => Subsingleton.elim _ x
        right_inv := fun x => Subsingleton.elim _ x
        map_mul' := fun _ _ => (mul_one 1).symm }
    exact ⟨⟨{ L := ℚ
              to_field := inferInstance
              to_algebra := inferInstance
              to_isGalois := inferInstance
              iso := e }⟩⟩
  · have hcard2 : 2 ≤ Fintype.card G := by omega
    set n : ℕ := Fintype.card G
    let eqv : G ≃ Fin n := Fintype.equivFin G
    let conjIso : Equiv.Perm G ≃* Equiv.Perm (Fin n) :=
      { toFun := fun σ => eqv.symm.trans (σ.trans eqv)
        invFun := fun τ => eqv.trans (τ.trans eqv.symm)
        left_inv := fun σ => by ext x; simp
        right_inv := fun τ => by ext i; simp
        map_mul' := fun σ₁ σ₂ => by ext i; simp }
    let emb : G →* Equiv.Perm (Fin n) :=
      conjIso.toMonoidHom.comp (MulAction.toPermHom G G)
    have hemb_inj : Function.Injective emb := by
      intro a b hab
      have h1 : MulAction.toPermHom G G a = MulAction.toPermHom G G b :=
        conjIso.injective hab
      have h2 := Equiv.ext_iff.mp h1 1
      simpa using h2
    let H : Subgroup (Equiv.Perm (Fin n)) := emb.range
    let eGH : G ≃* H := MulEquiv.ofBijective emb.rangeRestrict
      ⟨fun a b h => hemb_inj (congrArg Subtype.val h), emb.rangeRestrict_surjective⟩
    have hH_nontriv : Nontrivial H := by
      have hG_nontriv : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨a, b, hab⟩ := hG_nontriv
      exact ⟨⟨eGH a, eGH b, fun h => hab (eGH.injective h)⟩⟩
    obtain ⟨f, hf_sep, ⟨eHGal⟩⟩ := hcore n H hcard2 hH_nontriv
    haveI : Polynomial.IsSplittingField ℚ f.SplittingField f :=
      Polynomial.IsSplittingField.splittingField f
    haveI : IsGalois ℚ f.SplittingField :=
      IsGalois.of_separable_splitting_field hf_sep
    exact ⟨⟨{ L := f.SplittingField
              to_field := inferInstance
              to_algebra := inferInstance
              to_isGalois := inferInstance
              iso := eGH.trans eHGal }⟩⟩
