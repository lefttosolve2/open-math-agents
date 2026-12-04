import OMAReductions.R_InverseGalois_inverse_galois_problem_R1

/-!
# Cayley subgroup and separable-polynomial reduction for the Inverse Galois Problem

Proves `H1` of `InverseGalois.inverse_galois_problem.R1`:
discharges trivial groups using `ℚ` itself, and embeds any nontrivial finite group `G` via
Cayley's theorem as a nontrivial subgroup of `Equiv.Perm (Fin (Fintype.card G))`, then realizes it
via the splitting field of the given separable polynomial `f : Polynomial ℚ`.
-/

open InverseGalois Polynomial

theorem OMA.solution : OMA.R_InverseGalois_inverse_galois_problem_R1.H1 := by
  intro h G _ _
  by_cases hsub : Subsingleton G
  · refine ⟨⟨{
      L := ℚ
      to_field := inferInstance
      to_algebra := inferInstance
      to_isGalois := inferInstance
      iso :=
        { toFun := fun _ => AlgEquiv.refl
          invFun := fun _ => 1
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _
          map_mul' := fun _ _ => Subsingleton.elim _ _ } }⟩⟩
  · have hnt : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
    let n : ℕ := Fintype.card G
    have hn : 2 ≤ n := Fintype.one_lt_card
    let eG : G ≃ Fin n := Fintype.equivFin G
    let φ : G →* Equiv.Perm (Fin n) :=
      eG.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G G)
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      have h1 : MulAction.toPermHom G G a = MulAction.toPermHom G G b :=
        eG.permCongrHom.injective hab
      have h2 := congrFun (congrArg DFunLike.coe h1) (1 : G)
      simpa using h2
    let eH : G ≃* φ.range :=
      MulEquiv.ofBijective φ.rangeRestrict
        ⟨fun a b hab => hφ_inj (congrArg Subtype.val hab), φ.rangeRestrict_surjective⟩
    have hH_nt : Nontrivial φ.range := by
      obtain ⟨a, b, hab⟩ := hnt.exists_pair_ne
      exact ⟨⟨eH a, eH b, fun he => hab (eH.injective he)⟩⟩
    obtain ⟨f, hf_sep, ⟨eGal⟩⟩ := h n φ.range hn hH_nt
    have : IsSplittingField ℚ f.SplittingField f :=
      ⟨SplittingField.splits f, SplittingField.adjoin_rootSet f⟩
    have hgal : IsGalois ℚ f.SplittingField :=
      IsGalois.of_separable_splitting_field (p := f) hf_sep
    exact ⟨⟨{
      L := f.SplittingField
      to_field := inferInstance
      to_algebra := inferInstance
      to_isGalois := hgal
      iso := eH.trans eGal }⟩⟩
