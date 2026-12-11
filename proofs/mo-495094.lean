import OMAStatements.S_mo_495094

-- Crux
-- For every universe u, there exists
-- S : ShortComplex ((TopCat.of (ULift.{u} Prop)).Sheaf (ModuleCat.{u} (ULift.{u} (ZMod 2))))
-- such that S.ShortExact and for every s : S.X₃ ⟶ S.X₂, s ≫ S.g ≠ 𝟙 S.X₃.

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Abelian
open scoped Classical

noncomputable section

namespace MOSierpinski

universe u

private abbrev X := TopCat.of (ULift.{u} Prop)
private abbrev K := ULift.{u} (ZMod 2)
private abbrev C := ModuleCat.{u} K.{u}
private abbrev M : C.{u} := ModuleCat.of K.{u} K.{u}

private abbrev closedPoint : X.{u} := ULift.up False
private abbrev openPoint : X.{u} := ULift.up True

private lemma univ_of_false {U : Set X.{u}} (hU : IsOpen U) (hf : closedPoint ∈ U) :
    U = Set.univ := by
  have hm := (ULift.isOpen_iff.mp hU).mem_nhds (show False ∈ ULift.up ⁻¹' U from hf)
  rw [nhds_false, Filter.mem_top] at hm
  apply Set.eq_univ_of_forall
  intro x
  have hx : x.down ∈ ULift.up ⁻¹' U := hm.symm ▸ Set.mem_univ x.down
  exact hx

private lemma generic_specializes : openPoint.{u} ⤳ closedPoint.{u} := by
  refine specializes_iff_forall_open.mpr fun U hU hf => ?_
  simp [univ_of_false hU hf]

private abbrev E : X.{u}.Sheaf C.{u} := skyscraperSheaf (X := X) openPoint M
private abbrev F : X.{u}.Sheaf C.{u} := skyscraperSheaf (X := X) closedPoint M

-- The skyscraper at the open point maps to the skyscraper at the closed point.
private def projection : E.{u} ⟶ F.{u} :=
  ObjectProperty.homMk
    (StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf (X := X.{u}) closedPoint
      (skyscraperPresheafStalkOfSpecializes (X := X.{u}) openPoint M.{u}
        generic_specializes.{u}).hom)

private lemma projection_epi : Epi projection.{u} := by
  have h (U : (Opens X.{u})ᵒᵖ) : Epi (projection.hom.app U) := by
    by_cases hf : closedPoint ∈ unop U
    · change Epi ((StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf
        (X := X.{u}) closedPoint
        (skyscraperPresheafStalkOfSpecializes (X := X.{u}) openPoint M.{u}
          generic_specializes.{u}).hom).app U)
      rw [StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf_app]
      erw [dif_pos hf]
      rw [germ_skyscraperPresheafStalkOfSpecializes_hom_assoc]
      erw [eqToHom_trans]
      have ht : openPoint ∈ unop U :=
        (generic_specializes.{u}).mem_open (unop U).2 hf
      have hEq : E.obj.obj U = F.obj.obj U := by
        change (skyscraperPresheaf (X := X.{u}) openPoint M).obj U =
          (skyscraperPresheaf (X := X.{u}) closedPoint M).obj U
        simp only [skyscraperPresheaf_obj, if_pos ht, if_pos hf]
      haveI : IsIso (eqToHom hEq) := (eqToIso hEq).isIso_hom
      exact inferInstanceAs (Epi (eqToHom hEq))
    · have hz : IsZero (F.obj.obj U) :=
        (isTerminalSkyscraperSheafObjObjOfNotMem hf).isZero
      exact ⟨fun f g _ => hz.eq_of_src f g⟩
  letI : ∀ U, Epi (projection.hom.app U) := h
  exact (TopCat.Sheaf.forget C X).epi_of_epi_map (f := projection)
    (NatTrans.epi_of_epi_app projection.hom)

private abbrev trueOpen : Opens X.{u} :=
  ⟨ULift.down ⁻¹' {True}, continuous_uliftDown.isOpen_preimage _ isOpen_singleton_true⟩

private lemma false_not_in_trueOpen : closedPoint.{u} ∉ trueOpen := by
  change False ∉ ({True} : Set Prop)
  simp

private lemma projection_nonsplit (s : F.{u} ⟶ E.{u}) : s ≫ projection ≠ 𝟙 F := by
  let T : (Opens X.{u})ᵒᵖ := op ⊤
  let V : (Opens X.{u})ᵒᵖ := op trueOpen
  let j : T ⟶ V := (homOfLE (le_top : trueOpen ≤ ⊤)).op
  have hj₀ : F.obj.map j = 0 :=
    (isTerminalSkyscraperSheafObjObjOfNotMem false_not_in_trueOpen).isZero.eq_of_tgt _ _
  have ht : openPoint ∈ unop V := by
    change True ∈ ({True} : Set Prop)
    simp
  have hj : IsIso (E.obj.map j) := by
    change IsIso ((skyscraperPresheaf (X := X) openPoint M).map j)
    rw [skyscraperPresheaf_map]
    rw [dif_pos ht]
    have htT : openPoint ∈ unop T := by simp [T]
    have hEq : (skyscraperPresheaf (X := X.{u}) openPoint M).obj T =
        (skyscraperPresheaf (X := X.{u}) openPoint M).obj V := by
      simp only [skyscraperPresheaf_obj, if_pos htT, if_pos ht]
    exact (eqToIso hEq).isIso_hom
  -- Naturality forces the section on the whole space to vanish.
  have hn := s.hom.naturality j
  rw [hj₀, zero_comp] at hn
  have hs : s.hom.app T = 0 := by
    apply (cancel_mono (E.obj.map j)).mp
    rw [zero_comp, ← hn]
  intro h
  have hi := congrArg (fun f : F ⟶ F => f.hom.app T) h
  change s.hom.app T ≫ projection.hom.app T = 𝟙 (F.obj.obj T) at hi
  rw [hs, zero_comp] at hi
  have he : F.obj.obj T = M := by
    change (if closedPoint ∈ (⊤ : Opens X.{u}) then _ else _) = _
    rw [if_pos (by simp)]
  have hzero : IsZero (F.obj.obj T) := (IsZero.iff_id_eq_zero _).mpr hi.symm
  have hzeroM : IsZero M := he ▸ hzero
  have h01 : (0 : K.{u}) = 1 :=
    congrArg (fun f : M ⟶ M => f.hom (1 : K.{u})) (hzeroM.eq_of_src 0 (𝟙 M))
  exact zero_ne_one h01

private lemma nonsplit_extension :
    ∃ S : ShortComplex (X.{u}.Sheaf C.{u}), S.ShortExact ∧
      ∀ s : S.X₃ ⟶ S.X₂, s ≫ S.g ≠ 𝟙 S.X₃ := by
  letI : Epi projection.{u} := projection_epi.{u}
  exact ⟨ShortComplex.mk (kernel.ι projection.{u}) projection.{u} (kernel.condition projection.{u}),
    ⟨ShortComplex.exact_kernel projection.{u}⟩, projection_nonsplit.{u}⟩

private lemma dimension_zero : OMA.S_mo_495094.HasCoveringDimension (ULift.{u} Prop) 0 := by
  refine ⟨⟨openPoint⟩, ?_, fun m hm => (Nat.not_lt_zero m hm).elim⟩
  intro U _ hU
  have htop : (⊤ : Opens X.{u}) ∈ U := by
    obtain ⟨A, hA, hFalse⟩ := hU closedPoint
    have he : A = ⊤ := Opens.ext (univ_of_false A.2 hFalse)
    simpa [he] using hA
  refine ⟨{⊤}, Set.finite_singleton _, ?_, ?_, ?_⟩
  · intro x
    exact ⟨⊤, by simp, by simp⟩
  · intro B hB
    exact ⟨⊤, htop, le_top⟩
  · intro x
    simpa using
      (Set.ncard_le_ncard (show {B ∈ ({⊤} : Set (Opens X.{u})) | x ∈ B} ⊆ {⊤}
        from fun _ h => h.1) (Set.finite_singleton _))

private lemma vanishing_impossible
    (h : ∀ F G : X.{u}.Sheaf C.{u}, Subsingleton (Ext F G 1)) : False := by
  obtain ⟨S, hS, hn⟩ := nonsplit_extension.{u}
  have hExt := h S.X₃ S.X₁
  have hz : hS.extClass = 0 := Subsingleton.elim _ _
  -- The connecting map sends the identity to the extension class.
  obtain ⟨t, ht⟩ :=
    Ext.covariant_sequence_exact₃ S.X₃ hS (Ext.mk₀ (𝟙 S.X₃)) (zero_add 1) (by simp [hz])
  refine hn (Ext.addEquiv₀ t) ?_
  apply Ext.addEquiv₀.symm.injective
  rwa [Ext.addEquiv₀_symm_apply, Ext.addEquiv₀_symm_apply,
    ← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]

end MOSierpinski

open MOSierpinski

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495094.main) := by
  intro H
  apply vanishing_impossible
  intro F G
  exact H (ULift Prop) 0 dimension_zero (ULift (ZMod 2)) F G 1 Nat.zero_lt_one
