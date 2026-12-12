import OMAStatements.S_mo_495094

open OMA.S_mo_495094
open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.HasZeroObject
open TopologicalSpace TopCat Opposite

universe u

namespace OMA.P_mo_495094

theorem not_projective_skyscraper {X : TopCat.{u}} {k : Type u} [Field k]
    (x y : X) (hxy : ∀ U : Opens X, x ∈ U → y ∈ U)
    (V : Opens X) (hx : x ∉ V) (hy : y ∈ V) :
    ∃ F : X.Sheaf (ModuleCat.{u} k), ¬ Projective F := by
  classical
  let C := ModuleCat.{u} k
  let A : C := ModuleCat.of k k
  let F : X.Sheaf C := skyscraperSheaf x A
  let G : X.Sheaf C := skyscraperSheaf y A
  let P := F.presheaf
  let Q := G.presheaf
  have p_obj (U : (Opens X)ᵒᵖ) : P.obj U = if x ∈ U.unop then A else terminal C := rfl
  have q_obj (U : (Opens X)ᵒᵖ) : Q.obj U = if y ∈ U.unop then A else terminal C := rfl
  have zP (U : (Opens X)ᵒᵖ) (h : x ∉ U.unop) : IsZero (P.obj U) :=
    ((isZero_zero C).of_iso HasZeroObject.zeroIsoTerminal.symm).of_iso
      (eqToIso (by rw [p_obj, if_neg h]))
  let a (U : (Opens X)ᵒᵖ) : Q.obj U ⟶ P.obj U :=
    if h : x ∈ U.unop then eqToHom (by rw [p_obj, q_obj, if_pos h, if_pos (hxy _ h)]) else 0
  have p_map {U W : (Opens X)ᵒᵖ} (f : U ⟶ W) (h : x ∈ W.unop) :
      P.map f = eqToHom (by rw [p_obj, p_obj, if_pos (f.unop.le h), if_pos h]) := by
    change (skyscraperPresheaf x A).map f = _
    simp only [skyscraperPresheaf_map, dif_pos h]
    rfl
  have q_map {U W : (Opens X)ᵒᵖ} (f : U ⟶ W) (h : y ∈ W.unop) :
      Q.map f = eqToHom (by rw [q_obj, q_obj, if_pos (f.unop.le h), if_pos h]) := by
    change (skyscraperPresheaf y A).map f = _
    simp only [skyscraperPresheaf_map, dif_pos h]
    rfl
  let α : Q ⟶ P :=
    { app := a
      naturality := by
        intro U W f
        by_cases h : x ∈ W.unop
        · have hU := f.unop.le h
          dsimp only [a]
          rw [dif_pos h, dif_pos hU, p_map f h, q_map f (hxy _ h)]
          simp
        · exact (zP W h).eq_of_tgt _ _ }
  haveI (U : (Opens X)ᵒᵖ) : Epi (α.app U) := by
    by_cases h : x ∈ U.unop
    · change Epi (a U)
      dsimp only [a]
      rw [dif_pos h]
      infer_instance
    · exact (zP U h).epi _
  haveI : Epi α := NatTrans.epi_of_epi_app α
  let e : G ⟶ F := ObjectProperty.homMk α
  haveI : Epi e := (TopCat.Sheaf.forget C X).epi_of_epi_map (show Epi α from inferInstance)
  refine ⟨F, ?_⟩
  intro hf
  letI := hf
  obtain ⟨s, hs⟩ := Projective.factors (𝟙 F) e
  let T : (Opens X)ᵒᵖ := op ⊤
  let W : (Opens X)ᵒᵖ := op V
  let j : T ⟶ W := (homOfLE (show V ≤ ⊤ from le_top)).op
  have sz : s.1.app W = 0 := (zP W hx).eq_of_src _ _
  have hnat := s.1.naturality j
  change P.map j ≫ s.1.app W = s.1.app T ≫ Q.map j at hnat
  rw [sz, comp_zero] at hnat
  haveI : Mono (Q.map j) := by rw [q_map j hy]; infer_instance
  have st : s.1.app T = 0 := by
    apply (cancel_mono (Q.map j)).mp
    simpa using hnat.symm
  have ht := congrArg (fun f : F ⟶ F => f.1.app T) hs
  change s.1.app T ≫ α.app T = 𝟙 (P.obj T) at ht
  rw [st, zero_comp] at ht
  have hA : P.obj T = A := by rw [p_obj, if_pos (by trivial)]
  have hi : (𝟙 A : A ⟶ A) = 0 := by
    have hh := ht.symm
    exact (IsZero.iff_id_eq_zero _).mp
      (((IsZero.iff_id_eq_zero _).mpr hh).of_iso (eqToIso hA.symm))
  have hh := congrArg (fun f : A ⟶ A => f (1 : k)) hi
  change (1 : k) = 0 at hh
  exact one_ne_zero hh

end OMA.P_mo_495094

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495094.main) := by
  classical
  intro h
  let X := ULift Bool
  letI : TopologicalSpace X := Topology.upperSet X
  have hX := h X
  let x : X := ⟨false⟩
  let y : X := ⟨true⟩
  have hle (z : X) : x ≤ z := Bool.false_le z.down
  have hxy (U : Opens X) (hx : x ∈ U) (z : X) : z ∈ U :=
    (show IsUpperSet (U : Set X) from U.isOpen) (hle z) hx
  have hd : HasCoveringDimension X 0 := by
    refine ⟨⟨x⟩, ?_, by omega⟩
    intro U _ hc
    obtain ⟨B, hB, hxB⟩ := hc x
    refine ⟨{B}, Set.finite_singleton _, ?_, ?_, ?_⟩
    · intro z
      exact ⟨B, by simp, hxy B hxB z⟩
    · intro D hD
      have : D = B := by simpa using hD
      subst D
      exact ⟨B, hB, le_rfl⟩
    · intro z
      simpa using Set.ncard_le_ncard (show {D ∈ ({B} : Set (Opens X)) | z ∈ D} ⊆ {B} from
        fun _ hD => hD.1) (Set.finite_singleton B)
  let V : Opens X := Alexandrov.principalOpen y
  have hxV : x ∉ V := by
    change ¬ (true ≤ false)
    decide
  have hyV : y ∈ V := Alexandrov.self_mem_principalOpen _
  let k := ULift ℚ
  have hk := hX 0 hd k
  obtain ⟨F, hF⟩ := OMA.P_mo_495094.not_projective_skyscraper (X := TopCat.of X) (k := k)
    x y (fun U hx => hxy U hx y) V hxV hyV
  apply hF
  apply projective_iff_subsingleton_ext_one.mpr
  intro G
  exact hk F G 1 (by decide)
