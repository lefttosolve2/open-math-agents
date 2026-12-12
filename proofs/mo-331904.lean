import OMAStatements.S_mo_331904

open CategoryTheory CategoryTheory.Limits OMA.S_mo_331904
universe u v w

variable {C : Type v} [Category.{u} C] [Preadditive C]
  {D : Type w} [Category.{u} D] (F : C ⥤ D) [F.Faithful]

/-- Each subset determines a distinct map from a copower of a nonzero object.
Transport along a representative puts all these maps in the indexing type. -/
private theorem obstruction {I : Type u} (r : I → D)
    (cover : ∀ X : C, ∃ i, Nonempty (r i ≅ F.obj X))
    (hc : HasCoproducts.{u} C) (X : C) : IsZero X := by
  classical
  rw [IsZero.iff_id_eq_zero]
  by_contra hn
  let J := Σ i, (r i ⟶ F.obj X)
  let A : J → C := fun _ => X
  let : HasCoproduct A := hc J |>.has_colimit _
  obtain ⟨i, ⟨e⟩⟩ := cover (∐ A)
  let p (S : Set J) (j : J) : A j ⟶ X := if j ∈ S then 𝟙 X else 0
  let code (S : Set J) : J := ⟨i, e.hom ≫ F.map (Limits.Sigma.desc (p S))⟩
  apply Function.cantor_injective code
  intro S T h
  have he : e.hom ≫ F.map (Limits.Sigma.desc (p S)) =
      e.hom ≫ F.map (Limits.Sigma.desc (p T)) := eq_of_heq (Sigma.mk.inj h).2
  have hd := F.map_injective ((cancel_epi e.hom).mp he)
  ext j
  have hj : p S j = p T j := by
    rw [← Limits.Sigma.ι_desc (p S) j, hd, Limits.Sigma.ι_desc]
  by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;> simp_all only [p,
    if_true, if_false, iff_self, eq_comm (a := (0 : X ⟶ X))]

private theorem classify {I : Type u} (r : I → D)
    (cover : ∀ X : C, ∃ i, Nonempty (r i ≅ F.obj X)) : Classification C := by
  constructor
  · constructor
    · intro hc
      let A : PEmpty.{u+1} → C := PEmpty.elim
      let : HasCoproduct A := (hc _).has_colimit _
      exact ⟨⟨∐ A⟩, obstruction F r cover hc⟩
    · rintro ⟨⟨X⟩, hz⟩ J
      constructor
      intro K
      let s : Cocone K :=
        { pt := X
          ι :=
            { app := fun _ => 0
              naturality := fun i _ _ => (hz (K.obj i)).eq_of_src _ _ } }
      let hs : IsColimit s :=
        { desc := fun _ => 0
          fac := fun _ j => (hz (K.obj j)).eq_of_src _ _
          uniq := fun _ _ _ => (hz X).eq_of_src _ _ }
      exact ⟨⟨⟨s, hs⟩⟩⟩
  · intro hc
    have hz := obstruction F r cover hc
    constructor
    · intro X I A s _
      exact ⟨fun _ _ _ => DFinsupp.ext fun _ => (hz X).eq_of_src _ _,
        fun _ => ⟨0, (hz X).eq_of_src _ _⟩⟩
    · intro G P _ closed
      apply Set.eq_univ_of_forall
      intro X
      let A : PEmpty.{u+1} → C := PEmpty.elim
      let s : Cofan A := Cofan.mk X (fun _ => 0)
      exact closed _ A s (Cofan.IsColimit.mk s (fun _ => 0)
        (fun _ j => PEmpty.elim j) (fun _ _ _ => (hz X).eq_of_src _ _))
        (fun j => PEmpty.elim j)

theorem OMA.solution : type_of% @OMA.S_mo_331904.main := by
  intro C _ _ D _ F _
  constructor
  · exact fun _ r cover => classify F r cover
  · intro R _ Q cover
    let I := Σ n : ℕ, Submodule R (Fin n → R)
    let r : I → D := fun i => Q.obj (ModuleCat.of R ((Fin i.1 → R) ⧸ i.2))
    apply classify F r
    intro X
    obtain ⟨M, hf, ⟨e⟩⟩ := cover X
    obtain ⟨n, S, ⟨a⟩⟩ := Module.Finite.exists_fin_quot_equiv R M
    exact ⟨⟨n, S⟩, ⟨Q.mapIso a.toModuleIso ≪≫ e⟩⟩
