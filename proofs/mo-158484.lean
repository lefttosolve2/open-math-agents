import OMAStatements.S_mo_158484

open CategoryTheory Opposite Limits OMA.S_mo_158484

theorem OMA.solution : type_of% @OMA.S_mo_158484.main := by
  have hT : IsTerminal pointObject :=
    IsTerminal.ofUniqueHom (fun X => eqToHom (Subsingleton.elim _ _))
      (fun _ _ => Subsingleton.elim _ _)
  let F := (constantSheaf pointTopology (Type)).obj ℕ
  let G : Sheaf pointTopology (Type) := ⟨(Functor.const _).obj ℕ, Presheaf.isSheaf_bot _⟩
  let adj := constantSheafAdj pointTopology (Type) hT
  let φ : F ⟶ G := (adj.homEquiv ℕ G).symm (𝟙 ℕ)
  have h1 : adj.unit.app ℕ ≫ ((sheafSections pointTopology (Type)).obj (op pointObject)).map φ
      = 𝟙 ℕ := by
    have := adj.homEquiv_unit ℕ G φ
    rw [← this]; simp [φ]
  refine ⟨F, Sheaf.isConstant_of_iso pointTopology (Iso.refl _), ?_⟩
  intro hfin
  let e := ((GrothendieckTopology.pointBotPresheafFiberIso pointObject (Type)).app F.val)
  have : Finite ((GrothendieckTopology.pointBot pointObject).presheafFiber.obj F.val) := hfin
  have : Finite (F.val.obj (op pointObject)) := Finite.of_equiv _ e.toEquiv
  have hs : Function.Surjective
      (((sheafSections pointTopology (Type)).obj (op pointObject)).map φ) := by
    intro n
    refine ⟨adj.unit.app ℕ n, ?_⟩
    have := ConcreteCategory.congr_hom h1 n
    simpa using this
  have h2 : Finite ℕ := @Finite.of_surjective _ _ this _ hs
  exact not_finite ℕ
