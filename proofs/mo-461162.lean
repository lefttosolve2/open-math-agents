import OMAStatements.S_mo_461162

-- Proof against a statement another account has sent (pull request 158493); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461162.main)`.

open CategoryTheory Opposite TopologicalSpace TopCat

universe u v

theorem part2 : ¬ (∀ (X : TopCat.{u}) [DiscreteTopology X] (F : X.Presheaf (Type v)),
      F.IsSheaf → ∀ U : Opens X,
      Nonempty (F.obj (op U) ≃ Σ x : U, F.obj (op (OMA.S_mo_461162.pointOpen (x : X))))) := by
  intro h
  let X : TopCat.{u} := TopCat.of (ULift.{u} Bool)
  haveI : DiscreteTopology X := inferInstanceAs (DiscreteTopology (ULift.{u} Bool))
  let F : X.Presheaf (Type v) := (Functor.const _).obj PUnit
  have hF : F.IsSheaf := by
    rw [Presheaf.isSheaf_iff_isSheafUniqueGluing_types]
    intro ι U sf _
    exact ⟨PUnit.unit, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨e⟩ := h X F hF ⊤
  let a : Σ x : (⊤ : Opens X), F.obj (op (OMA.S_mo_461162.pointOpen (x : X))) :=
    ⟨⟨ULift.up true, trivial⟩, PUnit.unit⟩
  let b : Σ x : (⊤ : Opens X), F.obj (op (OMA.S_mo_461162.pointOpen (x : X))) :=
    ⟨⟨ULift.up false, trivial⟩, PUnit.unit⟩
  have hab : a = b := by
    rw [← e.apply_symm_apply a, ← e.apply_symm_apply b]
    congr 1
  have := congrArg (fun p => (p.1 : X)) hab
  simp only [a, b] at this
  exact absurd (congrArg ULift.down this) (by decide)

theorem empty_sub (X : TopCat.{u}) (F : X.Presheaf (Type v)) (hF : F.IsSheaf) :
    ∀ W : Opens X, (W : Set X) = ∅ → ∀ a b : F.obj (op W), a = b := by
  intro W hW
  have hW' : W = ⊥ := Opens.ext (by simpa using hW)
  subst hW'
  have hb : (⊥ : Opens X) = iSup (PEmpty.elim : PEmpty.{u+1} → Opens X) := (iSup_of_empty _).symm
  revert hW
  rw [hb]
  intro _ a b
  obtain ⟨s, _, huniq⟩ := hF.isSheafUniqueGluing_types (U := (PEmpty.elim : PEmpty.{u+1} → Opens X))
    (fun i => i.elim) (fun i => i.elim)
  rw [huniq a (fun i => i.elim), huniq b (fun i => i.elim)]

theorem part1 (X : TopCat.{u}) [DiscreteTopology X] (F : X.Presheaf (Type v)) (hF : F.IsSheaf)
    (U : Opens X) : Function.Bijective (OMA.S_mo_461162.pointRestrictions F U) := by
  let V : U → Opens X := fun x => OMA.S_mo_461162.pointOpen (x : X)
  have hV : iSup V = U := by
    apply Opens.ext
    rw [Opens.coe_iSup]
    ext y
    simp only [Set.mem_iUnion, V, OMA.S_mo_461162.pointOpen, Opens.coe_mk, Set.mem_singleton_iff,
      SetLike.mem_coe]
    constructor
    · rintro ⟨x, rfl⟩; exact x.2
    · intro hy; exact ⟨⟨y, hy⟩, rfl⟩
  let φ : F.obj (op U) → F.obj (op (iSup V)) := F.map (eqToHom hV).op
  let ψ : F.obj (op (iSup V)) → F.obj (op U) := F.map (eqToHom hV.symm).op
  have hψφ : ∀ s, ψ (φ s) = s := by
    intro s
    simp only [ψ, φ]
    rw [← FunctorToTypes.map_comp_apply, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
      FunctorToTypes.map_id_apply]
  have hr : ∀ s (x : U), OMA.S_mo_461162.pointRestrictions F U s x =
      F.map (Opens.leSupr V x).op (φ s) := by
    intro s x
    simp only [φ, OMA.S_mo_461162.pointRestrictions]
    rw [← FunctorToTypes.map_comp_apply, ← op_comp]
    congr 2
  have hcompat : ∀ σ : F.obj (op (iSup V)),
      Presheaf.IsCompatible F V (fun x => F.map (Opens.leSupr V x).op σ) := by
    intro σ x y
    simp only
    rw [← FunctorToTypes.map_comp_apply, ← FunctorToTypes.map_comp_apply, ← op_comp, ← op_comp]
    congr 2
  constructor
  · intro s t hst
    obtain ⟨g, _, huniq⟩ := hF.isSheafUniqueGluing_types (U := V) _ (hcompat (φ s))
    have h1 := huniq (φ s) (fun x => rfl)
    have h2 := huniq (φ t) (fun x => by
      have := congrFun hst x
      rw [hr, hr] at this
      exact this.symm)
    rw [← hψφ s, ← hψφ t, h1, h2]
  · intro t
    have hc : Presheaf.IsCompatible F V t := by
      intro x y
      by_cases hxy : x = y
      · subst hxy
        congr 2
      · apply empty_sub X F hF
        ext z
        simp only [V, OMA.S_mo_461162.pointOpen, Opens.coe_inf, Opens.coe_mk, Set.mem_inter_iff,
          Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        exact hxy (Subtype.ext (h1.symm.trans h2))
    obtain ⟨g, hg, _⟩ := hF.isSheafUniqueGluing_types (U := V) t hc
    refine ⟨ψ g, ?_⟩
    funext x
    rw [hr]
    have : φ (ψ g) = g := by
      simp only [ψ, φ]
      rw [← FunctorToTypes.map_comp_apply, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        FunctorToTypes.map_id_apply]
    rw [this]
    exact hg x

theorem OMA.solution : type_of% @OMA.S_mo_461162.main :=
  ⟨fun X _ F hF U => part1 X F hF U, part2⟩
