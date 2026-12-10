import OMAStatements.S_mo_502111

open OMA.S_mo_502111

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_502111.main := by
  refine ⟨?_, ?_⟩
  · intro C D _ _ L R adj _ _
    constructor
    · intro hL X
      refine ⟨L.obj X, adj.unit.app X, ?_⟩
      constructor
      intro Z g h hgh
      apply L.map_injective
      apply (adj.homEquiv Z (L.obj X)).injective
      have e : ∀ k : Z ⟶ X, adj.homEquiv Z (L.obj X) (L.map k) = k ≫ adj.unit.app X := by
        intro k
        rw [Adjunction.homEquiv_unit]
        exact adj.unit_naturality k
      rw [e, e, hgh]
    · intro hX
      have hm : ∀ X, Mono (adj.unit.app X) := by
        intro X
        obtain ⟨Y, f, hf⟩ := hX X
        have w := (adj.homEquiv X Y).apply_symm_apply f
        rw [Adjunction.homEquiv_unit] at w
        exact mono_of_mono_fac w
      exact adj.faithful_L_of_mono_unit_app
  · have hiso : IsIso (TopCat.adj₂.{0}.counit) := by
      rw [TopCat.adj₂_counit]
      first
        | exact IsIso.id _
        | exact ⟨⟨𝟙 _, by simp, by simp⟩⟩
    refine ⟨TopCat.trivial, ⟨TopCat.adj₂⟩, inferInstance,
      TopCat.adj₂.fullyFaithfulROfIsIsoCounit.full,
      TopCat.adj₂.fullyFaithfulROfIsIsoCounit.faithful, ?_⟩
    intro hF
    obtain ⟨g, hg⟩ := (forget TopCat.{0}).map_surjective (X := @TopCat.of Bool ⊤)
      (Y := TopCat.of Bool) (TypeCat.ofHom (fun b : Bool => b))
    have key : ∀ b : Bool, g.hom b = b := by
      intro b
      have h1 := congrArg (fun k : Bool ⟶ Bool => k.hom.toFun b) hg
      exact h1
    have hc : @Continuous Bool Bool ⊤ instTopologicalSpaceBool (fun b => g.hom b) :=
      @ContinuousMap.continuous Bool Bool ⊤ instTopologicalSpaceBool g.hom
    have ho : @IsOpen Bool ⊤ ((fun b => g.hom b) ⁻¹' ({true} : Set Bool)) :=
      continuous_def.mp hc _ (isOpen_discrete _)
    rcases (TopologicalSpace.isOpen_top_iff (α := Bool) _).mp ho with h | h
    · have hm : true ∈ (fun b => g.hom b) ⁻¹' ({true} : Set Bool) := by
        rw [Set.mem_preimage, key]
        exact Set.mem_singleton _
      rw [h] at hm
      exact (Set.mem_empty_iff_false _).mp hm
    · have hm : false ∈ (fun b => g.hom b) ⁻¹' ({true} : Set Bool) := by
        rw [h]
        exact Set.mem_univ _
      rw [Set.mem_preimage, key] at hm
      exact Bool.false_ne_true (Set.mem_singleton_iff.mp hm)
