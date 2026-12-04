import OMAStatements.S_mo_510734

-- Problem: mo-510734
-- Credit: @akeybl (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_510734.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C D _ _ F
    refine ⟨?_, ?_⟩
    · rintro ⟨hfull, hfaith⟩ X c
      infer_instance
    · intro h
      constructor
      intro c c' f g hfg
      have hinj := (CategoryTheory.mono_iff_injective _).mp (h (coyoneda.obj (Opposite.op c)) c')
      apply hinj
      have nf := CategoryTheory.types_congr_hom
        ((F.lanUnit.app (coyoneda.obj (Opposite.op c))).naturality f) (𝟙 c)
      have ng := CategoryTheory.types_congr_hom
        ((F.lanUnit.app (coyoneda.obj (Opposite.op c))).naturality g) (𝟙 c)
      simp at nf ng
      rw [nf, ng, hfg]
  · refine ⟨Discrete PUnit, SingleObj ℤˣ, inferInstance, inferInstance,
      (Functor.const (Discrete PUnit)).obj (SingleObj.star ℤˣ), ?_, ?_⟩
    · intro X c
      let G : SingleObj ℤˣ ⥤ Discrete PUnit := (Functor.const _).obj ⟨PUnit.unit⟩
      let e : 𝟭 (Discrete PUnit) ≅
          (Functor.const (Discrete PUnit)).obj (SingleObj.star ℤˣ) ⋙ G := Functor.punitExt _ _
      let β : X ⟶ (Functor.const (Discrete PUnit)).obj (SingleObj.star ℤˣ) ⋙ (G ⋙ X) :=
        Functor.whiskerRight e.hom X
      have hfac := (((Functor.const (Discrete PUnit)).obj (SingleObj.star ℤˣ)).lan.obj
        X).descOfIsLeftKanExtension_fac_app
        (((Functor.const (Discrete PUnit)).obj (SingleObj.star ℤˣ)).lanUnit.app X) (G ⋙ X) β c
      have : Mono (β.app c) := by
        show Mono (X.map (e.hom.app c))
        infer_instance
      exact mono_of_mono_fac hfac
    · intro hfull
      obtain ⟨φ, hφ⟩ := hfull.map_surjective (X := ⟨PUnit.unit⟩) (Y := ⟨PUnit.unit⟩) (-1 : ℤˣ)
      have h1 : (1 : ℤˣ) = -1 := hφ
      exact absurd h1 (by decide)
  · refine ⟨WalkingParallelPair, SingleObj ℤˣ, inferInstance, inferInstance,
      parallelPair (X := SingleObj.star ℤˣ) (Y := SingleObj.star ℤˣ) (1 : ℤˣ) (-1 : ℤˣ), ?_, ?_⟩
    · constructor
      rintro _ _ ⟨⟩ ⟨⟩ h
      · rfl
      · have h1 : (1 : ℤˣ) = -1 := h
        exact absurd h1 (by decide)
      · have h1 : (-1 : ℤˣ) = 1 := h
        exact absurd h1 (by decide)
      · rfl
      · rfl
    · intro h
      let F : WalkingParallelPair ⥤ SingleObj ℤˣ :=
        parallelPair (X := SingleObj.star ℤˣ) (Y := SingleObj.star ℤˣ) (1 : ℤˣ) (-1 : ℤˣ)
      let X : WalkingParallelPair ⥤ Type :=
        parallelPair (X := Bool) (Y := Bool) (TypeCat.ofHom id) (TypeCat.ofHom (fun _ => true))
      have hinj := (CategoryTheory.mono_iff_injective _).mp (h X WalkingParallelPair.one)
      let σ : SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ := F.map WalkingParallelPairHom.right
      have e1 : (F.lan.obj X).map (F.map WalkingParallelPairHom.left) = 𝟙 _ :=
        (F.lan.obj X).map_id _
      have hσσ : σ ≫ σ = 𝟙 (SingleObj.star ℤˣ) := by
        show ((-1 : ℤˣ) * (-1 : ℤˣ)) = 1
        decide
      have e2 : (F.lan.obj X).map σ ≫ (F.lan.obj X).map σ = 𝟙 _ := by
        rw [← Functor.map_comp, hσσ]
        exact (F.lan.obj X).map_id _
      have nl : ∀ x : Bool, (F.lanUnit.app X).app WalkingParallelPair.one x =
          (F.lanUnit.app X).app WalkingParallelPair.zero x := by
        intro x
        have t := CategoryTheory.types_congr_hom
          ((F.lanUnit.app X).naturality WalkingParallelPairHom.left) x
        have t' : (F.lanUnit.app X).app WalkingParallelPair.one x =
            ((F.lan.obj X).map (F.map WalkingParallelPairHom.left))
              ((F.lanUnit.app X).app WalkingParallelPair.zero x) := t
        rw [e1] at t'
        exact t'
      have nr : ∀ x : Bool, (F.lanUnit.app X).app WalkingParallelPair.one true =
          ((F.lan.obj X).map σ) ((F.lanUnit.app X).app WalkingParallelPair.one x) := by
        intro x
        have t := CategoryTheory.types_congr_hom
          ((F.lanUnit.app X).naturality WalkingParallelPairHom.right) x
        have t' : (F.lanUnit.app X).app WalkingParallelPair.one true =
            ((F.lan.obj X).map σ) ((F.lanUnit.app X).app WalkingParallelPair.zero x) := t
        rw [nl x]
        exact t'
      have key : ∀ y, ((F.lan.obj X).map σ) (((F.lan.obj X).map σ) y) = y := fun y =>
        CategoryTheory.types_congr_hom e2 y
      have h1 : (F.lanUnit.app X).app WalkingParallelPair.one true =
          (F.lanUnit.app X).app WalkingParallelPair.one false := by
        rw [← key ((F.lanUnit.app X).app WalkingParallelPair.one true),
          ← key ((F.lanUnit.app X).app WalkingParallelPair.one false), ← nr true, ← nr false]
      exact Bool.noConfusion (hinj h1)
