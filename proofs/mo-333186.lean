import OMAStatements.S_mo_333186

open CategoryTheory AlgebraicGeometry OMA.S_mo_333186
open CategoryTheory.Limits
open scoped ZeroObject
universe v

private theorem bundles (S : Scheme.{v}) :
    vectorBundle (structureSheaf S) ∧ vectorBundle (0 : S.Modules) := by
  constructor
  · intro x
    refine ⟨⊤, trivial, 1, ⟨?_⟩⟩
    let f := (⊤ : S.Opens).ι
    exact ((Scheme.Modules.restrictFunctorIsoPullback f).symm.app _) ≪≫
      Scheme.Modules.restrictUnitIso f ≪≫
      (coproductUniqueIso (fun _ : ULift.{v} (Fin 1) =>
        SheafOfModules.unit (⊤ : S.Opens).toScheme.ringCatSheaf)).symm
  · intro x
    refine ⟨⊤, trivial, 0, ⟨?_⟩⟩
    let f := (⊤ : S.Opens).ι
    letI := (Scheme.Modules.pullbackPushforwardAdjunction f).isLeftAdjoint
    refine (Functor.mapZeroObject (Scheme.Modules.pullback f)) ≪≫ (IsZero.isoZero ?_).symm
    apply (IsZero.iff_id_eq_zero _).mpr
    apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan _)
    intro i
    exact Fin.elim0 i.down

private theorem seqExact (S : Scheme.{v}) :
    (ShortComplex.mk (𝟙 (structureSheaf S)) (0 : _ ⟶ (0 : S.Modules))
      (by simp)).ShortExact := by
  refine ShortComplex.ShortExact.mk ((ShortComplex.exact_iff_epi _ rfl).mpr ?_)
  all_goals dsimp; infer_instance

private theorem doubled {A B : Scheme.{v}} [AlgebraicGeometry.IsReduced A] [CompactSpace A]
    (π : A ⟶ B) [LocallyOfFiniteType π] (U : A.Opens) [IsDominant U.ι] [CompactSpace U.toScheme]
    (x : A) (hx : x ∉ U)
    (H : ∀ (S : Scheme.{v}) (p : S ⟶ B), LocallyOfFiniteType p → CompactSpace S →
      affineComplement (𝟙 (structureSheaf S))) : False := by
  let D := span U.ι U.ι
  let S := colimit D
  let p : S ⟶ B := pushout.desc π π rfl
  let C := Scheme.IsLocallyDirected.openCover D
  have hc : CompactSpace S := by
    refine @Scheme.OpenCover.compactSpace S C ?_ ?_
    · change Finite WalkingSpan
      infer_instance
    · change ∀ i : WalkingSpan, CompactSpace (D.obj i)
      intro i
      rcases i with _ | (_ | _)
      · exact inferInstanceAs (CompactSpace U.toScheme)
      · exact inferInstanceAs (CompactSpace A)
      · exact inferInstanceAs (CompactSpace A)
  have hp : LocallyOfFiniteType p := by
    have loc : IsZariskiLocalAtSource @LocallyOfFiniteType.{v} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.FiniteType)
    refine @IsZariskiLocalAtSource.of_openCover _ loc S B p C ?_
    change ∀ i : WalkingSpan, LocallyOfFiniteType (colimit.ι D i ≫ p)
    intro i
    rcases i with _ | (_ | _)
    · rw [← colimit.w D WalkingSpan.Hom.fst, Category.assoc]
      change LocallyOfFiniteType (U.ι ≫ pushout.inl U.ι U.ι ≫ p)
      unfold p
      rw [pushout.inl_desc]
      infer_instance
    · change LocallyOfFiniteType (pushout.inl U.ι U.ι ≫ p)
      unfold p
      rw [pushout.inl_desc]
      infer_instance
    · change LocallyOfFiniteType (pushout.inr U.ι U.ι ≫ p)
      unfold p
      rw [pushout.inr_desc]
      infer_instance
  obtain ⟨X, r, _, hX, _, h⟩ := H S p hp hc
  obtain ⟨g, ⟨hg, _⟩, _⟩ := h S (𝟙 S) (𝟙 _) (by simp)
  have he : pushout.inl U.ι U.ι ≫ g = pushout.inr U.ι U.ι ≫ g := by
    apply ext_of_isDominant_of_isSeparated (terminal.from X) (Subsingleton.elim _ _) U.ι
    simp only [← Category.assoc, pushout.condition]
  have e : pushout.inl U.ι U.ι = pushout.inr U.ι U.ι := by
    have ee := congrArg (fun z : A ⟶ X => z ≫ r) he
    rw [Category.assoc, Category.assoc, hg, Category.comp_id, Category.comp_id] at ee
    exact ee
  have ex : colimit.ι D WalkingSpan.left x = colimit.ι D WalkingSpan.right x :=
    congrArg (fun f : A ⟶ S => f x) e
  obtain ⟨k, a, b, y, hy, _⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff D).mp ex
  change WidePushoutShape.Hom k (some WalkingPair.left) at a
  change WidePushoutShape.Hom k (some WalkingPair.right) at b
  cases a <;> cases b
  apply hx
  rw [← hy]
  exact y.property

private theorem lineExample (k : Type v) [Field k]
    (H : ∀ (S : Scheme.{v}) (p : S ⟶ Spec (CommRingCat.of k)),
      LocallyOfFiniteType p → CompactSpace S → affineComplement (𝟙 (structureSheaf S))) :
    False := by
  let A := Spec (CommRingCat.of (Polynomial k))
  let π := Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))
  have hp : LocallyOfFiniteType π := by
    refine (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (Q := @RingHom.FiniteType)).mpr ?_
    exact RingHom.finiteType_algebraMap.mpr (by infer_instance)
  let t : Polynomial k := Polynomial.X
  let U : A.Opens := PrimeSpectrum.basicOpen t
  have hc : CompactSpace U.toScheme :=
    isCompact_iff_compactSpace.mp (PrimeSpectrum.isCompact_basicOpen t)
  have hd : IsDominant U.ι := by
    apply Opens.isDominant_ι
    change Dense (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum (Polynomial k)))
    apply (PrimeSpectrum.basicOpen t).isOpen.dense
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    exact Polynomial.X_ne_zero
  let x : PrimeSpectrum (Polynomial k) :=
    ⟨RingHom.ker (Polynomial.evalRingHom (0 : k)), RingHom.ker_isPrime _⟩
  apply doubled π U x _ H
  change ¬ (t ∉ RingHom.ker (Polynomial.evalRingHom (0 : k)))
  simp [RingHom.mem_ker, t]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333186.main) := by
  intro h
  apply lineExample (ULift ℚ)
  intro S p hp hc
  exact h _ S p hp (by infer_instance) _ _ (bundles S).1 (bundles S).2
    (𝟙 _) 0 (by simp) (seqExact S)
