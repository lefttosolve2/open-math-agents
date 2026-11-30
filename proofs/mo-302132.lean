import OMAStatements.S_mo_302132

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

private abbrev Y := Spec (CommRingCat.of ℤ)

private def U : Y.Opens := PrimeSpectrum.basicOpen (2 : ℤ)

private abbrev overlapScheme : Bool → Bool → Scheme
  | false, true | true, false => U.toScheme
  | _, _ => Y

private abbrev inc : (i j : Bool) → overlapScheme i j ⟶ Y
  | false, true => U.ι
  | true, false => U.ι
  | false, false => 𝟙 _
  | true, true => 𝟙 _

private abbrev swap : (i j : Bool) → overlapScheme i j ⟶ overlapScheme j i
  | false, true => 𝟙 _
  | true, false => 𝟙 _
  | false, false => 𝟙 _
  | true, true => 𝟙 _

private def rotate (i j k : Bool) :
    pullback (inc i j) (inc i k) ⟶ pullback (inc j k) (inc j i) := by
  cases i <;> cases j <;> cases k
  all_goals first
    | exact (pullbackSymmetry _ _).hom
    | exact pullback.lift (pullback.fst _ _) (pullback.fst _ _) rfl
    | exact pullback.lift (pullback.fst _ _ ≫ U.ι) (pullback.fst _ _) (by simp [inc])

private theorem rotate_snd (i j k : Bool) :
    rotate i j k ≫ pullback.snd (inc j k) (inc j i) =
      pullback.fst (inc i j) (inc i k) ≫ swap i j := by
  cases i <;> cases j <;> cases k <;>
    simp only [rotate, swap, Category.comp_id, pullbackSymmetry_hom_comp_snd]
  all_goals erw [pullback.lift_snd]

private theorem rotate_over (i j k : Bool) :
    rotate i j k ≫ pullback.fst (inc j k) (inc j i) ≫ inc j k =
      pullback.fst (inc i j) (inc i k) ≫ inc i j := by
  rw [pullback.condition, ← Category.assoc, rotate_snd, Category.assoc]
  congr 1
  cases i <;> cases j <;> simp [swap, inc]

private def D : Scheme.GlueData where
  J := Bool
  U _ := Y
  V ij := overlapScheme ij.1 ij.2
  f := inc
  f_mono i j := by cases i <;> cases j <;> dsimp <;> infer_instance
  f_id i := by cases i <;> dsimp <;> infer_instance
  f_open i j := by cases i <;> cases j <;> dsimp <;> infer_instance
  t := swap
  t_id i := by cases i <;> rfl
  t' := rotate
  t_fac := rotate_snd
  cocycle i j k := by
    have hi : Mono (inc i j) := by cases i <;> cases j <;> infer_instance
    have hm : Mono (pullback.fst (inc i j) (inc i k)) := by
      have hj : Mono (inc i k) := by cases i <;> cases k <;> infer_instance
      infer_instance
    apply (cancel_mono (pullback.fst (inc i j) (inc i k) ≫ inc i j)).mp
    simp only [Category.assoc, rotate_over, Category.id_comp]

private def fold : D.glued ⟶ Y :=
  Multicoequalizer.desc D.toGlueData.diagram _ (fun _ => 𝟙 Y) (by
    rintro ⟨i,j⟩
    cases i <;> cases j <;>
      simp [D, inc, swap, CategoryTheory.GlueData.diagram])

private lemma comp_fold (i : Bool) : D.ι i ≫ fold = 𝟙 Y :=
  Multicoequalizer.π_desc ..

private lemma overlap (y : Y) : D.ι false y = D.ι true y ↔ y ∈ U := by
  refine (D.ι_eq_iff false true y y).trans ?_
  change (∃ x : U, U.ι x = y ∧ (𝟙 U.toScheme ≫ U.ι) x = y) ↔ _
  rw [Category.id_comp]
  change (∃ x : U, (x : Y) = y ∧ (x : Y) = y) ↔ _
  simp

private lemma not_closed_U : ¬ IsClosed (U : Set Y) := by
  let zero : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩
  let two : PrimeSpectrum ℤ := ⟨Ideal.span {2},
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).2 (by norm_num)⟩
  intro hc
  have hz : zero ∈ U := by
    change (2 : ℤ) ∉ (⊥ : Ideal ℤ)
    simp
  have ht : two ∈ U := hc.stableUnderSpecialization
    ((PrimeSpectrum.le_iff_specializes zero two).mp bot_le) hz
  exact ht (Ideal.subset_span (by simp))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302132.main) := by
  intro h
  let C := D.openCover
  letI : Finite C.I₀ := inferInstanceAs (Finite Bool)
  letI (i : C.I₀) : IsAffine (C.X i) := inferInstanceAs (IsAffine Y)
  have hn : IsNoetherian D.glued := (isNoetherian_iff_of_finite_affine_openCover (𝒰 := C)).2
    (fun _ => IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top Y⟩)
  have he : Etale fold := HasRingHomProperty.of_source_openCover (P := @Etale) (Q := RingHom.Etale) C
    (fun i => by
      change RingHom.Etale ((D.ι i ≫ fold).appTop.hom)
      rw [comp_fold (show Bool from i)]
      change RingHom.Etale (RingHom.id Γ(Y, ⊤))
      exact RingHom.Etale.containsIdentities (Γ(Y, ⊤)))
  letI : D.glued.IsQuasiAffine := h _ _ fold hn inferInstance inferInstance he
  have hSep : D.glued.IsSeparated := inferInstance
  let e := equalizer.ι (D.ι false) (D.ι true)
  have hE : IsClosedImmersion e := by
    exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (isPullback_equalizer_prod (D.ι false) (D.ι true)).flip
      (Scheme.isSeparated_iff_isClosedImmersion_prod_lift.mp hSep)
  have hClosed : IsClosed (Set.range e) := hE.isClosedEmbedding.isClosed_range
  apply not_closed_U
  suffices (U : Set Y) = Set.range e by rwa [this]
  apply Set.ext
  intro y
  constructor
  · intro hy
    have hι : U.ι ≫ D.ι false = U.ι ≫ D.ι true := by
      have hGlue := (D.glue_condition false true).symm
      change U.ι ≫ D.ι false = (𝟙 U.toScheme) ≫ U.ι ≫ D.ι true at hGlue
      rw [Category.id_comp] at hGlue
      exact hGlue
    let g := equalizer.lift U.ι hι
    refine ⟨g ⟨y, hy⟩, ?_⟩
    change (g ≫ e) ⟨y, hy⟩ = y
    rw [show g ≫ e = U.ι from equalizer.lift_ι _ _]
    rfl
  · rintro ⟨x, rfl⟩
    apply (overlap _).mp
    have hh := congrArg (fun f : equalizer (D.ι false) (D.ι true) ⟶ D.glued => f x)
      (equalizer.condition (D.ι false) (D.ι true))
    exact hh
