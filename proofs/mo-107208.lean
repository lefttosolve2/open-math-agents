import OMAStatements.S_mo_107208

namespace OMA.S_mo_107208_Proof

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open ComplexShape DerivedCategory
open scoped Classical

private lemma stupidTrunc_d_eq {C : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsRelIff]
    {k₁ k₂ : ι} {j₁ j₂ : ι'} (h₁ : e.f k₁ = j₁) (h₂ : e.f k₂ = j₂) :
    (K.stupidTrunc e).d j₁ j₂ =
      (K.stupidTruncXIso e h₁).hom ≫ K.d j₁ j₂ ≫ (K.stupidTruncXIso e h₂).inv := by
  subst h₁
  subst h₂
  change ((K.restriction e).extend e).d (e.f k₁) (e.f k₂) = _
  rw [HomologicalComplex.extend_d_eq (K.restriction e) e rfl rfl,
    HomologicalComplex.restriction_d_eq K e rfl rfl]
  dsimp [HomologicalComplex.stupidTruncXIso, HomologicalComplex.restrictionXIso,
    Iso.trans, eqToIso]
  simp
  rfl

private noncomputable def stupidTruncTailι {A : Type*} [Category A] [HasZeroMorphisms A]
    [HasZeroObject A] (X : CochainComplex A ℤ) (q : ℕ) :
    X.stupidTrunc (embeddingUpIntGE (q : ℤ)) ⟶ X :=
  let tail := embeddingUpIntGE (q : ℤ)
  { f := fun j =>
      if h : ∃ k : ℕ, tail.f k = j then (X.stupidTruncXIso tail h.choose_spec).hom else 0
    comm' := fun j₁ j₂ hrel => by
      have hj12 : j₁ + 1 = j₂ := hrel
      by_cases hj₁ : (q : ℤ) ≤ j₁
      · have hk₁ : ∃ k : ℕ, tail.f k = j₁ :=
          ⟨(j₁ - q).toNat, by rw [embeddingUpIntGE_f]; omega⟩
        have hk₂ : ∃ k : ℕ, tail.f k = j₂ :=
          ⟨(j₂ - q).toNat, by rw [embeddingUpIntGE_f]; omega⟩
        rw [dif_pos hk₁, dif_pos hk₂,
          stupidTrunc_d_eq X tail hk₁.choose_spec hk₂.choose_spec]
        simp
      · have hnot : ∀ k : ℕ, tail.f k ≠ j₁ :=
          (notMem_range_embeddingUpIntGE_iff (q : ℤ) j₁).mpr (lt_of_not_ge hj₁)
        exact (HomologicalComplex.isZero_stupidTrunc_X X tail j₁ hnot).eq_of_src _ _ }

private lemma stupidTruncTailι_f {A : Type*} [Category A] [HasZeroMorphisms A] [HasZeroObject A]
    (X : CochainComplex A ℤ) (q : ℕ) (k : ℕ) (j : ℤ)
    (h : (embeddingUpIntGE (q : ℤ)).f k = j) :
    (stupidTruncTailι X q).f j = (X.stupidTruncXIso (embeddingUpIntGE (q : ℤ)) h).hom := by
  dsimp only [stupidTruncTailι]
  have hex : ∃ k' : ℕ, (embeddingUpIntGE (q : ℤ)).f k' = j := ⟨k, h⟩
  rw [dif_pos hex]
  have hk : hex.choose = k := by
    have h1 := hex.choose_spec
    rw [embeddingUpIntGE_f] at h1 h
    omega
  subst hk
  rfl

private noncomputable def stupidTruncHeadπ {A : Type*} [Category A] [HasZeroMorphisms A]
    [HasZeroObject A] (X : CochainComplex A ℤ) (q : ℕ) :
    X ⟶ X.stupidTrunc (embeddingUpIntLE ((q : ℤ) - 1)) :=
  let head := embeddingUpIntLE ((q : ℤ) - 1)
  { f := fun j =>
      if h : ∃ k : ℕ, head.f k = j then (X.stupidTruncXIso head h.choose_spec).inv else 0
    comm' := fun j₁ j₂ hrel => by
      have hj12 : j₁ + 1 = j₂ := hrel
      by_cases hj₂ : j₂ ≤ (q : ℤ) - 1
      · have hk₁ : ∃ k : ℕ, head.f k = j₁ :=
          ⟨((q : ℤ) - 1 - j₁).toNat, by rw [embeddingUpIntLE_f]; omega⟩
        have hk₂ : ∃ k : ℕ, head.f k = j₂ :=
          ⟨((q : ℤ) - 1 - j₂).toNat, by rw [embeddingUpIntLE_f]; omega⟩
        rw [dif_pos hk₁, dif_pos hk₂,
          stupidTrunc_d_eq X head hk₁.choose_spec hk₂.choose_spec]
        simp
      · have hnot : ∀ k : ℕ, head.f k ≠ j₂ :=
          (notMem_range_embeddingUpIntLE_iff ((q : ℤ) - 1) j₂).mpr (lt_of_not_ge hj₂)
        exact (HomologicalComplex.isZero_stupidTrunc_X X head j₂ hnot).eq_of_tgt _ _ }

private lemma stupidTruncHeadπ_f {A : Type*} [Category A] [HasZeroMorphisms A] [HasZeroObject A]
    (X : CochainComplex A ℤ) (q : ℕ) (k : ℕ) (j : ℤ)
    (h : (embeddingUpIntLE ((q : ℤ) - 1)).f k = j) :
    (stupidTruncHeadπ X q).f j =
      (X.stupidTruncXIso (embeddingUpIntLE ((q : ℤ) - 1)) h).inv := by
  dsimp only [stupidTruncHeadπ]
  have hex : ∃ k' : ℕ, (embeddingUpIntLE ((q : ℤ) - 1)).f k' = j := ⟨k, h⟩
  rw [dif_pos hex]
  have hk : hex.choose = k := by
    have h1 := hex.choose_spec
    rw [embeddingUpIntLE_f] at h1 h
    omega
  subst hk
  rfl

private noncomputable def stupidTruncShortComplex {A : Type*} [Category A] [Abelian A]
    (X : CochainComplex A ℤ) (q : ℕ) : ShortComplex (CochainComplex A ℤ) :=
  ShortComplex.mk (stupidTruncTailι X q) (stupidTruncHeadπ X q) (by
    ext j
    by_cases hj : (q : ℤ) ≤ j
    · have hnot : ∀ k : ℕ, (embeddingUpIntLE ((q : ℤ) - 1)).f k ≠ j :=
        (notMem_range_embeddingUpIntLE_iff ((q : ℤ) - 1) j).mpr (by omega)
      exact (HomologicalComplex.isZero_stupidTrunc_X X _ j hnot).eq_of_tgt _ _
    · have hnot : ∀ k : ℕ, (embeddingUpIntGE (q : ℤ)).f k ≠ j :=
        (notMem_range_embeddingUpIntGE_iff (q : ℤ) j).mpr (lt_of_not_ge hj)
      exact (HomologicalComplex.isZero_stupidTrunc_X X _ j hnot).eq_of_src _ _)

private lemma stupidTruncShortComplex_shortExact {A : Type*} [Category A] [Abelian A]
    (X : CochainComplex A ℤ) (q : ℕ) : (stupidTruncShortComplex X q).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun j => ?_
  by_cases hj : (q : ℤ) ≤ j
  · have hmem : (embeddingUpIntGE (q : ℤ)).f (j - q).toNat = j := by
      rw [embeddingUpIntGE_f]
      omega
    have hnot : ∀ k : ℕ, (embeddingUpIntLE ((q : ℤ) - 1)).f k ≠ j :=
      (notMem_range_embeddingUpIntLE_iff ((q : ℤ) - 1) j).mpr (by omega)
    have hiso : IsIso ((stupidTruncShortComplex X q).map
        (HomologicalComplex.eval A (up ℤ) j)).f := by
      change IsIso ((stupidTruncTailι X q).f j)
      rw [stupidTruncTailι_f X q _ j hmem]
      infer_instance
    have hzero : IsZero ((stupidTruncShortComplex X q).map
        (HomologicalComplex.eval A (up ℤ) j)).X₃ :=
      HomologicalComplex.isZero_stupidTrunc_X X _ j hnot
    exact (ShortComplex.Splitting.ofIsIsoOfIsZero _ hiso hzero).shortExact
  · have hmem : (embeddingUpIntLE ((q : ℤ) - 1)).f ((q : ℤ) - 1 - j).toNat = j := by
      rw [embeddingUpIntLE_f]
      omega
    have hnot : ∀ k : ℕ, (embeddingUpIntGE (q : ℤ)).f k ≠ j :=
      (notMem_range_embeddingUpIntGE_iff (q : ℤ) j).mpr (lt_of_not_ge hj)
    have hzero : IsZero ((stupidTruncShortComplex X q).map
        (HomologicalComplex.eval A (up ℤ) j)).X₁ :=
      HomologicalComplex.isZero_stupidTrunc_X X _ j hnot
    have hiso : IsIso ((stupidTruncShortComplex X q).map
        (HomologicalComplex.eval A (up ℤ) j)).g := by
      change IsIso ((stupidTruncHeadπ X q).f j)
      rw [stupidTruncHeadπ_f X q _ j hmem]
      infer_instance
    exact (ShortComplex.Splitting.ofIsZeroOfIsIso _ hzero hiso).shortExact

end OMA.S_mo_107208_Proof

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open ComplexShape DerivedCategory

/-- Proof of `OMA.S_mo_107208.main`: the tail `embeddingUpIntGE q` and head
`embeddingUpIntLE (q - 1)` assemble with `X` into a degreewise-split short exact
sequence of cochain complexes, whose distinguished triangle `triangleOfSES hS` in
`DerivedCategory A` maps under the triangulated functor `RF` to a distinguished
triangle in `DerivedCategory B`. -/
theorem OMA.solution : type_of% @OMA.S_mo_107208.main := by
  intro A B _ _ _ _ _ _ F _ _ RF _ _ α _ X _ q tail head
  let S := OMA.S_mo_107208_Proof.stupidTruncShortComplex X q
  have hS : S.ShortExact := OMA.S_mo_107208_Proof.stupidTruncShortComplex_shortExact X q
  let T₀ : Triangle (DerivedCategory A) := triangleOfSES hS
  have hT₀ : T₀ ∈ distTriang (DerivedCategory A) := triangleOfSES_distinguished hS
  have hT₁ : RF.mapTriangle.obj T₀ ∈ distTriang (DerivedCategory B) :=
    RF.map_distinguished T₀ hT₀
  refine ⟨S.f, S.g, ?_, ?_, ?_⟩
  · intro k j hk
    exact OMA.S_mo_107208_Proof.stupidTruncTailι_f X q k j hk
  · intro k j hk
    exact OMA.S_mo_107208_Proof.stupidTruncHeadπ_f X q k j hk
  · let δ : RF.obj (Q.obj (X.stupidTrunc head)) ⟶
        (RF.obj (Q.obj (X.stupidTrunc tail)))⟦(1 : ℤ)⟧ :=
      (RF.mapTriangle.obj T₀).mor₃
    refine ⟨δ, ?_⟩
    have hiso : Triangle.mk (RF.map (Q.map S.f)) (RF.map (Q.map S.g)) δ ≅
        RF.mapTriangle.obj T₀ := by
      refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
      · exact (Category.comp_id _).trans
          ((congrArg RF.map (triangleOfSES_mor₁ hS)).symm.trans (Category.id_comp _).symm)
      · exact (Category.comp_id _).trans
          ((congrArg RF.map (triangleOfSES_mor₂ hS)).symm.trans (Category.id_comp _).symm)
      · change δ ≫ (shiftFunctor (DerivedCategory B) 1).map (𝟙 _) = 𝟙 _ ≫ δ
        simp
    exact Pretriangulated.isomorphic_distinguished _ hT₁ _ hiso
