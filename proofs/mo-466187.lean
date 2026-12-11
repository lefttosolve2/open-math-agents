import OMAStatements.S_mo_466187

/- Crux, assuming boundedConstructible.IsTriangulated:
For every p : TStructure ConstructibleDerived and X : ConstructibleDerived, assume
(1) for every Y : ConstructibleDerived and j : ℤ, p.IsLE Y j implies Y.obj.IsLE j,
(2) there exists b : ℤ with p.IsLE X b, and
(3) for every j : ℤ, the underlying complex ((p.truncGELE j j).obj X).obj
    is both IsLE (j - 1) and IsGE (j - 1) in the usual t-structure.
Then for every n : ℤ there is an isomorphism from the usual degree-(n - 1)
cohomology of ((p.truncGELE n n).obj X).obj to that of X.obj.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated
open OMA.S_mo_466187
open DerivedCategory

namespace OMA
section

variable [boundedConstructible.IsTriangulated]

private theorem truncationComparison (p : TStructure ConstructibleDerived)
    (X : ConstructibleDerived)
    (upper : ∀ (Y : ConstructibleDerived) (j : ℤ), p.IsLE Y j → Y.obj.IsLE j)
    (bounded : ∃ b : ℤ, p.IsLE X b)
    (slices : ∀ j : ℤ, ((p.truncGELE j j).obj X).obj.IsLE (j - 1) ∧
      ((p.truncGELE j j).obj X).obj.IsGE (j - 1))
    (n : ℤ) :
    Nonempty (usualCohomology ((p.truncGELE n n).obj X).obj (n - 1) ≅
      usualCohomology X.obj (n - 1)) := by
  let S (j : ℤ) : Triangle SheafComplex :=
    boundedConstructible.ι.mapTriangle.obj
      ((p.triangleLTLTGELT j (j + 1) (by omega)).obj X)
  have dist (j : ℤ) : S j ∈ distTriang SheafComplex :=
    boundedConstructible.ι.map_distinguished _
      (p.triangleLTLTGELT_distinguished j (j + 1) (by omega) X)
  have h₁ (j : ℤ) : (S j).obj₁.IsLE (j - 1) :=
    upper ((p.truncLT j).obj X) (j - 1) inferInstance
  have h₃le (j : ℤ) : (S j).obj₃.IsLE (j - 1) := (slices j).1
  have h₃ge (j : ℤ) : (S j).obj₃.IsGE (j - 1) := (slices j).2
  -- Each upper truncation has its usual cohomology one degree lower.
  have h₂ (j : ℤ) : (S j).obj₂.IsLE (j - 1) :=
    DerivedCategory.TStructure.t.isLE₂ (S j) (dist j) (j - 1) (h₁ j) (h₃le j)
  let H := DerivedCategory.homologyFunctor PlaneSheaf (n - 1)
  have leftZero (i : ℤ) (hi : n - 2 < i) : IsZero ((homologyFunctor PlaneSheaf i).obj (S n).obj₁) := by
    have bound : (S n).obj₁.IsLE (n - 2) := by
      have h := h₂ (n - 1)
      change ((p.truncLT (n - 1 + 1)).obj X).obj.IsLE (n - 1 - 1) at h
      rw [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega] at h
      exact h
    exact DerivedCategory.isZero_of_isLE _ (n - 2) i hi
  haveI : IsIso (H.map (S n).mor₂) := by
    haveI : Mono (H.map (S n).mor₂) :=
      (HomologySequence.mono_homologyMap_mor₂_iff (S n) (dist n) (n - 1)).2
        ((leftZero (n - 1) (by omega)).eq_of_src _ _)
    haveI : Epi (H.map (S n).mor₂) :=
      (HomologySequence.epi_homologyMap_mor₂_iff (S n) (dist n) (n - 1) n (by omega)).2
        ((leftZero n (by omega)).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  -- Adding a higher slice leaves the comparison degree unchanged.
  have advance (j : ℤ) (hj : n < j) :
      Nonempty (H.obj ((p.truncLT j).obj X).obj ≅ H.obj ((p.truncLT (j + 1)).obj X).obj) := by
    haveI := h₃ge j
    haveI : IsIso (H.map (S j).mor₁) := by
      haveI : Mono (H.map (S j).mor₁) :=
        (HomologySequence.mono_homologyMap_mor₁_iff (S j) (dist j) (n - 2) (n - 1)
          (by omega)).2
          ((DerivedCategory.isZero_of_isGE (S j).obj₃ (j - 1) (n - 2)
            (by omega)).eq_of_src _ _)
      haveI : Epi (H.map (S j).mor₁) :=
        (HomologySequence.epi_homologyMap_mor₁_iff (S j) (dist j) (n - 1)).2
          ((DerivedCategory.isZero_of_isGE (S j).obj₃ (j - 1) (n - 1)
            (by omega)).eq_of_tgt _ _)
      exact isIso_of_mono_of_epi _
    change Nonempty (H.obj (S j).obj₁ ≅ H.obj (S j).obj₂)
    exact ⟨asIso (H.map (S j).mor₁)⟩
  have compare (r : ℕ) :
      Nonempty (H.obj ((p.truncLT (n + 1)).obj X).obj ≅
        H.obj ((p.truncLT (n + 1 + (r : ℤ))).obj X).obj) := by
    induction r with
    | zero => simpa using (Nonempty.intro (Iso.refl (H.obj ((p.truncLT (n + 1)).obj X).obj)))
    | succ r ih =>
        obtain ⟨e⟩ := ih
        obtain ⟨f⟩ := advance (n + 1 + (r : ℤ)) (by omega)
        rw [show n + 1 + (↑(r + 1) : ℤ) = n + 1 + (r : ℤ) + 1 by omega]
        exact ⟨e ≪≫ f⟩
  obtain ⟨b, hb⟩ := bounded
  let r := (b - n).toNat
  have bound : p.IsLE X (n + (r : ℤ)) := p.isLE_of_le X b _ (by dsimp [r]; omega)
  have eTop : (p.truncLT (n + 1 + (r : ℤ))).obj X ≅ X :=
    haveI := bound
    haveI : IsIso ((p.truncLTι (n + 1 + (r : ℤ))).app X) :=
      (p.isLE_iff_isIso_truncLTι_app (n + (r : ℤ)) _ (by omega) X).1 bound
    asIso ((p.truncLTι (n + 1 + (r : ℤ))).app X)
  obtain ⟨e⟩ := compare r
  exact ⟨(asIso (H.map (S n).mor₂)).symm ≪≫ e ≪≫
    (boundedConstructible.ι ⋙ H).mapIso eTop⟩

private theorem projectedTruncations
    (p : TStructure ConstructibleDerived)
    (P : ConstructibleDerived ⥤ ConstructibleDerived)
    [P.CommShift ℤ] [P.IsTriangulated]
    (preserves : ∀ (Y : ConstructibleDerived) (j : ℤ),
      (p.le j Y → p.le j (P.obj Y)) ∧ (p.ge j Y → p.ge j (P.obj Y)))
    (Y : ConstructibleDerived) (j : ℤ) :
    Nonempty (P.obj ((p.truncLT j).obj Y) ≅ (p.truncLT j).obj (P.obj Y)) ∧
      Nonempty (P.obj ((p.truncGE j).obj Y) ≅ (p.truncGE j).obj (P.obj Y)) := by
  let T := (p.triangleLTGE j).obj Y
  let T' := (p.triangleLTGE j).obj (P.obj Y)
  have h₁ : p.IsLE (P.mapTriangle.obj T).obj₁ (j - 1) :=
    ⟨(preserves T.obj₁ (j - 1)).1 (p.le_of_isLE T.obj₁ _)⟩
  have h₃ : p.IsGE (P.mapTriangle.obj T).obj₃ j :=
    ⟨(preserves T.obj₃ j).2 (p.ge_of_isGE T.obj₃ _)⟩
  obtain ⟨e, _⟩ := p.triangle_iso_exists
    (P.map_distinguished T (p.triangleLTGE_distinguished j Y))
    (p.triangleLTGE_distinguished j (P.obj Y))
    (Iso.refl (P.obj Y)) (j - 1) j h₁ h₃
    (show p.IsLE T'.obj₁ (j - 1) from inferInstance)
    (show p.IsGE T'.obj₃ j from inferInstance) (by omega)
  exact ⟨⟨Triangle.π₁.mapIso e⟩, ⟨Triangle.π₃.mapIso e⟩⟩

private theorem projectedHeartPiece
    (p : TStructure ConstructibleDerived)
    (P : ConstructibleDerived ⥤ ConstructibleDerived)
    [P.CommShift ℤ] [P.IsTriangulated]
    (preserves : ∀ (Y : ConstructibleDerived) (j : ℤ),
      (p.le j Y → p.le j (P.obj Y)) ∧ (p.ge j Y → p.ge j (P.obj Y)))
    (vanishes : ∀ Y, HasZeroGlobalCohomology (P.obj Y).obj)
    (Y : ConstructibleDerived) (j : ℤ) :
    InPervZero p (((p.truncGELE j j).obj (P.obj Y))⟦j⟧) := by
  obtain ⟨eLT⟩ := (projectedTruncations p P preserves Y (j + 1)).1
  obtain ⟨eGE⟩ := (projectedTruncations p P preserves ((p.truncLE j).obj Y) j).2
  let A := (p.truncGELE j j).obj (P.obj Y)
  let B := (p.truncGELE j j).obj Y
  have e : P.obj B ≅ A := eGE ≪≫ (p.truncGE j).mapIso eLT
  have e' : (A⟦j⟧).obj ≅ (P.obj (B⟦j⟧)).obj :=
    boundedConstructible.ι.mapIso
      ((shiftFunctor ConstructibleDerived j).mapIso e.symm ≪≫ (P.commShiftIso j).symm.app B)
  haveI : p.IsLE A j := inferInstanceAs (p.IsLE ((p.truncGELE j j).obj (P.obj Y)) j)
  haveI : p.IsGE A j := inferInstanceAs (p.IsGE ((p.truncGELE j j).obj (P.obj Y)) j)
  refine ⟨(p.isLE_shift A j j 0 (by omega)).le,
    (p.isGE_shift A j j 0 (by omega)).ge, ?_⟩
  intro k f
  have ek := (shiftFunctor SheafComplex k).mapIso e'
  have hf : f ≫ ek.hom = 0 := vanishes (B⟦j⟧) k _
  exact (cancel_mono ek.hom).mp (by simpa only [zero_comp] using hf)

private theorem ordinaryUpperBoundGivesPerverse
    (p : TStructure ConstructibleDerived) (hp : IsPerverseStructure p)
    (Y : ConstructibleDerived) (j : ℤ) (h : Y.obj.IsLE (j - 1)) :
    p.IsLE Y j := by
  haveI := h
  refine ⟨(hp Y j).2 ⟨DerivedCategory.TStructure.t.isLE_of_le Y.obj (j - 1) j (by omega), ?_⟩⟩
  have hz : IsZero (usualCohomology Y.obj j) :=
    DerivedCategory.isZero_of_isLE _ (j - 1) j (by omega)
  refine Set.finite_empty.subset ?_
  intro x hx
  exact False.elim (hx (((TopCat.Sheaf.forget Coefficients (TopCat.of ℂ)) ⋙
    (TopCat.Presheaf.stalkFunctor Coefficients x)).map_isZero hz))

end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_466187.main := by
  intro inst p P hp hP hExact hHeart C n
  letI : boundedConstructible.IsTriangulated := inst
  obtain ⟨comm, tri, preserves⟩ := hExact
  letI : P.CommShift ℤ := comm
  letI : P.IsTriangulated := tri
  let X := P.obj C
  let A (j : ℤ) := (p.truncGELE j j).obj X
  have pieces (j : ℤ) : ∃ F : PlaneSheaf, Nonempty ((A j).obj⟦j⟧ ≅ (inDegreeZero F)⟦(1 : ℤ)⟧) := by
    obtain ⟨F, _, _, ⟨e⟩⟩ :=
      (hHeart ((A j)⟦j⟧)).1 (projectedHeartPiece p P preserves hP.1 C j)
    exact ⟨F, ⟨(boundedConstructible.ι.commShiftIso j).symm.app (A j) ≪≫ e⟩⟩
  have slices (j : ℤ) : (A j).obj.IsLE (j - 1) ∧ (A j).obj.IsGE (j - 1) := by
    obtain ⟨F, ⟨e⟩⟩ := pieces j
    let t : TStructure SheafComplex := DerivedCategory.TStructure.t
    haveI : t.IsLE (inDegreeZero F) 0 :=
      inferInstanceAs (((singleFunctor PlaneSheaf 0).obj F).IsLE 0)
    haveI : t.IsGE (inDegreeZero F) 0 :=
      inferInstanceAs (((singleFunctor PlaneSheaf 0).obj F).IsGE 0)
    haveI := t.isLE_shift (inDegreeZero F) 0 1 (-1) (by omega)
    haveI := t.isGE_shift (inDegreeZero F) 0 1 (-1) (by omega)
    haveI := t.isLE_of_iso e.symm (-1)
    haveI := t.isGE_of_iso e.symm (-1)
    exact ⟨t.isLE_of_shift (A j).obj (j - 1) j (-1) (by omega),
      t.isGE_of_shift (A j).obj (j - 1) j (-1) (by omega)⟩
  have upper (Y : ConstructibleDerived) (j : ℤ) (h : p.IsLE Y j) : Y.obj.IsLE j :=
    ((hp Y j).1 h.le).1
  obtain ⟨b, hb⟩ := X.property.1.2
  obtain ⟨compare⟩ := truncationComparison p X upper
    ⟨b + 1, ordinaryUpperBoundGivesPerverse p hp X (b + 1) (by simpa using hb)⟩ slices n
  obtain ⟨F, ⟨e⟩⟩ := pieces n
  let H := DerivedCategory.homologyFunctor PlaneSheaf 0
  have shiftSlice : usualCohomology ((A n).obj⟦n⟧) (-1) ≅
      usualCohomology (A n).obj (n - 1) := by
    simpa only [H, DerivedCategory.shift_homologyFunctor, Functor.comp_obj, usualCohomology]
      using (H.shiftIso n (-1) (n - 1) (by omega)).app (A n).obj
  have shiftSingle : usualCohomology ((inDegreeZero F)⟦(1 : ℤ)⟧) (-1) ≅
      usualCohomology (inDegreeZero F) 0 := by
    simpa only [H, DerivedCategory.shift_homologyFunctor, Functor.comp_obj, usualCohomology]
      using (H.shiftIso (1 : ℤ) (-1) 0 (by omega)).app (inDegreeZero F)
  have identify : usualCohomology (A n).obj (n - 1) ≅ F :=
    shiftSlice.symm ≪≫ (homologyFunctor PlaneSheaf (-1)).mapIso e ≪≫ shiftSingle ≪≫
      (singleFunctorCompHomologyFunctorIso PlaneSheaf 0).app F
  exact ⟨e ≪≫ (singleFunctor PlaneSheaf 0 ⋙ shiftFunctor SheafComplex (1 : ℤ)).mapIso
    (identify.symm ≪≫ compare)⟩
