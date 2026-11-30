import OMAStatements.S_mo_486421

/-!
# Proof of `mo-486421`: Base change of a category fibered in groupoids

For any functor `F : Z ⥤ D` and object `Y : D`, the projection functor
`CostructuredArrow.proj F Y : CostructuredArrow F Y ⥤ Z` is a discrete fibration:
every morphism `g : R ⟶ a.left` in `Z` lifts uniquely (and hence strongly Cartesianly) to
`CostructuredArrow.homMk g rfl : CostructuredArrow.mk (F.map g ≫ a.hom) ⟶ a`,
and any morphism in `CostructuredArrow F Y` whose image in `Z` is an isomorphism is
itself an isomorphism.
-/

open CategoryTheory CategoryTheory.Functor

namespace OMA.Mo486421Proof

private lemma costructuredArrow_isStronglyCartesian
    {Z : Type*} [Category Z] {D : Type*} [Category D] (F : Z ⥤ D) (Y : D)
    (a : CostructuredArrow F Y) (R : Z) (g : R ⟶ a.left) :
    let lift : CostructuredArrow.mk (F.map g ≫ a.hom) ⟶ a := CostructuredArrow.homMk g rfl
    haveI : (CostructuredArrow.proj F Y).IsHomLift g lift := by
      change (CostructuredArrow.proj F Y).IsHomLift ((CostructuredArrow.proj F Y).map lift) lift
      exact .map lift
    IsStronglyCartesian (CostructuredArrow.proj F Y) g lift := by
  intro lift
  have : (CostructuredArrow.proj F Y).IsHomLift g lift := by
    change (CostructuredArrow.proj F Y).IsHomLift ((CostructuredArrow.proj F Y).map lift) lift
    exact .map lift
  refine ⟨fun {a'} h φ' hφ' => ?_⟩
  have hleft : φ'.left = h ≫ g := by
    have hfac := IsHomLift.fac (CostructuredArrow.proj F Y) (h ≫ g) φ'
    change h ≫ g = eqToHom rfl ≫ φ'.left ≫ eqToHom rfl at hfac
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hfac
    exact hfac.symm
  have hcomm : F.map h ≫ (F.map g ≫ a.hom) = a'.hom := by
    rw [← Category.assoc, ← F.map_comp, ← hleft]
    exact CostructuredArrow.w φ'
  let ψ : a' ⟶ CostructuredArrow.mk (F.map g ≫ a.hom) :=
    CostructuredArrow.homMk h hcomm
  have hψlift : (CostructuredArrow.proj F Y).IsHomLift h ψ := by
    change (CostructuredArrow.proj F Y).IsHomLift ((CostructuredArrow.proj F Y).map ψ) ψ
    exact .map ψ
  refine ⟨ψ, ⟨hψlift, ?_⟩, ?_⟩
  · ext
    exact hleft.symm
  · rintro χ ⟨hχlift, _⟩
    have hχleft : χ.left = h := by
      have hfac := IsHomLift.fac (CostructuredArrow.proj F Y) h χ
      change h = eqToHom rfl ≫ χ.left ≫ eqToHom rfl at hfac
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hfac
      exact hfac.symm
    ext
    exact hχleft

private lemma costructuredArrow_isFibered
    {Z : Type*} [Category Z] {D : Type*} [Category D] (F : Z ⥤ D) (Y : D) :
    IsFibered (CostructuredArrow.proj F Y) :=
  IsFibered.of_exists_isStronglyCartesian fun a R g =>
    ⟨CostructuredArrow.mk (F.map g ≫ a.hom),
      CostructuredArrow.homMk g rfl,
      costructuredArrow_isStronglyCartesian F Y a R g⟩

private lemma costructuredArrow_reflectsIsomorphisms
    {Z : Type*} [Category Z] {D : Type*} [Category D] (F : Z ⥤ D) (Y : D) :
    (CostructuredArrow.proj F Y).ReflectsIsomorphisms where
  reflects {a b} φ hφ := by
    have : IsIso φ.left := hφ
    refine ⟨⟨CostructuredArrow.homMk (inv φ.left) ?_, ?_, ?_⟩⟩
    · calc F.map (inv φ.left) ≫ a.hom
          = F.map (inv φ.left) ≫ (F.map φ.left ≫ b.hom) := by rw [CostructuredArrow.w φ]
        _ = (F.map (inv φ.left) ≫ F.map φ.left) ≫ b.hom := by rw [Category.assoc]
        _ = F.map (inv φ.left ≫ φ.left) ≫ b.hom := by rw [← F.map_comp]
        _ = b.hom := by simp
    · ext; simp
    · ext; simp

end OMA.Mo486421Proof

theorem OMA.solution : type_of% @OMA.S_mo_486421.main := by
  intro S X X' f Z _ F _ _
  exact ⟨OMA.Mo486421Proof.costructuredArrow_isFibered F (Over.mk f),
    OMA.Mo486421Proof.costructuredArrow_reflectsIsomorphisms F (Over.mk f)⟩
