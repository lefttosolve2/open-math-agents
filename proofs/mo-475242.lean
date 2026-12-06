import OMAStatements.S_mo_475242

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_475242

namespace OMA.P_mo_475242

private abbrev SmallGroups := countableGroups.FullSubcategory
private abbrev IntegerModules := ModuleCat.{0} ℤ

instance : countableGroups.ContainsZero where
  exists_zero := by
    exact ⟨ModuleCat.of ℤ PUnit, ModuleCat.isZero_of_iff_subsingleton.mpr inferInstance,
      show Countable PUnit from inferInstance⟩

instance : countableGroups.IsClosedUnderSubobjects where
  prop_of_mono {X Y} f hf h := by
    haveI : Countable Y := h
    exact ((ModuleCat.mono_iff_injective f).mp hf).countable

instance : countableGroups.IsClosedUnderQuotients where
  prop_of_epi {X Y} f hf h := by
    haveI : Countable X := h
    exact ((ModuleCat.epi_iff_surjective f).mp hf).countable

instance (J : Type) [Finite J] : countableGroups.IsClosedUnderLimitsOfShape (Discrete J) where
  limitsOfShape_le := by
    rintro Y ⟨d⟩
    let F := d.diag ⋙ forget IntegerModules
    haveI (j : Discrete J) : Countable (F.obj j) := d.prop_diag_obj j
    haveI : Countable F.sections := inferInstance
    exact (Types.isLimitEquivSections (isLimitOfPreserves (forget IntegerModules) d.isLimit)).injective.countable

instance : countableGroups.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape _ _ := inferInstance

instance : countableGroups.IsClosedUnderColimitsOfShape ℕ where
  colimitsOfShape_le := by
    rintro Y ⟨d⟩
    let F := d.diag ⋙ forget IntegerModules
    haveI (n : ℕ) : Countable (F.obj n) := d.prop_diag_obj n
    let h := isColimitOfPreserves (forget IntegerModules) d.isColimit
    have hsurj : Function.Surjective (fun t : Σ n : ℕ, F.obj n =>
      ((forget IntegerModules).mapCocone d.cocone).ι.app t.1 t.2) := by
        intro y
        obtain ⟨n, x, hx⟩ := Types.jointly_surjective_of_isColimit h y
        exact ⟨⟨n, x⟩, hx⟩
    exact hsurj.countable

private theorem stageMono {F : ℕ ⥤ SmallGroups} (hF : ∀ ⦃i j⦄ (f : i ⟶ j), Mono (F.map f))
    {c : Cocone F} (hc : IsColimit c) (i : ℕ) : Mono (c.ι.app i) := by
  let G := F ⋙ countableGroups.ι ⋙ forget IntegerModules
  let h := isColimitOfPreserves (countableGroups.ι ⋙ forget IntegerModules) hc
  haveI := countableGroups.preservesMonomorphisms_ι_of_isNormalEpiCategory
  have hmono (j k : ℕ) (f : j ⟶ k) : Function.Injective (G.map f) := by
    haveI := hF f
    exact (ModuleCat.mono_iff_injective (countableGroups.ι.map (F.map f))).mp inferInstance
  have hι : Function.Injective ((countableGroups.ι.map (c.ι.app i)) :
      (F.obj i).obj → c.pt.obj) := by
    intro x y hxy
    obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' h x y).mp hxy
    exact hmono i j f hf
  haveI : Mono (countableGroups.ι.map (c.ι.app i)) :=
    (ModuleCat.mono_iff_injective _).mpr hι
  exact countableGroups.ι.mono_of_mono_map inferInstance

private theorem towerProjections : HasEpimorphicTowerProjections Witness := by
  intro F hF s hs
  have ht := isColimitCoconeUnopOfCone F hs
  have mapsMono ⦃i j : ℕ⦄ (f : i ⟶ j) : Mono (F.unop.map f) := by
    haveI := hF f.op
    change Mono (F.map f.op).unop
    infer_instance
  have hπ : Mono (s.π.app (op (0 : ℕ))).unop := stageMono mapsMono ht 0
  exact (op_epi_iff (s.π.app (op (0 : ℕ))).unop).mpr hπ

private abbrev integerLine : SmallGroups :=
  ⟨ModuleCat.of ℤ ℤ, show Countable ℤ from inferInstance⟩

private theorem noAllProducts : ¬ HasProducts.{0} Witness := by
  classical
  intro h
  letI := h
  let F : Discrete ℝ ⥤ Witness := Discrete.functor (fun _ => op integerLine)
  let P := limit F
  let proj (i : ℝ) : P ⟶ op integerLine := limit.π F (Discrete.mk i)
  let v (i : ℝ) : (unop P).obj := (proj i).unop.hom (1 : ℤ)
  have hv : Function.Injective v := by
    intro i j hij
    by_contra hne
    let s : Cone F := Fan.mk (op integerLine)
      (fun k => if k = i then 𝟙 (op integerLine) else 0)
    let f : op integerLine ⟶ P := limit.lift F s
    have e (k : ℝ) : ((f ≫ proj k).unop).hom (1 : ℤ) =
        (if k = i then (1 : ℤ) else 0) := by
      dsimp only [f, proj]
      rw [limit.lift_π]
      by_cases hk : k = i <;> simp [s, hk, F]
    have eq : ((f ≫ proj i).unop).hom (1 : ℤ) =
        ((f ≫ proj j).unop).hom (1 : ℤ) := by
      exact congrArg (fun z : (unop P).obj => f.unop.hom z) hij
    rw [e i, e j, if_pos rfl, if_neg (Ne.symm hne)] at eq
    exact (show (1 : ℤ) ≠ 0 by decide) eq
  letI : Countable ((unop P).obj) := (unop P).property
  exact not_countable (α := ℝ) hv.countable

end OMA.P_mo_475242

open OMA.P_mo_475242 in
theorem OMA.solution : type_of% @OMA.S_mo_475242.main :=
  ⟨⟨inferInstance⟩, ⟨fun F => hasLimit_of_hasColimit_unop F⟩,
    towerProjections, noAllProducts⟩
