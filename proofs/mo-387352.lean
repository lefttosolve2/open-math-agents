import OMAStatements.S_mo_387352

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_387352

/-- A homomorphism from an injective abelian group to `ℤ` takes values divisible by every
nonzero integer (injective abelian groups are divisible). -/
lemma hom_dvd (I : ModuleCat.{0} ℤ) [Injective I] (φ : I ⟶ ModuleCat.of ℤ ℤ) (x : I) (n : ℕ)
    (hn : n ≠ 0) : ∃ t : ℤ, φ.hom x = (n : ℤ) * t := by
  let f : ModuleCat.of ℤ ℤ ⟶ I := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ I x)
  let g : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom ((n : ℤ) • LinearMap.id)
  have hg : ∀ u : ℤ, g.hom u = (n : ℤ) * u := fun u => rfl
  have hinj : ∀ u v : ℤ, (n : ℤ) * u = (n : ℤ) * v → u = v := by
    intro u v huv
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
    exact mul_left_cancel₀ hn' huv
  have : Mono g := by
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    have hab' : g.hom a = g.hom b := hab
    rw [hg, hg] at hab'
    exact hinj a b hab'
  let h := Injective.factorThru f g
  refine ⟨(h ≫ φ).hom 1, ?_⟩
  have e1 : f.hom 1 = x := LinearMap.toSpanSingleton_apply_one ℤ I x
  have e2 : (g ≫ h).hom 1 = f.hom 1 := by rw [Injective.comp_factorThru]
  have e3 : (h ≫ φ).hom ((n : ℤ) * 1) = (n : ℤ) * (h ≫ φ).hom 1 := by
    have := (h ≫ φ).hom.map_smul (n : ℤ) (1 : ℤ)
    simpa only [smul_eq_mul] using this
  calc φ.hom x = φ.hom (f.hom 1) := by rw [e1]
    _ = φ.hom ((g ≫ h).hom 1) := by rw [e2]
    _ = (h ≫ φ).hom ((n : ℤ) * 1) := rfl
    _ = (n : ℤ) * (h ≫ φ).hom 1 := e3

/-- A homomorphism from an injective abelian group to `ℤ` is zero. -/
lemma hom_eq_zero (I : ModuleCat.{0} ℤ) [Injective I] (φ : I ⟶ ModuleCat.of ℤ ℤ) : φ = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change φ.hom x = 0
  by_contra hne
  obtain ⟨t, ht⟩ := hom_dvd I φ x ((φ.hom x).natAbs + 1) (by omega)
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at ht
    exact hne ht
  have habs := congrArg Int.natAbs ht
  rw [Int.natAbs_mul, Int.natAbs_natCast] at habs
  have hpos : 1 ≤ t.natAbs := Int.natAbs_pos.mpr ht0
  have h4 : (φ.hom x).natAbs + 1 ≤ ((φ.hom x).natAbs + 1) * t.natAbs :=
    calc (φ.hom x).natAbs + 1 = ((φ.hom x).natAbs + 1) * 1 := by ring
      _ ≤ ((φ.hom x).natAbs + 1) * t.natAbs := Nat.mul_le_mul_left _ hpos
  rw [← habs] at h4
  omega

lemma isZero_F (I : ModuleCat.{0} ℤ) [Injective I] :
    IsZero ((preadditiveYoneda.obj (ModuleCat.of ℤ ℤ)).rightOp.obj I) := by
  apply IsZero.op
  have : Subsingleton ((preadditiveYoneda.obj (ModuleCat.of ℤ ℤ)).obj (Opposite.op I)) :=
    ⟨fun a b => (hom_eq_zero I a).trans (hom_eq_zero I b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

lemma rightDerived_isZero (n : ℕ) (X : ModuleCat.{0} ℤ) :
    IsZero (((preadditiveYoneda.obj (ModuleCat.of ℤ ℤ)).rightOp.rightDerived n).obj X) := by
  let I := injectiveResolution X
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj _ n)
  erw [← HomologicalComplex.exactAt_iff_isZero_homology]
  have := I.injective n
  exact ShortComplex.exact_of_isZero_X₂ _ (isZero_F (I.cocomplex.X n))

lemma two_zmod : (2 : ZMod 2) = 0 := rfl

lemma ext_nontrivial :
    Nontrivial (Abelian.Ext.{0} (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ ℤ) 1) := by
  let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
  let g : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) :=
    ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap
  have hf : ∀ x : ℤ, f.hom x = 2 * x := fun x => rfl
  have hg : ∀ x : ℤ, g.hom x = (x : ZMod 2) := fun x => rfl
  have hfg : f ≫ g = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change g.hom (f.hom x) = 0
    rw [hf, hg]
    push_cast
    rw [two_zmod, zero_mul]
  let S := ShortComplex.mk f g hfg
  have hS : S.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.moduleCat_exact_iff]
      intro x₂ hx₂
      have hx : ((x₂ : ℤ) : ZMod 2) = 0 := by
        rw [← hg]
        exact hx₂
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
      obtain ⟨k, hk⟩ := hx
      refine ⟨k, ?_⟩
      change f.hom k = x₂
      rw [hf, hk]
      push_cast
      ring
    · rw [ModuleCat.mono_iff_injective]
      intro a b hab
      have hab' : f.hom a = f.hom b := hab
      rw [hf, hf] at hab'
      have key : ∀ u v : ℤ, 2 * u = 2 * v → u = v := by
        intro u v huv
        omega
      exact key a b hab'
    · rw [ModuleCat.epi_iff_surjective]
      intro y
      obtain ⟨x, hx⟩ : ∃ x : ℤ, (x : ZMod 2) = y := ZMod.intCast_surjective _
      exact ⟨x, by rw [← hx]; rfl⟩
  refine ⟨⟨hS.extClass, 0, ?_⟩⟩
  intro h0
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ S.X₃ hS
    (Abelian.Ext.mk₀ (𝟙 S.X₃)) (zero_add 1) (by rw [h0]; simp)
  obtain ⟨s, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 x₂
  rw [Abelian.Ext.mk₀_comp_mk₀] at hx₂
  have hsg : s ≫ S.g = 𝟙 _ := (Abelian.Ext.mk₀_bijective _ _).1 hx₂
  have hs1 : s.hom 1 = 0 := by
    have h2 : (2 : ℤ) • s.hom 1 = 0 := by
      rw [← LinearMap.map_smul]
      have : (2 : ℤ) • (1 : ZMod 2) = 0 := by
        rw [two_smul]
        rfl
      rw [this, map_zero]
    rw [smul_eq_mul] at h2
    have key : ∀ u : ℤ, 2 * u = 0 → u = 0 := by
      intro u hu
      omega
    exact key _ h2
  have h3 := congrArg (fun φ => φ.hom (1 : ZMod 2)) hsg
  change g.hom (s.hom 1) = (1 : ZMod 2) at h3
  rw [hs1, hg] at h3
  simp at h3

end OMA.P_mo_387352

theorem OMA.solution : type_of% @OMA.S_mo_387352.main :=
  ⟨OMA.P_mo_387352.rightDerived_isZero, OMA.P_mo_387352.ext_nontrivial⟩
