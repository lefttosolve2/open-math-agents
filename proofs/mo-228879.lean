import OMAStatements.S_mo_228879

open CategoryTheory LinearMap
open Module (Dual)

namespace OMA.S_mo_228879

universe u

variable {R A B C : Type u} [CommRing R]
  [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

def asShortComplex (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : g.comp f = 0) :
    ShortComplex (ModuleCat R) :=
  ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
    rw [← ModuleCat.ofHom_comp, h, ModuleCat.ofHom_zero])

noncomputable def middleCanonical (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : g.comp f = 0) :
    (asShortComplex f g h).homology ≅ ModuleCat.of R (Middle f g h) :=
  (asShortComplex f g h).moduleCatHomologyIso

noncomputable def cokernelCanonical (g : B →ₗ[R] C) :
    Limits.cokernel (ModuleCat.ofHom g) ≅ ModuleCat.of R (C ⧸ range g) :=
  ModuleCat.cokernelIsoRangeQuotient (ModuleCat.ofHom g)

noncomputable def kernelCanonical (f : A →ₗ[R] B) :
    Limits.kernel (ModuleCat.ofHom f) ≅ ModuleCat.of R (ker f) :=
  ModuleCat.kernelIsoKer (ModuleCat.ofHom f)

theorem dual_zero (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : g.comp f = 0) :
    f.dualMap.comp g.dualMap = 0 := by
  ext φ x
  change φ (g (f x)) = 0
  rw [show g (f x) = 0 from LinearMap.congr_fun h x, map_zero]

private theorem dualRestrict_surjective_of_projective
    {M : Type u} [AddCommGroup M] [Module R M]
    (p : Submodule R M) [Module.Projective R (M ⧸ p)] :
    Function.Surjective p.dualRestrict := by
  obtain ⟨s, hs⟩ := p.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr p.mkQ_surjective)
  let projection : M →ₗ[R] p :=
    (LinearMap.id - s.comp p.mkQ).codRestrict p fun x => by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change p.mkQ (x - s (p.mkQ x)) = 0
      rw [map_sub, show p.mkQ (s (p.mkQ x)) = p.mkQ x from LinearMap.congr_fun hs _, sub_self]
  intro φ
  refine ⟨φ.comp projection, ?_⟩
  ext x
  change φ (projection x) = φ x
  congr 1
  apply Subtype.ext
  change (x : M) - s (p.mkQ x) = x
  rw [show p.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero p).mpr x.property, map_zero, sub_zero]

private noncomputable def endDual (f : A →ₗ[R] B)
    [Module.Projective R (A ⧸ ker f)] [Module.Projective R (B ⧸ range f)] :
    (Dual R A ⧸ range f.dualMap) ≃ₗ[R] Dual R (ker f) := by
  have hr := f.range_dualMap_eq_dualAnnihilator_ker_of_subtype_range_surjective
    (dualRestrict_surjective_of_projective (range f))
  rw [hr]
  exact (ker f).dualRestrict.quotKerEquivOfSurjective
    (dualRestrict_surjective_of_projective (ker f))

private def middleRestriction (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (h : g.comp f = 0) :
    ker f.dualMap →ₗ[R] (range (toCycles f g h)).dualAnnihilator :=
  ((ker g).dualRestrict.comp (ker f.dualMap).subtype).codRestrict _ fun φ => by
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨x, rfl⟩
    exact LinearMap.congr_fun φ.property x

private theorem middleRestriction_surjective (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (h : g.comp f = 0) [Module.Projective R (B ⧸ ker g)] :
    Function.Surjective (middleRestriction f g h) := by
  intro ψ
  obtain ⟨φ, hφ⟩ := dualRestrict_surjective_of_projective (ker g) ψ.val
  have hz : φ ∈ ker f.dualMap := by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro x
    change φ (f x) = 0
    have hψ := (Submodule.mem_dualAnnihilator _).mp ψ.property (toCycles f g h x) ⟨x, rfl⟩
    exact (LinearMap.congr_fun hφ (toCycles f g h x)).trans hψ
  exact ⟨⟨φ, hz⟩, Subtype.ext hφ⟩

private theorem middleRestriction_ker (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (h : g.comp f = 0) [Module.Projective R (C ⧸ range g)] :
    ker (middleRestriction f g h) = range (toCycles g.dualMap f.dualMap (dual_zero f g h)) := by
  have hg := g.range_dualMap_eq_dualAnnihilator_ker_of_subtype_range_surjective
    (dualRestrict_surjective_of_projective (range g))
  apply le_antisymm
  · intro φ he
    have hφ : φ.val ∈ range g.dualMap := by
      rw [hg]
      exact congrArg Subtype.val (LinearMap.mem_ker.mp he)
    obtain ⟨ψ, hψ⟩ := hφ
    exact ⟨ψ, Subtype.ext hψ⟩
  · rintro _ ⟨ψ, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change ψ (g x) = 0
    rw [show g x = 0 from x.property, map_zero]

private noncomputable def middleDual (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : g.comp f = 0)
    [Module.Projective R (B ⧸ ker g)] [Module.Projective R (C ⧸ range g)] :
    Middle g.dualMap f.dualMap (dual_zero f g h) ≃ₗ[R] Dual R (Middle f g h) := by
  let res := middleRestriction f g h
  let W := range (toCycles f g h)
  let e1 := Submodule.quotEquivOfEq (R := R) (M := ↥(ker f.dualMap))
    (range (toCycles g.dualMap f.dualMap (dual_zero f g h))) (ker res)
    (middleRestriction_ker f g h).symm
  let e2 := LinearMap.quotKerEquivOfSurjective (R := R) (M := ↥(ker f.dualMap))
    (M₂ := ↥W.dualAnnihilator) res (middleRestriction_surjective f g h)
  let e3 : W.dualAnnihilator ≃ₗ[R] Dual R (Middle f g h) := W.dualQuotEquivDualAnnihilator.symm
  exact e1.trans (e2.trans e3)

theorem homTwo_separated_by_dual (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : g.comp f = 0)
    (hP : Poincare f g h) (x : ker f) (hx : x ≠ 0) :
    ∃ φ : Dual R (ker f), φ x ≠ 0 := by
  obtain ⟨e⟩ := hP.2.2
  have he : (e x).val ≠ 0 := fun he => hx (e.injective (by
    apply Subtype.ext
    rw [map_zero]
    exact he))
  obtain ⟨z, hz⟩ : ∃ z, (e x).val z ≠ 0 := by
    by_contra! hzero
    exact he (LinearMap.ext hzero)
  exact ⟨(Module.Dual.eval R C z).comp ((ker g.dualMap).subtype.comp e.toLinearMap), hz⟩

theorem homTwo_torsionFree (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : g.comp f = 0)
    (hP : Poincare f g h) : Module.IsTorsionFree R (ker f) := by
  constructor
  intro r hr x y hxy
  by_contra hne
  obtain ⟨φ, hφ⟩ := homTwo_separated_by_dual f g h hP (x - y) (sub_ne_zero.mpr hne)
  have hz : r • (x - y) = 0 := by
    change r • x = r • y at hxy
    rw [smul_sub, hxy, sub_self]
  have hrφ : r • φ (x - y) = r • (0 : R) := by
    simpa only [map_smul, map_zero, smul_zero] using congrArg φ hz
  exact hφ (hr.isSMulRegular hrφ)

private noncomputable def middleEmbedding (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (h : g.comp f = 0) : Middle f g h →ₗ[R] B ⧸ range f :=
  (range (toCycles f g h)).liftQ ((range f).mkQ.comp (ker g).subtype) (by
    rintro _ ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)

private theorem middleEmbedding_injective (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (h : g.comp f = 0) : Function.Injective (middleEmbedding f g h) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨z, rfl⟩ := (range (toCycles f g h)).mkQ_surjective y
  have hz : (z : B) ∈ range f := (Submodule.Quotient.mk_eq_zero _).mp (by
    exact hy)
  obtain ⟨x, hx⟩ := hz
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, Subtype.ext hx⟩

private noncomputable def firstDual (g : B →ₗ[R] C) :
    Dual R (C ⧸ range g) ≃ₗ[R] ker g.dualMap := by
  rw [g.ker_dualMap_eq_dualAnnihilator_range]
  exact (range g).dualQuotEquivDualAnnihilator

section Saturated

variable [IsDomain R] [IsPrincipalIdealRing R]
  [Module.Finite R A] [Module.Finite R B] [Module.Finite R C]
  [Module.Free R B] [Module.Free R C]

theorem poincare_iff_rank_when_saturated (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (h : g.comp f = 0)
    [Module.IsTorsionFree R (B ⧸ range f)] [Module.IsTorsionFree R (C ⧸ range g)] :
    Poincare f g h ↔ Module.IsTorsionFree R (ker f) ∧
      Module.finrank R (C ⧸ range g) = Module.finrank R (ker f) := by
  let _ : Module.Projective R (A ⧸ ker f) := Module.Projective.of_equiv' f.quotKerEquivRange.symm
  let _ : Module.Projective R (B ⧸ ker g) := Module.Projective.of_equiv' g.quotKerEquivRange.symm
  let _ : Module.IsTorsionFree R (Middle f g h) :=
    (middleEmbedding_injective f g h).moduleIsTorsionFree _ (map_smul _)
  let h0 := (Module.Free.chooseBasis R (C ⧸ range g)).toDualEquiv
  let h1 := (Module.Free.chooseBasis R (Middle f g h)).toDualEquiv
  constructor
  · intro hP
    let t := homTwo_torsionFree f g h hP
    let h2 := (Module.Free.chooseBasis R (ker f)).toDualEquiv
    obtain ⟨e⟩ := hP.1
    exact ⟨t, (e.trans ((endDual f).trans h2.symm)).finrank_eq⟩
  · rintro ⟨t, rankEq⟩
    let h2 := (Module.Free.chooseBasis R (ker f)).toDualEquiv
    let e := LinearEquiv.ofFinrankEq (C ⧸ range g) (ker f) rankEq
    exact ⟨⟨e.trans (h2.trans (endDual f).symm)⟩, ⟨h1.trans (middleDual f g h).symm⟩,
      ⟨e.symm.trans (h0.trans (firstDual g))⟩⟩

end Saturated

end OMA.S_mo_228879

open OMA.S_mo_228879

theorem OMA.solution : type_of% @OMA.S_mo_228879.main := by
  intro R A B C _ _ _ _ _ _ _ f g h
  refine ⟨homTwo_separated_by_dual f g h, ?_⟩
  intro _ _ _ _ _ _ _ _ _
  exact poincare_iff_rank_when_saturated f g h
