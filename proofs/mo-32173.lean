import OMAStatements.S_mo_32173

namespace OMA.X_mo_32173

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

universe u

abbrev Modules := FGModuleCat.{0} ℤ
abbrev BigOpp := Modulesᵒᵖ
abbrev Core := SmallModel.{0} BigOpp
abbrev SmallOpp := AsSmall.{u} Core
abbrev Indices := AsSmall.{u} ℕ

noncomputable def smallEquiv : BigOpp ≌ SmallOpp.{u} :=
  (equivSmallModel.{0} BigOpp).trans AsSmall.equiv

noncomputable instance : Preadditive Core :=
  .ofFullyFaithful (equivSmallModel.{0} BigOpp).fullyFaithfulInverse

noncomputable instance : (equivSmallModel.{0} BigOpp).inverse.Additive :=
  (equivSmallModel.{0} BigOpp).symm.fullyFaithfulFunctor.additive_ofFullyFaithful

instance : HasFiniteLimits Core :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (equivSmallModel.{0} BigOpp).inverse⟩

noncomputable instance : Abelian Core :=
  abelianOfEquivalence (equivSmallModel.{0} BigOpp).inverse

def idx (i : Indices.{u}) : ℕ := ULift.down i

def unitModule : Modules := FGModuleCat.of ℤ ℤ

def parityModule : Modules := FGModuleCat.of ℤ (ZMod 2)

def shift (m n : ℕ) : unitModule ⟶ unitModule :=
  FGModuleCat.ofHom ((3 : ℤ) ^ (n - m) • LinearMap.id)

def modTwo : unitModule ⟶ parityModule :=
  FGModuleCat.ofHom (Int.castRingHom (ZMod 2)).toAddMonoidHom.toIntLinearMap

lemma modTwo_epi : Epi modTwo := by
  have hi : Epi ((forget₂ Modules (ModuleCat.{0} ℤ)).map modTwo) := by
    rw [ModuleCat.epi_iff_surjective]
    intro x
    let y : ZMod 2 := x
    refine ⟨(y.val : ℤ), ?_⟩
    change ((y.val : ℤ) : ZMod 2) = y
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  exact (forget₂ Modules (ModuleCat.{0} ℤ)).epi_of_epi_map hi

noncomputable def chain : Indices.{u} ⥤ BigOpp where
  obj _ := op unitModule
  map {i j} _ := (shift (idx i) (idx j)).op
  map_id i := by
    apply Quiver.Hom.unop_inj
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let z : ℤ := x
    change (3 : ℤ) ^ (idx i - idx i) * z = z
    simp
  map_comp {i j k} f g := by
    have hf : idx i ≤ idx j := leOfHom f.down
    have hg : idx j ≤ idx k := leOfHom g.down
    apply Quiver.Hom.unop_inj
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let z : ℤ := x
    change (3 : ℤ) ^ (idx k - idx i) * z =
      (3 : ℤ) ^ (idx j - idx i) * ((3 : ℤ) ^ (idx k - idx j) * z)
    rw [show idx k - idx i = (idx j - idx i) + (idx k - idx j) by omega, pow_add, mul_assoc]

abbrev parity : BigOpp := op parityModule

noncomputable def parityNat : (Functor.const Indices.{u}).obj parity ⟶ chain where
  app _ := modTwo.op
  naturality i j f := by
    change 𝟙 parity ≫ modTwo.op = modTwo.op ≫ (shift (idx i) (idx j)).op
    rw [Category.id_comp]
    apply Quiver.Hom.unop_inj
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let z : ℤ := x
    change (z : ZMod 2) = (((3 : ℤ) ^ (idx j - idx i) * z : ℤ) : ZMod 2)
    rw [Int.cast_mul, Int.cast_pow, show ((3 : ℤ) : ZMod 2) = 1 by decide, one_pow, one_mul]

lemma parityNat_mono (i : Indices.{u}) : Mono (parityNat.app i) := by
  let _ : Epi modTwo := modTwo_epi
  change Mono modTwo.op
  infer_instance

noncomputable def entry (c : Cocone (chain.{u})) (i : Indices.{u}) (x : c.pt.unop) : ℤ :=
  (c.ι.app i).unop x

lemma entry_multiple (c : Cocone (chain.{u})) {i j : Indices.{u}} (hij : idx i ≤ idx j)
    (x : c.pt.unop) :
    entry c i x = (3 : ℤ) ^ (idx j - idx i) * entry c j x := by
  let f : i ⟶ j := ⟨homOfLE hij⟩
  have he := c.ι.naturality f
  change (shift (idx i) (idx j)).op ≫ c.ι.app j = c.ι.app i ≫ 𝟙 c.pt at he
  erw [Category.comp_id] at he
  have hu := congrArg (fun g : chain.obj i ⟶ c.pt => g.unop x) he
  exact hu.symm

lemma all_entries_zero (c : Cocone (chain.{u})) (i : Indices.{u}) (x : c.pt.unop) :
    entry c i x = 0 := by
  let z := entry c i x
  let j : Indices.{u} := ⟨idx i + z.natAbs⟩
  have hj : idx j = idx i + z.natAbs := rfl
  have h := entry_multiple c (i := i) (j := j) (by rw [hj]; omega) x
  rw [hj, Nat.add_sub_cancel_left] at h
  have hdvd : (3 : ℤ) ^ z.natAbs ∣ z := ⟨entry c j x, h⟩
  have hdvd' := Int.natAbs_dvd_natAbs.mpr hdvd
  rw [Int.natAbs_pow] at hdvd'
  by_contra hz
  have hzpos := Int.natAbs_pos.mpr hz
  have hle : 3 ^ z.natAbs ≤ z.natAbs := Nat.le_of_dvd hzpos hdvd'
  exact (not_lt_of_ge hle) (Nat.lt_pow_self (by decide : 1 < 3))

lemma cocone_components_zero (c : Cocone (chain.{u})) (i : Indices.{u}) : c.ι.app i = 0 := by
  apply Quiver.Hom.unop_inj
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact all_entries_zero c i x

noncomputable def zeroCocone : Cocone (chain.{u}) where
  pt := 0
  ι := { app := fun _ => 0, naturality := by intros; simp }

noncomputable def zeroColimit : IsColimit (zeroCocone.{u}) where
  desc _ := 0
  fac c i := by
    change (0 : chain.obj i ⟶ (0 : BigOpp)) ≫ 0 = c.ι.app i
    rw [zero_comp, cocone_components_zero]
  uniq _ _ _ := (isZero_zero BigOpp).eq_of_src _ _

lemma parity_zero_not_mono : ¬ Mono (0 : parity ⟶ (0 : BigOpp)) := by
  intro h
  have he : (𝟙 parity) = 0 := (cancel_mono (0 : parity ⟶ (0 : BigOpp))).mp (by simp)
  have hu := congrArg (fun f : parity ⟶ parity => f.unop (1 : ZMod 2)) he
  change (1 : ZMod 2) = 0 at hu
  exact one_ne_zero hu

end OMA.X_mo_32173

open OMA.X_mo_32173 CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_32173.main) := by
  intro claim
  obtain ⟨R, instR, V, _, hFaith, hLimits, _, _, hFilt⟩ := claim SmallOpp.{_}
  let _ : Ring R := instR
  let _ : V.Faithful := hFaith
  let _ : PreservesFiniteLimits V := hLimits
  let _ : PreservesColimitsOfShape (Indices.{_}) V := hFilt (Indices.{_})
  let F := smallEquiv.functor ⋙ V
  let α := Functor.whiskerRight parityNat F
  have : Mono α := (NatTrans.mono_iff_mono_app α).mpr fun i => by
    change Mono (F.map (parityNat.app i))
    let _ : Mono (parityNat.app i) := parityNat_mono i
    exact F.map_mono _
  let _ : IsConnected Indices := IsFiltered.isConnected Indices
  let hc := isColimitOfPreserves F (isColimitConstCocone Indices parity)
  let hd := isColimitOfPreserves F zeroColimit
  let e := (colimit.isColimit _).coconePointUniqueUpToIso hc
  let f := (colimit.isColimit _).coconePointUniqueUpToIso hd
  have he : colim.map α ≫ f.hom = e.hom ≫ F.map (0 : parity ⟶ (0 : BigOpp)) := by
    apply colimit.hom_ext
    intro i
    erw [ι_colimMap_assoc, IsColimit.comp_coconePointUniqueUpToIso_hom,
      IsColimit.comp_coconePointUniqueUpToIso_hom_assoc]
    change F.map (parityNat.app i) ≫ F.map (0 : chain.obj i ⟶ (0 : BigOpp)) =
      F.map (𝟙 parity) ≫ F.map (0 : parity ⟶ (0 : BigOpp))
    simp only [← F.map_comp, comp_zero]
  have : Mono (colim.map α) := colim.map_mono α
  have hm : Mono (e.hom ≫ F.map (0 : parity ⟶ (0 : BigOpp))) :=
    he ▸ (inferInstance : Mono (colim.map α ≫ f.hom))
  have hm' : Mono (F.map (0 : parity ⟶ (0 : BigOpp))) := by
    have hs : e.inv ≫ (e.hom ≫ F.map (0 : parity ⟶ (0 : BigOpp))) =
        F.map (0 : parity ⟶ (0 : BigOpp)) := Iso.inv_hom_id_assoc _ _
    let _ : Mono (e.hom ≫ F.map (0 : parity ⟶ (0 : BigOpp))) := hm
    exact hs ▸ mono_comp e.inv (e.hom ≫ F.map (0 : parity ⟶ (0 : BigOpp)))
  exact parity_zero_not_mono (F.mono_of_mono_map hm')
