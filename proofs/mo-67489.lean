import OMAStatements.S_mo_67489
import Mathlib.Tactic

/-!
# Proof for MathOverflow 67489: Shrinking group actions

Proves `OMA.S_mo_67489.main`:
1. `shrinkMap H Y` is continuous by the universal property of the quotient topology.
2. Orbit-covering and orbit-separation hypotheses yield surjectivity and injectivity.
3. If `Y` is open in `X`, saturation by `⋃ g : G, g • ·` proves `shrinkMap H Y` is an open map,
   hence a homeomorphism.
4. If `Y` is compact and `G \ X` is `T2`, `H \ Y` is compact (continuous image of `Y`) and
   `Continuous.homeoOfEquivCompactToT2` gives a homeomorphism.
-/

namespace OMA.P_mo_67489

open Set
open OMA.S_mo_67489

lemma shrinkMap_continuous {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    (H : Subgroup G) (Y : SubMulAction H X) :
    Continuous (shrinkMap H Y) :=
  continuous_coinduced_dom.mpr (continuous_quotient_mk'.comp continuous_subtype_val)

lemma shrinkMap_bijective {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (Y : SubMulAction H X)
    (hsurj : ∀ x : X, ∃ y : Y, x ∈ MulAction.orbit G (y : X))
    (hinj : ∀ y z : Y, (y : X) ∈ MulAction.orbit G (z : X) → y ∈ MulAction.orbit H z) :
    Function.Bijective (shrinkMap H Y) := by
  constructor
  · intro q1 q2 hq
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q1
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q2
    have hrel : (MulAction.orbitRel G X) (y : X) (z : X) := Quotient.exact hq
    rw [MulAction.orbitRel_apply] at hrel
    exact Quotient.sound (MulAction.orbitRel_apply.mpr (hinj y z hrel))
  · intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    obtain ⟨y, hy⟩ := hsurj x
    refine ⟨Quotient.mk (MulAction.orbitRel H Y) y, (Quotient.sound ?_).symm⟩
    exact MulAction.orbitRel_apply.mpr hy

lemma shrinkMap_isOpenMap {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (H : Subgroup G) (Y : SubMulAction H X)
    (hY : IsOpen (Y : Set X)) :
    IsOpenMap (shrinkMap H Y) := by
  intro U hU
  rw [isOpen_coinduced]
  have hpre : Quotient.mk (MulAction.orbitRel G X) ⁻¹' (shrinkMap H Y '' U) =
      ⋃ g : G, (fun x : X => g • x) ''
        (Subtype.val '' (Quotient.mk (MulAction.orbitRel H Y) ⁻¹' U)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨q, hqU, hqx⟩
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q
      have hrel : (MulAction.orbitRel G X) (y : X) x := Quotient.exact hqx
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hrel
      obtain ⟨g, hg⟩ := hrel
      exact ⟨g⁻¹, (y : X), ⟨y, hqU, rfl⟩, by simp [← hg]⟩
    · rintro ⟨g, _, ⟨y, hyU, rfl⟩, rfl⟩
      refine ⟨Quotient.mk (MulAction.orbitRel H Y) y, hyU, Quotient.sound ?_⟩
      exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g⁻¹, by simp⟩)
  erw [hpre]
  refine isOpen_iUnion fun g => ?_
  have hU' : IsOpen (Quotient.mk (MulAction.orbitRel H Y) ⁻¹' U) :=
    continuous_quotient_mk'.isOpen_preimage U hU
  have hU_X : IsOpen (Subtype.val '' (Quotient.mk (MulAction.orbitRel H Y) ⁻¹' U)) :=
    hY.isOpenMap_subtype_val _ hU'
  exact (Homeomorph.smul g).isOpenMap _ hU_X

end OMA.P_mo_67489

/-- Proves continuity, bijectivity, and homeomorphism criteria for `OMA.S_mo_67489.shrinkMap`. -/
theorem OMA.solution : type_of% @OMA.S_mo_67489.main := by
  intro G X _ _ _ _ H Y hsurj hinj
  have hcont : Continuous (OMA.S_mo_67489.shrinkMap H Y) :=
    OMA.P_mo_67489.shrinkMap_continuous H Y
  have hbij : Function.Bijective (OMA.S_mo_67489.shrinkMap H Y) :=
    OMA.P_mo_67489.shrinkMap_bijective H Y hsurj hinj
  refine ⟨hcont, hbij, fun hcond => ?_⟩
  let e0 : Quotient (MulAction.orbitRel H Y) ≃ Quotient (MulAction.orbitRel G X) :=
    Equiv.ofBijective (OMA.S_mo_67489.shrinkMap H Y) hbij
  rcases hcond with hopen | ⟨hcomp, ht2⟩
  · have hopenMap : IsOpenMap (OMA.S_mo_67489.shrinkMap H Y) :=
      OMA.P_mo_67489.shrinkMap_isOpenMap H Y hopen
    refine ⟨{
      toEquiv := e0
      continuous_toFun := hcont
      continuous_invFun := by
        rw [continuous_def]
        intro U hU
        have himg : e0.symm ⁻¹' U = OMA.S_mo_67489.shrinkMap H Y '' U := by
          ext z
          simp only [Set.mem_preimage, Set.mem_image]
          constructor
          · intro hz
            exact ⟨e0.symm z, hz, e0.apply_symm_apply z⟩
          · rintro ⟨w, hw, hwz⟩
            have : e0.symm z = w := e0.symm_apply_eq.mpr hwz.symm
            rwa [this]
        rw [show e0.invFun ⁻¹' U = OMA.S_mo_67489.shrinkMap H Y '' U from himg]
        exact hopenMap U hU
    }, rfl⟩
  · have : CompactSpace Y := isCompact_iff_compactSpace.mp hcomp
    have : CompactSpace (Quotient (MulAction.orbitRel H Y)) :=
      ⟨by
        rw [← Quotient.mk_surjective.range_eq]
        exact isCompact_range continuous_quotient_mk'⟩
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e0) hcont, rfl⟩
