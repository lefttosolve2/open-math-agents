import OMAStatements.S_mo_67489
open Set
open OMA.S_mo_67489
namespace OMAAux_S_mo_67489

theorem main_aux :
    ∀ (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
      (H : Subgroup G) (Y : SubMulAction H X),
      (∀ x : X, ∃ y : Y, x ∈ MulAction.orbit G (y : X)) →
      (∀ y z : Y, (y : X) ∈ MulAction.orbit G (z : X) → y ∈ MulAction.orbit H z) →
      Continuous (shrinkMap H Y) ∧ Function.Bijective (shrinkMap H Y) ∧
      ((IsOpen (Y : Set X) ∨ (IsCompact (Y : Set X) ∧
        T2Space (Quotient (MulAction.orbitRel G X)))) →
        ∃ e : Quotient (MulAction.orbitRel H Y) ≃ₜ Quotient (MulAction.orbitRel G X),
          ⇑e = shrinkMap H Y)  := by
  intro G X _ _ _ _ H Y surj inj
  have cont : Continuous (shrinkMap H Y) := Continuous.quotient_map' continuous_subtype_val _
  have bij : Function.Bijective (shrinkMap H Y) := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn' with
      | h y =>
        induction b using Quotient.inductionOn' with
        | h z =>
          intro h
          exact Quotient.sound' (inj y z (Quotient.exact' h))
    · intro q
      induction q using Quotient.inductionOn' with
      | h x =>
        obtain ⟨y, hy⟩ := surj x
        refine ⟨Quotient.mk'' y, ?_⟩
        refine Quotient.sound' ?_
        exact MulAction.mem_orbit_symm.mp hy
  refine ⟨cont, bij, fun h => ?_⟩
  let e := Equiv.ofBijective (shrinkMap H Y) bij
  rcases h with hY | ⟨hY, _⟩
  · have openmap : IsOpenMap (shrinkMap H Y) := by
      intro U hU
      have o1 : IsOpen (Quotient.mk (MulAction.orbitRel H Y) ⁻¹' U) := hU.preimage continuous_quot_mk
      have o2 : IsOpen (Subtype.val '' (Quotient.mk (MulAction.orbitRel H Y) ⁻¹' U) : Set X) :=
        hY.isOpenMap_subtype_val _ o1
      have o3 := (isOpenMap_quotient_mk'_mul (Γ := G) (T := X)) _ o2
      have eq : shrinkMap H Y '' U =
          Quotient.mk (MulAction.orbitRel G X) '' (Subtype.val '' (Quotient.mk (MulAction.orbitRel H Y) ⁻¹' U)) := by
        ext q
        constructor
        · rintro ⟨a, ha, rfl⟩
          induction a using Quotient.inductionOn' with
          | h y => exact ⟨y.1, ⟨y, ha, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨_, hy, rfl⟩
      rw [eq]
      exact o3
    exact ⟨e.toHomeomorphOfContinuousOpen cont openmap, rfl⟩
  · haveI : CompactSpace Y := isCompact_iff_compactSpace.mp hY
    haveI : CompactSpace (Quotient (MulAction.orbitRel H Y)) := Quotient.compactSpace
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) cont, rfl⟩
end OMAAux_S_mo_67489

theorem OMA.solution : type_of% @OMA.S_mo_67489.main := by exact @OMAAux_S_mo_67489.main_aux
