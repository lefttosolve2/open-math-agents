import OMAStatements.S_mo_171722

namespace D8CompactOrbits
open MulAction

lemma kernel_homeo {A B : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [T2Space B] (f : A → B) (hf : Continuous f) :
    ∃ e : Quotient (Setoid.ker f) ≃ₜ Set.range f,
      ∀ a : A,(e (@Quotient.mk' A (Setoid.ker f) a) : B)=f a := by
  let e := Setoid.quotientKerEquivRange f
  have hc : Continuous e := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    change Continuous (fun a : A => (⟨f a,Set.mem_range_self a⟩ : Set.range f))
    exact hf.subtype_mk _
  exact ⟨hc.homeoOfEquivCompactToT2,fun _ => rfl⟩

lemma group_homeo (G X : Type) [Group G] [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] (x : X) :
    ∃ e : (G ⧸ stabilizer G x) ≃ₜ orbit G x,
      ∀ g : G,(e (QuotientGroup.mk g) : X)=g • x := by
  let e := (orbitEquivQuotientStabilizer G x).symm
  have hc : Continuous e := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    change Continuous (fun g : G => (⟨g • x,⟨g,rfl⟩⟩ : orbit G x))
    exact (continuous_id.smul continuous_const).subtype_mk _
  exact ⟨hc.homeoOfEquivCompactToT2,fun _ => rfl⟩

lemma whole :
    (∀ (G X : Type) [Group G] [TopologicalSpace G] [CompactSpace G]
      [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] (x : X),
      ∃ e : (G ⧸ stabilizer G x) ≃ₜ orbit G x,
        ∀ g : G,(e (QuotientGroup.mk g) : X)=g • x) ∧
    (∀ (M X : Type) [Monoid M] [TopologicalSpace M] [CompactSpace M]
      [TopologicalSpace X] [T2Space X] [MulAction M X] [ContinuousSMul M X] (x : X),
      ∃ e : Quotient (Setoid.ker (fun m : M => m • x)) ≃ₜ Set.range (fun m : M => m • x),
        ∀ m : M,(e (@Quotient.mk' M (Setoid.ker (fun m : M => m • x)) m) : X)=m • x) := by
  constructor
  · exact group_homeo
  · intro M X _ _ _ _ _ _ _ x
    exact kernel_homeo (fun m : M => m • x) (continuous_id.smul continuous_const)

end D8CompactOrbits

theorem OMA.solution : type_of% @OMA.S_mo_171722.main := D8CompactOrbits.whole
