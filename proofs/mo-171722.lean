import OMAStatements.S_mo_171722
import Mathlib

namespace OMA.D171722

open MulAction

theorem key_main :
    (∀ (G X : Type) [Group G] [TopologicalSpace G] [CompactSpace G]
      [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] (x : X),
      ∃ e : (G ⧸ stabilizer G x) ≃ₜ orbit G x,
        ∀ g : G, (e (QuotientGroup.mk g) : X) = g • x) ∧
    (∀ (M X : Type) [Monoid M] [TopologicalSpace M] [CompactSpace M]
      [TopologicalSpace X] [T2Space X] [MulAction M X] [ContinuousSMul M X] (x : X),
      ∃ e : Quotient (Setoid.ker (fun m : M => m • x)) ≃ₜ Set.range (fun m : M => m • x),
        ∀ m : M, (e (@Quotient.mk' M (Setoid.ker (fun m : M => m • x)) m) : X) = m • x) := by
  refine ⟨?_, ?_⟩
  · intro G X _ _ _ _ _ _ _ x
    let e0 : G ⧸ stabilizer G x ≃ orbit G x := (orbitEquivQuotientStabilizer G x).symm
    have hcont : Continuous e0 := by
      apply (QuotientGroup.isQuotientMap_mk (stabilizer G x)).continuous_iff.mpr
      have : (e0 ∘ (QuotientGroup.mk : G → G ⧸ stabilizer G x)) = fun g : G => (⟨g • x, mem_orbit x g⟩ : orbit G x) := by
        funext g
        apply Subtype.ext
        exact orbitEquivQuotientStabilizer_symm_apply G x g
      rw [this]
      exact (continuous_id.smul continuous_const).subtype_mk _
    refine ⟨hcont.homeoOfEquivCompactToT2, fun g => ?_⟩
    exact orbitEquivQuotientStabilizer_symm_apply G x g
  · intro M X _ _ _ _ _ _ _ x
    let f : M → X := fun m => m • x
    let e0 := Setoid.quotientKerEquivRange f
    have hcont : Continuous e0 := by
      apply (@isQuotientMap_quotient_mk' M _ (Setoid.ker f)).continuous_iff.mpr
      have : (e0 ∘ @Quotient.mk' M (Setoid.ker f)) = fun m : M => (⟨f m, m, rfl⟩ : Set.range f) := by
        funext m
        rfl
      rw [this]
      exact (continuous_id.smul continuous_const).subtype_mk _
    exact ⟨hcont.homeoOfEquivCompactToT2, fun m => rfl⟩

end OMA.D171722

theorem OMA.solution : type_of% @OMA.S_mo_171722.main := OMA.D171722.key_main
