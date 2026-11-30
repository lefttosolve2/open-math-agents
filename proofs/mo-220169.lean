import OMAStatements.S_mo_220169
import Mathlib.GroupTheory.QuotientGroup.Defs

-- Problem: normal closures of generators of the free group on x, y, z (MathOverflow 220169)
-- Upstream: formal-conjectures statements/mo-220169.lean (declaration OMA.S_mo_220169.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- (1) ≤: the kernel is normal and contains of i. ≥: the quotient map π by the normal closure
-- satisfies π = π ∘ kill i (they agree on generators), so π kills the kernel.
-- (2) In a normal subgroup H, ⁅a, b⁆ ∈ H as soon as a ∈ H or b ∈ H.

namespace OMA.P220169

open OMA.S_mo_220169
open scoped commutatorElement

theorem comm_left {G : Type} [Group G] (H : Subgroup G) [H.Normal] {a b : G} (ha : a ∈ H) :
    ⁅a, b⁆ ∈ H := by
  rw [commutatorElement_def]
  have h1 : b * a⁻¹ * b⁻¹ ∈ H := Subgroup.Normal.conj_mem inferInstance _ (H.inv_mem ha) b
  have h2 := H.mul_mem ha h1
  simpa [mul_assoc] using h2

theorem comm_right {G : Type} [Group G] (H : Subgroup G) [H.Normal] {a b : G} (hb : b ∈ H) :
    ⁅a, b⁆ ∈ H := by
  rw [commutatorElement_def]
  have h1 : a * b * a⁻¹ ∈ H := Subgroup.Normal.conj_mem inferInstance _ hb a
  exact H.mul_mem h1 (H.inv_mem hb)

instance (i : Fin 3) : (N i).Normal := Subgroup.normalClosure_normal

end OMA.P220169

open OMA.S_mo_220169 OMA.P220169 in
open scoped commutatorElement in
theorem OMA.solution : type_of% @OMA.S_mo_220169.main := by
  refine ⟨fun i => le_antisymm ?_ ?_, ?_⟩
  · apply Subgroup.normalClosure_le_normal
    rw [Set.singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker, kill, FreeGroup.lift_apply_of, if_pos rfl]
  · intro w hw
    rw [MonoidHom.mem_ker] at hw
    have key : (QuotientGroup.mk' (N i)) = (QuotientGroup.mk' (N i)).comp (kill i) := by
      apply FreeGroup.ext_hom
      intro j
      rw [MonoidHom.comp_apply, kill, FreeGroup.lift_apply_of]
      by_cases hj : j = i
      · rw [if_pos hj, map_one, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        subst hj
        exact Subgroup.subset_normalClosure (Set.mem_singleton _)
      · rw [if_neg hj]
    have h := congrArg (fun F => F w) key
    simp only [MonoidHom.comp_apply, hw, map_one] at h
    rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h
  · intro u hu v hv w hw
    have hc1 : ⁅v, w⁆ ∈ N 1 := comm_left (N 1) hv
    have hc2 : ⁅v, w⁆ ∈ N 2 := comm_right (N 2) hw
    exact ⟨⟨comm_left (N 0) hu, comm_right (N 1) hc1⟩, comm_right (N 2) hc2⟩
