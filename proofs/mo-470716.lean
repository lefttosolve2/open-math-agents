import OMAStatements.S_mo_470716
import Mathlib

-- Problem: mo-470716
-- Upstream: https://mathoverflow.net/questions/470716
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_470716

open OMA.S_mo_470716

theorem exterior_trace_conj {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W) (a : Module.End ℂ V) (j : ℕ) :
    LinearMap.trace ℂ _ (exteriorPower.map j (e.conj a)) =
      LinearMap.trace ℂ _ (exteriorPower.map j a) := by
  let E : (⋀[ℂ]^j V) ≃ₗ[ℂ] (⋀[ℂ]^j W) := LinearEquiv.ofLinearMap
    (exteriorPower.map j e.toLinearMap) (exteriorPower.map j e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp]; simp)
    (by rw [← exteriorPower.map_comp]; simp)
  have h : exteriorPower.map j (e.conj a) = E.conj (exteriorPower.map j a) := by
    rw [LinearEquiv.conj_apply, exteriorPower.map_comp, exteriorPower.map_comp]
    rfl
  rw [h, LinearMap.trace_conj']

theorem exterior_normal {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (a : Module.End ℂ V) :
    exteriorCharacter (normalAction a) = exteriorCharacter a := by
  let e := ((⊥ : Submodule ℂ V).quotEquivOfEqBot rfl).symm
  have h : normalAction a = e.conj a := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := (⊥ : Submodule ℂ V).mkQ_surjective x
    simp [normalAction, e, Submodule.mkQ_apply, Submodule.mapQ_apply]
  unfold exteriorCharacter
  rw [← e.finrank_eq, h]
  apply Finset.sum_congr rfl
  intro j hj
  rw [exterior_trace_conj]

theorem formulas {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (a : Module.End ℂ V) (s t : ℂ) :
    shanahanAtPoint a s t = fintushelSternAtPoint a s t := by
  simp [shanahanAtPoint, fintushelSternAtPoint, exterior_normal]

end OMA.Aux_mo_470716

theorem OMA.solution : type_of% @OMA.S_mo_470716.main := by
  intros
  exact OMA.Aux_mo_470716.formulas _ _ _
