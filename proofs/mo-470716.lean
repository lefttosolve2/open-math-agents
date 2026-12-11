import OMAStatements.S_mo_470716

open OMA.S_mo_470716
open scoped TensorProduct

namespace OMA.P_mo_470716

lemma exterior_trace_conj {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (a : Module.End ℂ V) (n : ℕ) :
    LinearMap.trace ℂ _ (exteriorPower.map n (e.conj a)) =
      LinearMap.trace ℂ _ (exteriorPower.map n a) := by
  let E : (⋀[ℂ]^n V) ≃ₗ[ℂ] (⋀[ℂ]^n W) :=
    LinearEquiv.ofLinearMap (exteriorPower.map n e.toLinearMap)
      (exteriorPower.map n e.symm.toLinearMap)
      (by rw [← exteriorPower.map_comp]; simp)
      (by rw [← exteriorPower.map_comp]; simp)
  have h : exteriorPower.map n (e.conj a) = E.conj (exteriorPower.map n a) := by
    rw [LinearEquiv.conj_apply, LinearEquiv.conj_apply,
      exteriorPower.map_comp, exteriorPower.map_comp]
    rfl
  rw [h, LinearMap.trace_conj']

lemma exterior_normal {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (a : Module.End ℂ V) :
    exteriorCharacter (normalAction a) = exteriorCharacter a := by
  let e := (⊥ : Submodule ℂ V).quotEquivOfEqBot rfl
  have he : e.conj (normalAction a) = a := by
    apply LinearMap.ext
    intro x
    simp [e, normalAction]
  have ht (n : ℕ) : LinearMap.trace ℂ _ (exteriorPower.map n (normalAction a)) =
      LinearMap.trace ℂ _ (exteriorPower.map n a) := by
    simpa only [he] using (exterior_trace_conj e (normalAction a) n).symm
  unfold exteriorCharacter
  rw [e.finrank_eq]
  simp_rw [ht]

lemma point_eq {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (a : Module.End ℂ V) (s t : ℂ) :
    shanahanAtPoint a s t = fintushelSternAtPoint a s t := by
  simp [shanahanAtPoint, fintushelSternAtPoint, exterior_normal]

end OMA.P_mo_470716

theorem OMA.solution : type_of% @OMA.S_mo_470716.main := by
  intros
  apply OMA.P_mo_470716.point_eq
