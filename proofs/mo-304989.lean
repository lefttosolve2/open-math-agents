import OMAStatements.S_mo_304989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_304989.main := by
  intro k A M _ _ _ _ _ _ ρ
  let τ : Module.End k M →ₗ[k] Module.Dual k A :=
    { toFun := fun t =>
        { toFun := fun a => LinearMap.trace k M (ρ a * t)
          map_add' := fun a b => by simp [map_add, add_mul]
          map_smul' := fun c a => by simp [map_smul, smul_mul_assoc] }
      map_add' := fun t1 t2 => by
        ext a
        simp [mul_add]
      map_smul' := fun c t => by
        ext a
        simp [mul_smul_comm] }
  have hτ : ∀ t a, τ t a = LinearMap.trace k M (ρ a * t) := fun _ _ => rfl
  have hL : ∀ b t, (τ t).comp (LinearMap.mulRight k b) = τ (ρ b * t) := by
    intro b t
    ext a
    simp [hτ, map_mul, mul_assoc]
  have hR : ∀ t b, (τ t).comp (LinearMap.mulLeft k b) = τ (t * ρ b) := by
    intro t b
    ext a
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, hτ, map_mul]
    rw [mul_assoc, LinearMap.trace_mul_comm, mul_assoc]
  refine ⟨τ, hτ, ?_, ?_⟩
  · intro n f x
    simp only [OMA.S_mo_304989.dDual, OMA.S_mo_304989.dEnd, OMA.S_mo_304989.delta,
      LinearMap.compMultilinearMap_apply, map_add, map_sum, map_smul, hL, hR]
  · intro a
    simp [hτ]
