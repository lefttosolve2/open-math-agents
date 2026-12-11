import OMAStatements.S_mo_470716

/-
Crux: For every type V with an additive commutative group structure and a finite
complex module structure, and every complex-linear endomorphism a of V,
exteriorCharacter (normalAction a) = exteriorCharacter a.
-/

open OMA.S_mo_470716

private theorem exteriorCharacter_normalAction {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (a : Module.End ℂ V) :
    exteriorCharacter (normalAction a) = exteriorCharacter a := by
  let e : V ≃ₗ[ℂ] V ⧸ (⊥ : Submodule ℂ V) :=
    ((⊥ : Submodule ℂ V).quotEquivOfEqBot rfl).symm
  have normal_eq : normalAction a = (e.toLinearMap.comp a).comp e.symm.toLinearMap := by
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := e.surjective q
    change normalAction a (e x) = e (a (e.symm (e x)))
    rw [e.symm_apply_apply]
    simp [e, normalAction]
  have inverse_comp : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    exact e.symm_apply_apply
  unfold exteriorCharacter
  rw [← e.finrank_eq]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [normal_eq, exteriorPower.map_comp, LinearMap.trace_comp_comm', ← exteriorPower.map_comp,
    ← LinearMap.comp_assoc, inverse_comp, LinearMap.id_comp]

theorem OMA.solution : type_of% @OMA.S_mo_470716.main := by
  intros
  simp only [shanahanAtPoint, fintushelSternAtPoint, Nat.zero_div, pow_zero, one_mul, mul_one,
    exteriorCharacter_normalAction]
