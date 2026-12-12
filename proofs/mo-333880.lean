import OMAStatements.S_mo_333880
import Mathlib

-- Problem: mo-333880
-- Upstream: https://mathoverflow.net/questions/333880
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section


theorem OMA.solution : type_of% @OMA.S_mo_333880.main := by
  intro H V _ _ _ _ E O ρ μ hEO hE hO W U D
  have hweight (x : V) : x ∈ W ↔ ∀ h, ρ h x = μ h • x := by
    simp only [W, OMA.S_mo_333880.weight, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  have hUD : IsCompl U D := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxU hxD
      exact Subtype.ext (Submodule.disjoint_def.mp hEO.disjoint (x : V) hxU hxD)
    · rw [codisjoint_iff_le_sup]
      intro x _
      let e := E.prodEquivOfIsCompl O hEO
      obtain ⟨⟨a, b⟩, hab⟩ := e.surjective x.val
      have hsum : (a : V) + (b : V) = x.val := by
        exact hab
      have heigen (h : H) :
          ρ h a = μ h • (a : V) ∧ ρ h b = μ h • (b : V) := by
        let a' : E := ⟨ρ h a, hE h a a.property⟩
        let b' : O := ⟨ρ h b, hO h b b.property⟩
        have hp : (a', b') = (μ h • a, μ h • b) := by
          apply e.injective
          change ρ h a + ρ h b = μ h • (a : V) + μ h • (b : V)
          rw [← map_add, ← smul_add, hsum]
          exact (hweight x.val).mp x.property h
        exact ⟨congrArg (fun p : E × O => (p.1 : V)) hp,
          congrArg (fun p : E × O => (p.2 : V)) hp⟩
      let aW : W := ⟨a, (hweight _).mpr fun h => (heigen h).1⟩
      let bW : W := ⟨b, (hweight _).mpr fun h => (heigen h).2⟩
      exact Submodule.mem_sup.mpr ⟨aW, a.property, bW, b.property, Subtype.ext hsum⟩
  refine ⟨hweight, hUD, ?_⟩
  intro hfinite
  let e := U.prodEquivOfIsCompl D hUD
  let Q : Module.End ℂ (U × D) :=
    LinearMap.prodMap LinearMap.id (-LinearMap.id)
  refine ⟨e.conj Q, ?_, ?_, LinearMap.trace_id ℂ W, ?_, ?_, ?_⟩
  · intro x hx
    rw [LinearEquiv.conj_apply_apply]
    have h := Submodule.prodEquivOfIsCompl_symm_apply_left U D hUD (⟨x, hx⟩ : U)
    change e.symm x = (⟨x, hx⟩, 0) at h
    rw [h]
    simp [Q, e]
  · intro x hx
    rw [LinearEquiv.conj_apply_apply]
    have h := Submodule.prodEquivOfIsCompl_symm_apply_right U D hUD (⟨x, hx⟩ : D)
    change e.symm x = (0, ⟨x, hx⟩) at h
    rw [h]
    simp [Q, e]
  · rw [OMA.S_mo_333880.strace, mul_one, LinearMap.trace_conj']
    dsimp only [Q]
    rw [LinearMap.trace_prodMap', map_neg (LinearMap.trace ℂ D) (LinearMap.id : Module.End ℂ D),
      LinearMap.trace_id, LinearMap.trace_id, sub_eq_add_neg]
  · intro A B h
    rw [OMA.S_mo_333880.strace, mul_sub, map_sub, ← mul_assoc, h]
    rw [← mul_assoc, LinearMap.trace_mul_comm ℂ (e.conj Q * B) A, mul_assoc, ← mul_assoc,
      sub_self]
  · intro A B h
    rw [OMA.S_mo_333880.strace, mul_add, map_add, ← mul_assoc, h, neg_mul (A * e.conj Q : Module.End ℂ W) B, map_neg]
    rw [← mul_assoc, LinearMap.trace_mul_comm ℂ (e.conj Q * B) A, mul_assoc, ← mul_assoc,
      neg_add_cancel]
