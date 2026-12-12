-- Upstream: statements/mo-333880.lean (declaration OMA.S_mo_333880.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_333880
import Mathlib

open OMA.S_mo_333880

namespace SB333880

variable {H V : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]

lemma memW (ρ : H →ₗ[ℂ] Module.End ℂ V) (μ : H →ₗ[ℂ] ℂ) (x : V) :
    x ∈ weight ρ μ ↔ ∀ h, ρ h x = μ h • x := by
  simp [weight, Submodule.mem_iInf]

lemma split (E O : Submodule ℂ V) (ρ : H →ₗ[ℂ] Module.End ℂ V) (μ : H →ₗ[ℂ] ℂ)
    (hc : IsCompl E O) (hE : ∀ h, ∀ x ∈ E, ρ h x ∈ E) (hO : ∀ h, ∀ x ∈ O, ρ h x ∈ O) :
    IsCompl (E.comap (weight ρ μ).subtype) (O.comap (weight ρ μ).subtype) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hy
    have : (x : V) ∈ E ⊓ O := ⟨hx, hy⟩
    rw [hc.inf_eq_bot, Submodule.mem_bot] at this
    exact Subtype.ext this
  · rw [codisjoint_iff, eq_top_iff]
    rintro ⟨x, hx⟩ -
    have hx' : x ∈ E ⊔ O := by rw [hc.sup_eq_top]; trivial
    obtain ⟨e, he, o, ho, rfl⟩ := Submodule.mem_sup.mp hx'
    have key : ∀ h, ρ h e = μ h • e ∧ ρ h o = μ h • o := by
      intro h
      have h1 := (memW ρ μ _).mp hx h
      rw [map_add, smul_add] at h1
      have d1 : ρ h e - μ h • e ∈ E := E.sub_mem (hE h e he) (E.smul_mem _ he)
      have d2 : ρ h e - μ h • e ∈ O := by
        have : ρ h e - μ h • e = μ h • o - ρ h o := by
          rw [sub_eq_sub_iff_add_eq_add, h1, add_comm]
        rw [this]
        exact O.sub_mem (O.smul_mem _ ho) (hO h o ho)
      have d3 : ρ h e - μ h • e ∈ E ⊓ O := ⟨d1, d2⟩
      rw [hc.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at d3
      refine ⟨d3, ?_⟩
      rw [d3] at h1
      exact add_left_cancel h1
    have heW : e ∈ weight ρ μ := (memW ρ μ e).mpr fun h => (key h).1
    have hoW : o ∈ weight ρ μ := (memW ρ μ o).mpr fun h => (key h).2
    have : (⟨e + o, hx⟩ : weight ρ μ) = ⟨e, heW⟩ + ⟨o, hoW⟩ := rfl
    rw [this]
    exact Submodule.add_mem_sup (show _ ∈ E.comap _ from he) (show _ ∈ O.comap _ from ho)

lemma superP {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (U D : Submodule ℂ W) (hc : IsCompl U D) :
    ∃ P : Module.End ℂ W, (∀ x ∈ U, P x = x) ∧ (∀ x ∈ D, P x = -x) ∧
      LinearMap.trace ℂ W LinearMap.id = (Module.finrank ℂ W : ℂ) ∧
      strace P 1 = (Module.finrank ℂ U : ℂ) - (Module.finrank ℂ D : ℂ) ∧
      (∀ A B : Module.End ℂ W, P * A = A * P → strace P (A * B - B * A) = 0) ∧
      (∀ A B : Module.End ℂ W, P * A = -(A * P) → strace P (A * B + B * A) = 0) := by
  let pU : Module.End ℂ W := U.subtype ∘ₗ U.projectionOnto D hc
  let pD : Module.End ℂ W := D.subtype ∘ₗ D.projectionOnto U hc.symm
  have tU : LinearMap.trace ℂ W pU = Module.finrank ℂ U := by
    simp only [pU]
    rw [LinearMap.trace_comp_comm', Submodule.projectionOnto_comp_subtype, LinearMap.trace_id]
  have tD : LinearMap.trace ℂ W pD = Module.finrank ℂ D := by
    simp only [pD]
    rw [LinearMap.trace_comp_comm', Submodule.projectionOnto_comp_subtype, LinearMap.trace_id]
  refine ⟨pU - pD, ?_, ?_, LinearMap.trace_id ℂ W, ?_, ?_, ?_⟩
  · intro x hx
    have a1 : U.projectionOnto D hc x = ⟨x, hx⟩ := Submodule.projectionOnto_apply_left hc ⟨x, hx⟩
    have a2 : D.projectionOnto U hc.symm x = 0 := Submodule.projectionOnto_apply_right hc.symm ⟨x, hx⟩
    simp only [pU, pD, LinearMap.sub_apply, LinearMap.comp_apply, Submodule.subtype_apply, a1, a2]
    simp
  · intro x hx
    have a1 : U.projectionOnto D hc x = 0 := Submodule.projectionOnto_apply_right hc ⟨x, hx⟩
    have a2 : D.projectionOnto U hc.symm x = ⟨x, hx⟩ := Submodule.projectionOnto_apply_left hc.symm ⟨x, hx⟩
    simp only [pU, pD, LinearMap.sub_apply, LinearMap.comp_apply, Submodule.subtype_apply, a1, a2]
    simp
  · simp only [strace, mul_one, map_sub, tU, tD]
  · intro A B h
    have e1 : LinearMap.trace ℂ W ((pU - pD) * (A * B)) =
        LinearMap.trace ℂ W ((pU - pD) * (B * A)) := by
      calc _ = LinearMap.trace ℂ W (A * ((pU - pD) * B)) := by rw [← mul_assoc, h, mul_assoc]
        _ = LinearMap.trace ℂ W (((pU - pD) * B) * A) := LinearMap.trace_mul_comm ℂ _ _
        _ = _ := by rw [mul_assoc]
    simp only [strace, mul_sub, map_sub, e1, sub_self]
  · intro A B h
    have e2 : LinearMap.trace ℂ W ((pU - pD) * (A * B)) =
        - LinearMap.trace ℂ W ((pU - pD) * (B * A)) := by
      calc _ = - LinearMap.trace ℂ W (A * ((pU - pD) * B)) := by
            rw [← mul_assoc, h, neg_mul, mul_assoc, map_neg]
        _ = - LinearMap.trace ℂ W (((pU - pD) * B) * A) := by rw [LinearMap.trace_mul_comm]
        _ = _ := by rw [mul_assoc]
    simp only [strace, mul_add, map_add, e2, neg_add_cancel]

end SB333880

open SB333880 in
theorem OMA.solution : type_of% @OMA.S_mo_333880.main := by
  intro H V _ _ _ _ E O ρ μ hc hE hO W U D
  refine ⟨fun x => memW ρ μ x, split E O ρ μ hc hE hO, fun hfin => ?_⟩
  exact superP U D (split E O ρ μ hc hE hO)
