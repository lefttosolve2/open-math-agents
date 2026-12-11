import OMAStatements.S_mo_249816
import Mathlib

-- Problem: mo-249816
-- Upstream: https://mathoverflow.net/questions/249816
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped TensorProduct
noncomputable section


end

namespace OMA.Aux_mo_249816

noncomputable section

open OMA.S_mo_249816
open scoped OMA.S_mo_249816 Pointwise

variable {V : Type*} [LieRing V] [LieAlgebra F V]

local instance : IsScalarTower O F V := IsScalarTower.restrictScalars O F V

def restrict (T : LieSubalgebra F V) : LieSubalgebra O V where
  toSubmodule := T.toSubmodule.restrictScalars O
  lie_mem' := T.lie_mem

def restrictEquiv (T : LieSubalgebra F V) : restrict T ≃ₗ⁅ℤ⁆ T where
  toFun x := ⟨x, x.property⟩
  invFun x := ⟨x, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := rfl

theorem restrict_solvable (T : LieSubalgebra F V) :
    LieAlgebra.IsSolvable (restrict T) ↔ LieAlgebra.IsSolvable T :=
  LieAlgebra.solvable_iff_equiv_solvable (restrictEquiv T)

def extendLinear (S : LieSubalgebra O V) : F ⊗[O] S →ₗ[F] V :=
  TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.id : F →ₗ[F] F).smulRight S.incl.toLinearMap)

theorem extendLinear_tmul (S : LieSubalgebra O V) (a : F) (x : S) :
    extendLinear S (a ⊗ₜ[O] x) = a • (x : V) := rfl

def extend (S : LieSubalgebra O V) : F ⊗[O] S →ₗ⁅F⁆ V where
  toLinearMap := extendLinear S
  map_lie' := by
    intro x y
    change extendLinear S ⁅x, y⁆ = ⁅extendLinear S x, extendLinear S y⁆
    induction x using TensorProduct.induction_on with
    | zero =>
      erw [zero_lie (L := F ⊗[O] S) y]
      simp only [map_zero, zero_lie]
    | add x z hx hz =>
      erw [add_lie x z y]
      rw [map_add, hx, hz, map_add, add_lie]
    | tmul a x =>
      induction y using TensorProduct.induction_on with
      | zero =>
        erw [lie_zero (a ⊗ₜ[O] x)]
        simp only [map_zero, lie_zero]
      | add y z hy hz =>
        erw [lie_add (a ⊗ₜ[O] x) y z]
        rw [map_add, hy, hz, map_add, lie_add]
      | tmul b y =>
        rw [LieAlgebra.ExtendScalars.bracket_tmul, extendLinear_tmul,
          extendLinear_tmul, extendLinear_tmul, smul_lie, lie_smul, mul_smul]
        rfl

theorem extend_tmul (S : LieSubalgebra O V) (a : F) (x : S) :
    extend S (a ⊗ₜ[O] x) = a • (x : V) := rfl

theorem subset_fieldSpan (S : LieSubalgebra O V) :
    (S : Set V) ⊆ fieldSpan S := LieSubalgebra.subset_lieSpan

theorem extend_range (S : LieSubalgebra O V) : (extend S).range = fieldSpan S := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a y =>
      change extend S (a ⊗ₜ[O] y) ∈ fieldSpan S
      rw [extend_tmul]
      exact (fieldSpan S).smul_mem a (subset_fieldSpan S y.property)
    | add x y hx hy =>
      rw [map_add]
      exact (fieldSpan S).add_mem hx hy
  · apply LieSubalgebra.lieSpan_le.mpr
    intro x hx
    exact ⟨1 ⊗ₜ[O] (⟨x, hx⟩ : S), by
      change extend S (1 ⊗ₜ[O] (⟨x, hx⟩ : S)) = x
      rw [extend_tmul, one_smul]⟩

theorem fieldSpan_submodule (S : LieSubalgebra O V) :
    (fieldSpan S).toSubmodule = Submodule.span F (S : Set V) := by
  apply le_antisymm
  · intro x hx
    change x ∈ fieldSpan S at hx
    rw [← extend_range S] at hx
    obtain ⟨y, rfl⟩ := hx
    change extend S y ∈ _
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a y =>
      rw [extend_tmul]
      exact Submodule.smul_mem _ a (Submodule.subset_span y.property)
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  · exact Submodule.span_le.mpr (subset_fieldSpan S)

theorem fieldSpan_solvable (S : LieSubalgebra O V) :
    LieAlgebra.IsSolvable (fieldSpan S) ↔ LieAlgebra.IsSolvable S := by
  constructor
  · intro h
    have := (restrict_solvable (fieldSpan S)).mpr h
    exact (LieSubalgebra.inclusion_injective
      (show S ≤ restrict (fieldSpan S) from subset_fieldSpan S)).lieAlgebra_isSolvable
  · intro h
    rw [← extend_range S]
    infer_instance

theorem maximal_iff_field (S : LieSubalgebra O V) :
    Maximal (fun T : LieSubalgebra O V => LieAlgebra.IsSolvable T) S ↔
      LieAlgebra.IsSolvable S ∧
        ∀ T : LieSubalgebra F V, LieAlgebra.IsSolvable T →
          (S : Set V) ⊆ T → (T : Set V) ⊆ S := by
  constructor
  · intro h
    refine ⟨h.prop, fun T hT hST => ?_⟩
    exact h.2 ((restrict_solvable T).mpr hT) (show S ≤ restrict T from hST)
  · rintro ⟨hS, h⟩
    refine ⟨hS, fun T hT hST x hx => ?_⟩
    exact h (fieldSpan T) ((fieldSpan_solvable T).mpr hT)
      (fun _ hz => subset_fieldSpan T (hST hz)) (subset_fieldSpan T hx)

theorem uniformizer_ne_zero : algebraMap O F PowerSeries.X ≠ 0 := by
  rw [← map_zero (algebraMap O F)]
  exact HahnSeries.ofPowerSeries_injective.ne PowerSeries.X_ne_zero

theorem finite_maximal_eq_bot (S : LieSubalgebra O V) [Module.Finite O S]
    (h : Maximal (fun T : LieSubalgebra O V => LieAlgebra.IsSolvable T) S) : S = ⊥ := by
  have hclosed : (fieldSpan S : Set V) ⊆ S :=
    (maximal_iff_field S).mp h |>.2 _ ((fieldSpan_solvable S).mpr h.prop) (subset_fieldSpan S)
  have hX : (PowerSeries.X : O) ∈ S.toSubmodule.annihilator.jacobson := by
    apply IsLocalRing.maximalIdeal_le_jacobson
    change ¬ IsUnit (PowerSeries.X : O)
    simp [PowerSeries.isUnit_iff_constantCoeff]
  have hfg : S.toSubmodule.FG := Module.Finite.iff_fg.mp ‹Module.Finite O S›
  have hmul : S.toSubmodule = (PowerSeries.X : O) • S.toSubmodule := by
    apply le_antisymm
    · intro x hx
      let t := algebraMap O F PowerSeries.X
      have hy : t⁻¹ • x ∈ S.toSubmodule :=
        hclosed ((fieldSpan S).smul_mem _ (subset_fieldSpan S hx))
      have heq : (PowerSeries.X : O) • (t⁻¹ • x) = x := by
        change t • (t⁻¹ • x) = x
        rw [← mul_smul, mul_inv_cancel₀ uniformizer_ne_zero, one_smul]
      exact heq ▸ Submodule.smul_mem_pointwise_smul _ _ _ hy
    · rintro x hx
      obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
      exact S.toSubmodule.smul_mem _ hy
  have hbot := Submodule.eq_bot_of_eq_pointwise_smul_of_mem_jacobson_annihilator hfg hmul hX
  exact LieSubalgebra.toSubmodule_injective hbot

def line (x : V) : LieSubalgebra O V where
  toSubmodule := Submodule.span O {x}
  lie_mem' {y z} hy hz := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
    change ⁅(algebraMap O F a) • x, (algebraMap O F b) • x⁆ ∈ Submodule.span O {x}
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    exact Submodule.zero_mem _

theorem line_solvable (x : V) : LieAlgebra.IsSolvable (line x) := by
  have : IsLieAbelian (line x) := ⟨by
    intro y z
    apply Subtype.ext
    change ⁅(y : V), (z : V)⁆ = 0
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp y.property
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp z.property
    rw [← ha, ← hb]
    change ⁅(algebraMap O F a) • x, (algebraMap O F b) • x⁆ = 0
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]⟩
  infer_instance

theorem finite_maximal_iff (S : LieSubalgebra O V) [Module.Finite O S] :
    Maximal (fun T : LieSubalgebra O V => LieAlgebra.IsSolvable T) S ↔ Subsingleton V := by
  constructor
  · intro h
    have hbot := finite_maximal_eq_bot S h
    have hz (x : V) : x = 0 := by
      have hle : line x ≤ S := h.2 (line_solvable x) (hbot.symm ▸ bot_le)
      have hx := hle (show x ∈ line x from Submodule.mem_span_singleton_self x)
      simpa [hbot] using hx
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  · intro h
    have : IsLieAbelian S := ⟨fun _ _ => Subsingleton.elim _ _⟩
    refine ⟨inferInstance, fun T _ _ => ?_⟩
    intro x _
    rw [Subsingleton.elim x (0 : V)]
    exact S.zero_mem

theorem solvable_of_contains_uniformizer {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    (I : LieSubalgebra O (Loop 𝔤))
    (hI : ∀ x : 𝔤, (algebraMap O F PowerSeries.X ⊗ₜ[ℂ] x : Loop 𝔤) ∈ I) :
    LieAlgebra.IsSolvable I ↔ LieAlgebra.IsSolvable (Loop 𝔤) := by
  constructor
  · intro h
    have hall (z : Loop 𝔤) : z ∈ fieldSpan I := by
      induction z using TensorProduct.induction_on with
      | zero => exact (fieldSpan I).zero_mem
      | add x y hx hy => exact (fieldSpan I).add_mem hx hy
      | tmul a x =>
        let t := algebraMap O F PowerSeries.X
        have hmem := (fieldSpan I).smul_mem (a * t⁻¹) (subset_fieldSpan I (hI x))
        change ((a * t⁻¹) * t) ⊗ₜ[ℂ] x ∈ fieldSpan I at hmem
        rwa [mul_assoc, inv_mul_cancel₀ uniformizer_ne_zero, mul_one] at hmem
    have := (fieldSpan_solvable I).mpr h
    exact (show Function.Surjective (fieldSpan I).incl from
      fun z => ⟨⟨z, hall z⟩, rfl⟩).lieAlgebra_isSolvable
  · intro h
    exact (show Function.Injective I.incl from Subtype.val_injective).lieAlgebra_isSolvable

end

end OMA.Aux_mo_249816

open OMA.Aux_mo_249816 OMA.S_mo_249816 in
open scoped OMA.S_mo_249816 in
theorem OMA.solution : type_of% @OMA.S_mo_249816.main := by
  intro 𝔤 _ _
  refine ⟨fun S => ⟨fieldSpan_submodule S, fieldSpan_solvable S, maximal_iff_field S, ?_⟩,
    solvable_of_contains_uniformizer⟩
  intro hfin
  refine ⟨finite_maximal_iff S, fun h T => ?_⟩
  have := (finite_maximal_iff S).mp h
  apply SetLike.ext
  intro x
  rw [Subsingleton.elim x (0 : Loop 𝔤)]
  exact iff_of_true S.zero_mem T.zero_mem
