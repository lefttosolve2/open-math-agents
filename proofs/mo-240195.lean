import OMAStatements.S_mo_240195
import Mathlib.Tactic

/-!
# Proof of mo-240195

Proves `OMA.S_mo_240195.main`:
1. Given `f : H ≃ₗᵢ[ℂ] H` and `g : K ≃ₗᵢ[ℂ] K`, `TensorProduct.map f.toLinearMap g.toLinearMap`
   preserves the Hilbert tensor product inner product on `H ⊗[ℂ] K` (by bilinearity and
   `TensorProduct.inner_tmul`), yielding a `LinearIsometryEquiv ℂ (H ⊗[ℂ] K) (H ⊗[ℂ] K)`.
2. Extending continuously via `UniformSpace.Completion.map` (and preserving inner products
   by density via `UniformSpace.Completion.induction_on`) yields `τ : G →* (L ≃ₗᵢ[ℂ] L)`.
3. For any `G`-invariant closed submodule `U ≤ L`, `τ g` and `τ g⁻¹` both map `U` into `U`,
   so `τ g` is a bijection on `U` preserving `⟪·, ·⟫_ℂ`.
-/

namespace OMA.Proof.mo_240195

open OMA.S_mo_240195 UniformSpace
open scoped TensorProduct InnerProductSpace

private noncomputable def tensorIso {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (f : H ≃ₗᵢ[ℂ] H) (g : K ≃ₗᵢ[ℂ] K) : (H ⊗[ℂ] K) ≃ₗᵢ[ℂ] (H ⊗[ℂ] K) := by
  let lin : (H ⊗[ℂ] K) ≃ₗ[ℂ] (H ⊗[ℂ] K) :=
    TensorProduct.congr f.toLinearEquiv g.toLinearEquiv
  have hinner : ∀ u v : H ⊗[ℂ] K, ⟪lin u, lin v⟫_ℂ = ⟪u, v⟫_ℂ := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ y₁ =>
        induction v using TensorProduct.induction_on with
        | zero => simp
        | tmul x₂ y₂ =>
            change ⟪f x₁ ⊗ₜ[ℂ] g y₁, f x₂ ⊗ₜ[ℂ] g y₂⟫_ℂ = ⟪x₁ ⊗ₜ[ℂ] y₁, x₂ ⊗ₜ[ℂ] y₂⟫_ℂ
            rw [TensorProduct.inner_tmul, TensorProduct.inner_tmul,
              f.inner_map_map, g.inner_map_map]
        | add v₁ v₂ ih₁ ih₂ =>
            rw [map_add, inner_add_right, inner_add_right, ih₁, ih₂]
    | add u₁ u₂ ih₁ ih₂ =>
        rw [map_add, inner_add_left, inner_add_left, ih₁, ih₂]
  refine { lin with norm_map' := fun u => ?_ }
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner u u]

private noncomputable def completionIso {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e : E ≃ₗᵢ[ℂ] E) : Completion E ≃ₗᵢ[ℂ] Completion E := by
  let f : Completion E → Completion E := Completion.map e
  let g : Completion E → Completion E := Completion.map e.symm
  have huc : UniformContinuous e := e.isometry.uniformContinuous
  have huc_symm : UniformContinuous e.symm := e.symm.isometry.uniformContinuous
  have hadd : ∀ x y : Completion E, f (x + y) = f x + f y := by
    intro x y
    induction x using Completion.induction_on with
    | hp =>
        exact isClosed_eq
          ((Completion.continuous_map (f := e)).comp (continuous_add_const y))
          (((Completion.continuous_map (f := e)).comp continuous_id).add continuous_const)
    | ih a =>
        induction y using Completion.induction_on with
        | hp =>
            exact isClosed_eq
              ((Completion.continuous_map (f := e)).comp (continuous_const_add _))
              (continuous_const.add (Completion.continuous_map (f := e)))
        | ih b =>
            change Completion.map e (↑a + ↑b) = Completion.map e ↑a + Completion.map e ↑b
            rw [← Completion.coe_add, Completion.map_coe huc, Completion.map_coe huc,
              Completion.map_coe huc, map_add, Completion.coe_add]
  have hsmul : ∀ (c : ℂ) (x : Completion E), f (c • x) = c • f x := by
    intro c x
    induction x using Completion.induction_on with
    | hp =>
        exact isClosed_eq
          ((Completion.continuous_map (f := e)).comp (continuous_const_smul c))
          ((continuous_const_smul c).comp (Completion.continuous_map (f := e)))
    | ih a =>
        change Completion.map e (c • (a : Completion E)) = c • Completion.map e ↑a
        rw [← Completion.coe_smul, Completion.map_coe huc, Completion.map_coe huc,
          map_smul, Completion.coe_smul]
  have hfg : ∀ x : Completion E, g (f x) = x := by
    intro x
    induction x using Completion.induction_on with
    | hp =>
        exact isClosed_eq
          ((Completion.continuous_map (f := e.symm)).comp (Completion.continuous_map (f := e)))
          continuous_id
    | ih a =>
        change Completion.map e.symm (Completion.map e ↑a) = ↑a
        rw [Completion.map_coe huc, Completion.map_coe huc_symm, e.symm_apply_apply]
  have hgf : ∀ x : Completion E, f (g x) = x := by
    intro x
    induction x using Completion.induction_on with
    | hp =>
        exact isClosed_eq
          ((Completion.continuous_map (f := e)).comp (Completion.continuous_map (f := e.symm)))
          continuous_id
    | ih a =>
        change Completion.map e (Completion.map e.symm ↑a) = ↑a
        rw [Completion.map_coe huc_symm, Completion.map_coe huc, e.apply_symm_apply]
  have hnorm : ∀ x : Completion E, ‖f x‖ = ‖x‖ := by
    intro x
    induction x using Completion.induction_on with
    | hp =>
        exact isClosed_eq
          (continuous_norm.comp (Completion.continuous_map (f := e)))
          continuous_norm
    | ih a =>
        change ‖Completion.map e (a : Completion E)‖ = ‖(a : Completion E)‖
        rw [Completion.map_coe huc, Completion.norm_coe, Completion.norm_coe, e.norm_map]
  exact
    { toFun := f
      map_add' := hadd
      map_smul' := hsmul
      invFun := g
      left_inv := hfg
      right_inv := hgf
      norm_map' := hnorm }

end OMA.Proof.mo_240195

open OMA.Proof.mo_240195 OMA.S_mo_240195 UniformSpace in
open scoped TensorProduct InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_240195.main := by
  intro G H K _ _ _ _ _ _ _ ρ π L
  let τ : G →* (L ≃ₗᵢ[ℂ] L) :=
    { toFun := fun g => completionIso (tensorIso (ρ g) (π g))
      map_one' := by
        ext x
        dsimp only [completionIso]
        simp only [LinearIsometryEquiv.coe_one, id_eq]
        induction x using Completion.induction_on with
        | hp =>
            exact isClosed_eq
              (Completion.continuous_map (f := tensorIso (ρ 1) (π 1)))
              continuous_id
        | ih a =>
            change Completion.map (tensorIso (ρ 1) (π 1)) (a : L) = a
            have huc := (tensorIso (ρ 1) (π 1)).isometry.uniformContinuous
            rw [Completion.map_coe huc]
            congr 1
            induction a using TensorProduct.induction_on with
            | zero => simp
            | tmul u v =>
                change (ρ 1 u) ⊗ₜ[ℂ] (π 1 v) = u ⊗ₜ[ℂ] v
                simp
            | add a₁ a₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂]
      map_mul' := fun g₁ g₂ => by
        ext x
        dsimp only [completionIso]
        simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]
        induction x using Completion.induction_on with
        | hp =>
            exact isClosed_eq
              (Completion.continuous_map (f := tensorIso (ρ (g₁ * g₂)) (π (g₁ * g₂))))
              ((Completion.continuous_map (f := tensorIso (ρ g₁) (π g₁))).comp
                (Completion.continuous_map (f := tensorIso (ρ g₂) (π g₂))))
        | ih a =>
            have huc12 := (tensorIso (ρ (g₁ * g₂)) (π (g₁ * g₂))).isometry.uniformContinuous
            have huc1 := (tensorIso (ρ g₁) (π g₁)).isometry.uniformContinuous
            have huc2 := (tensorIso (ρ g₂) (π g₂)).isometry.uniformContinuous
            change Completion.map (tensorIso (ρ (g₁ * g₂)) (π (g₁ * g₂))) (a : L) =
              Completion.map (tensorIso (ρ g₁) (π g₁))
                (Completion.map (tensorIso (ρ g₂) (π g₂)) (a : L))
            rw [Completion.map_coe huc12, Completion.map_coe huc2, Completion.map_coe huc1]
            congr 1
            induction a using TensorProduct.induction_on with
            | zero => simp
            | tmul u v =>
                change (ρ (g₁ * g₂) u) ⊗ₜ[ℂ] (π (g₁ * g₂) v) =
                  (ρ g₁ (ρ g₂ u)) ⊗ₜ[ℂ] (π g₁ (π g₂ v))
                simp
            | add a₁ a₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂] }
  refine ⟨τ, ?_, ?_⟩
  · intro g x y
    have huc := (tensorIso (ρ g) (π g)).isometry.uniformContinuous
    change Completion.map (tensorIso (ρ g) (π g)) (↑(x ⊗ₜ[ℂ] y) : L) =
      ↑(ρ g x ⊗ₜ[ℂ] π g y)
    rw [Completion.map_coe huc]
    rfl
  · intro U _ hinv g
    refine ⟨⟨fun x hx => hinv g hx, fun x hx y hy heq => (τ g).injective heq, ?_⟩,
      fun x _ y _ => (τ g).inner_map_map x y⟩
    intro y hy
    refine ⟨τ g⁻¹ y, hinv g⁻¹ hy, ?_⟩
    change (τ g * τ g⁻¹) y = y
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
