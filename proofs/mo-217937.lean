import OMAStatements.S_mo_217937

/-!
Proof. Fix an `F`-basis `b` of the finite extension `E` and let
`Φ : E ⊗[F] M ≃ₗ[F] (ι →₀ M)` be the coordinate isomorphism `∑ b i ⊗ m i ↦ (m i)`.
It is natural in `M`: `Φ (φ.lTensor E y) i = φ (Φ y i)` for every `F`-linear `φ`.

Given an `E`-linear, `G`-equivariant `f : E ⊗ V → E ⊗ W`, put
`f_i v := Φ (f (1 ⊗ v)) i`. Each `f_i : V → W` is `F`-linear, and it is `G`-equivariant
because `f (1 ⊗ ρ g v) = (σ g).baseChange E (f (1 ⊗ v))` and naturality of `Φ`.
So `f_i ∈ homSpace ρ σ`, and `z := Φ⁻¹ (f_i)_i` satisfies the required identity
(check coordinates with `Φ` and naturality for `evalAt v`).
Uniqueness: any `z` with the property has `(Φ z i) v = Φ (f (1 ⊗ v)) i` for all `i, v`
(naturality again), so `Φ z` and hence `z` is determined.
No smoothness or admissibility is needed; only `[E : F] < ∞`.
-/

open scoped TensorProduct

namespace OMA.S_mo_217937

theorem coord_lTensor {F E M N ι : Type} [Field F] [Field E] [Algebra F E] [DecidableEq ι]
    (b : Module.Basis ι F E)
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N] (φ : M →ₗ[F] N)
    (y : E ⊗[F] M) (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft b (φ.lTensor E y) i =
      φ (TensorProduct.equivFinsuppOfBasisLeft b y i) := by
  induction y with
  | zero => simp
  | tmul a m => simp
  | add x y hx hy => simp [map_add, hx, hy]

end OMA.S_mo_217937

theorem OMA.solution : type_of% @OMA.S_mo_217937.main := by
  intro F E G V W _ _ _ _ _ _ _ _ _ ρ σ f hf
  classical
  let b := Module.finBasis F E
  let ΦW := TensorProduct.equivFinsuppOfBasisLeft (M := E) (N := W) b
  let ΦH := TensorProduct.equivFinsuppOfBasisLeft (M := E) (N := OMA.S_mo_217937.homSpace ρ σ) b
  let fi : Fin (Module.finrank F E) → V →ₗ[F] W := fun i =>
    (Finsupp.lapply i) ∘ₗ ΦW.toLinearMap ∘ₗ (f.restrictScalars F) ∘ₗ
      (TensorProduct.mk F E V 1)
  have hfi : ∀ i v, fi i v = ΦW (f (1 ⊗ₜ[F] v)) i := fun i v => rfl
  have hmem : ∀ i, fi i ∈ OMA.S_mo_217937.homSpace ρ σ := by
    intro i g v
    rw [hfi, hfi]
    have h1 : (1 : E) ⊗ₜ[F] (ρ g v) = (ρ g).baseChange E (1 ⊗ₜ[F] v) := by
      simp [LinearMap.baseChange_tmul]
    rw [h1, hf, ← OMA.S_mo_217937.coord_lTensor b (σ g)]
    rfl
  let h : Fin (Module.finrank F E) → OMA.S_mo_217937.homSpace ρ σ := fun i => ⟨fi i, hmem i⟩
  have key : ∀ z : E ⊗[F] OMA.S_mo_217937.homSpace ρ σ,
      (∀ v, (OMA.S_mo_217937.evalAt ρ σ v).lTensor E z = f (1 ⊗ₜ[F] v)) →
      ∀ i v, (ΦH z i).val v = ΦW (f (1 ⊗ₜ[F] v)) i := by
    intro z hz i v
    rw [← hz v, OMA.S_mo_217937.coord_lTensor b (OMA.S_mo_217937.evalAt ρ σ v) z i]
    rfl
  refine ⟨ΦH.symm (Finsupp.equivFunOnFinite.symm h), ?_, ?_⟩
  · intro v
    apply ΦW.injective
    ext i
    rw [OMA.S_mo_217937.coord_lTensor b (OMA.S_mo_217937.evalAt ρ σ v), LinearEquiv.apply_symm_apply]
    rfl
  · intro z hz
    apply ΦH.injective
    ext i v
    rw [LinearEquiv.apply_symm_apply, key z hz i v]
    rfl
