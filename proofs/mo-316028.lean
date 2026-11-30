import OMAStatements.S_mo_316028
import Mathlib

open TensorProduct OMA.S_mo_316028

lemma quot_smul {R : Type*} [CommRing R] (I : Ideal R) {N : Type*} [AddCommGroup N] [Module R N]
    [Module (R ⧸ I) N] [IsScalarTower R (R ⧸ I) N] (s : R) (n : N) :
    (Ideal.Quotient.mk I s) • n = s • n := by
  rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]

lemma compat (R : Type*) [CommRing R] (I : Ideal R) (N P : Type*) [AddCommGroup N] [Module R N]
    [Module (R ⧸ I) N] [IsScalarTower R (R ⧸ I) N] [AddCommGroup P] [Module R P]
    [Module (R ⧸ I) P] [IsScalarTower R (R ⧸ I) P] : CompatibleSMul R (R ⧸ I) N P where
  smul_tmul r m n := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [quot_smul, quot_smul, TensorProduct.smul_tmul]

lemma key (R : Type*) [CommRing R] (I : Ideal R) (M N : Type*) [AddCommGroup M] [Module R M]
    [Module (R ⧸ I) M] [IsScalarTower R (R ⧸ I) M] [AddCommGroup N] [Module R N]
    [Module (R ⧸ I) N] [IsScalarTower R (R ⧸ I) N] (hM : Module.Flat (R ⧸ I) M)
    (g : N →ₗ[R] M) (hg : Function.Injective g) : Function.Injective (g.rTensor M) := by
  letI := compat R I N M
  letI := compat R I M M
  let g' : N →ₗ[R ⧸ I] M :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := by
        intro r n
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
        simp only [RingHom.id_apply]
        rw [quot_smul, quot_smul, g.map_smul] }
  have h1 : Function.Injective (g'.rTensor M) :=
    Module.Flat.rTensor_preserves_injective_linearMap g' hg
  let βN := mapOfCompatibleSMul (R ⧸ I) R ℕ N M
  let γN := mapOfCompatibleSMul R (R ⧸ I) ℕ N M
  let βM := mapOfCompatibleSMul (R ⧸ I) R ℕ M M
  let γM := mapOfCompatibleSMul R (R ⧸ I) ℕ M M
  have hβN : ∀ x, γN (βN x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  have hγM : ∀ x, βM (γM x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  have hcomm : ∀ x, g.rTensor M x = γM (g'.rTensor M (βN x)) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add a b ha hb => rw [map_add, ha, hb, map_add, map_add, map_add]
  intro x y hxy
  rw [hcomm, hcomm] at hxy
  have := congrArg βM hxy
  rw [hγM, hγM] at this
  have := h1 this
  rw [← hβN x, ← hβN y, this]

theorem OMA.solution : type_of% @OMA.S_mo_316028.main := by
  refine ⟨?_, ?_⟩
  · intro R _ I M _ _ _ _ hflat M' _ _ f hf
    have htors : Module.IsTorsionBySet R M' I := by
      intro m a
      apply hf
      rw [map_smul, map_zero, ← quot_smul I, Ideal.Quotient.eq_zero_iff_mem.2 a.2, zero_smul]
    letI := htors.module
    haveI : IsScalarTower R (R ⧸ I) M' := htors.isScalarTower
    exact key R I M M' hflat f hf
  · intro R _ M _ _ hsf ⟨φ, hφ⟩
    rw [Module.Flat.iff_rTensor_injective']
    intro I
    let ψ : I →ₗ[R] M := φ ∘ₗ I.subtype
    have hψ : Function.Injective ψ := hφ.comp Subtype.val_injective
    let P := LinearMap.range ψ
    let e := LinearEquiv.ofInjective ψ hψ
    have hP := hsf P P.subtype Subtype.val_injective
    have h1 : Function.Injective (ψ.rTensor M) := by
      have : ψ = P.subtype ∘ₗ (e : I →ₗ[R] P) := by ext; rfl
      rw [this, LinearMap.rTensor_comp, LinearMap.coe_comp]
      exact hP.comp (LinearEquiv.rTensor M e).injective
    have h2 : ψ.rTensor M = φ.rTensor M ∘ₗ I.subtype.rTensor M := LinearMap.rTensor_comp _ _ _
    rw [h2, LinearMap.coe_comp] at h1
    exact Function.Injective.of_comp h1
