import OMAStatements.S_mo_193949
import Mathlib
namespace OMA.X_mo_193949

open scoped TensorProduct
open TensorProduct

section gen
variable (k : Type) [Field k] (A : Type) [CommRing A] [Bialgebra k A]

noncomputable def θ (F : Type) [Field F] [Algebra k F] :
    (F ⊗[k] A) ⊗[F] (F ⊗[k] A) ≃ₗ[F] F ⊗[k] (A ⊗[k] A) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange k F F (F ⊗[k] A) A).trans
    (TensorProduct.AlgebraTensorModule.assoc k k F F A A)

theorem θ_tmul (F : Type) [Field F] [Algebra k F] (c c' : F) (a a' : A) :
    θ k A F ((c ⊗ₜ a) ⊗ₜ (c' ⊗ₜ a')) = (c' * c) ⊗ₜ (a ⊗ₜ a') := by
  simp [θ, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, smul_tmul', smul_eq_mul]


theorem θ_comul (F : Type) [Field F] [Algebra k F] (c : F) (a : A) :
    θ k A F (Coalgebra.comul (R := F) (c ⊗ₜ[k] a)) = c ⊗ₜ Coalgebra.comul (R := k) a := by
  rw [TensorProduct.comul_tmul]
  have hc : Coalgebra.comul (R := F) c = (1 : F) ⊗ₜ[F] c := rfl
  rw [hc]
  induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | tmul a1 a2 =>
    simp [θ_tmul]
  | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy, tmul_add]

variable (K L : Type) [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
  [IsScalarTower k K L]

noncomputable def ι : K ⊗[k] A →ₐ[K] L ⊗[k] A :=
  Algebra.TensorProduct.map (Algebra.ofId K L) (AlgHom.id k A)

theorem ι_inj : Function.Injective (ι k A K L) := by
  have h := Module.Flat.rTensor_preserves_injective_linearMap (M := A)
    ((Algebra.ofId K L).toLinearMap.restrictScalars k) (algebraMap K L).injective
  exact h

noncomputable def jj : (K ⊗[k] A) ⊗[K] (K ⊗[k] A) →ₗ[k] (L ⊗[k] A) ⊗[L] (L ⊗[k] A) :=
  ((θ k A L).symm.toLinearMap.restrictScalars k) ∘ₗ
    (LinearMap.rTensor (A ⊗[k] A) ((Algebra.ofId K L).toLinearMap.restrictScalars k)) ∘ₗ
    ((θ k A K).toLinearMap.restrictScalars k)

theorem jj_inj : Function.Injective (jj k A K L) := by
  have h := Module.Flat.rTensor_preserves_injective_linearMap (M := A ⊗[k] A)
    ((Algebra.ofId K L).toLinearMap.restrictScalars k) (algebraMap K L).injective
  intro x y hxy
  simp only [jj, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe] at hxy
  exact (θ k A K).injective (h ((θ k A L).symm.injective hxy))


theorem jj_tmul (x y : K ⊗[k] A) : jj k A K L (x ⊗ₜ y) = ι k A K L x ⊗ₜ ι k A K L y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x1 x2 h1 h2 => rw [add_tmul, map_add, h1, h2, map_add, add_tmul]
  | tmul c a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y1 y2 h1 h2 => rw [tmul_add, map_add, h1, h2, map_add, tmul_add]
    | tmul c' a' =>
      simp only [jj, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
        LinearEquiv.coe_coe, θ_tmul, LinearMap.rTensor_tmul]
      rw [LinearEquiv.symm_apply_eq]
      simp [ι, θ_tmul]

theorem jj_comul (x : K ⊗[k] A) :
    jj k A K L (Coalgebra.comul (R := K) x) = Coalgebra.comul (R := L) (ι k A K L x) := by
  simp only [jj, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe]
  rw [LinearEquiv.symm_apply_eq]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x1 x2 h1 h2 => rw [map_add, map_add, map_add, h1, h2, map_add, map_add, map_add]
  | tmul c a =>
    have hι : ι k A K L (c ⊗ₜ a) = (algebraMap K L c) ⊗ₜ a := by simp [ι]
    rw [θ_comul, hι, θ_comul]
    simp


theorem ι_counit (x : K ⊗[k] A) :
    algebraMap K L (Coalgebra.counit (R := K) x) = Coalgebra.counit (R := L) (ι k A K L x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x1 x2 h1 h2 => rw [map_add, map_add, h1, h2, map_add, map_add]
  | tmul c a =>
    have hι : ι k A K L (c ⊗ₜ a) = (algebraMap K L c) ⊗ₜ a := by simp [ι]
    rw [hι, TensorProduct.counit_tmul, TensorProduct.counit_tmul]
    simp [Algebra.smul_def, IsScalarTower.algebraMap_apply k K L]

end gen

theorem descend {K X Y Z : Type*} [CommRing K] [Semiring X] [Semiring Y] [Semiring Z]
    [Algebra K X] [Algebra K Y] [Algebra K Z] (i : Y →ₐ[K] Z) (hi : Function.Injective i)
    (f : X →ₐ[K] Z) (h : ∀ x, f x ∈ i.range) : ∃ g : X →ₐ[K] Y, ∀ x, i (g x) = f x :=
  ⟨((AlgEquiv.ofInjective i hi).symm : _ →ₐ[K] _).comp (f.codRestrict _ h), fun x => by
    have := AlgEquiv.ofInjective_apply i hi ((AlgEquiv.ofInjective i hi).symm (f.codRestrict _ h x))
    simp only [AlgEquiv.apply_symm_apply] at this
    exact this.symm⟩

section half
variable {k : Type} [Field k] {L : Type} [Field L] [Algebra k L]
  (A B : Type) [CommRing A] [CommRing B] [Bialgebra k A] [Bialgebra k B]

theorem cover (x : L ⊗[k] B) : ∃ T : Finset L, ∀ K : IntermediateField k L,
    (T : Set L) ⊆ K → x ∈ (ι k B K L).range := by
  classical
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun K _ => Subalgebra.zero_mem _⟩
  | tmul l b =>
    refine ⟨{l}, fun K hK => ⟨⟨l, hK (by simp)⟩ ⊗ₜ b, ?_⟩⟩
    simp [ι]
  | add x y hx hy =>
    obtain ⟨T1, h1⟩ := hx
    obtain ⟨T2, h2⟩ := hy
    refine ⟨T1 ∪ T2, fun K hK => Subalgebra.add_mem _ (h1 K ?_) (h2 K ?_)⟩
    · exact fun z hz => hK (by simp [hz])
    · exact fun z hz => hK (by simp [hz])

theorem half [Algebra.FiniteType k A] (φ : L ⊗[k] A →ₐ[L] L ⊗[k] B) :
    ∃ T : Finset L, ∀ K : IntermediateField k L, (T : Set L) ⊆ K →
      ∀ x : K ⊗[k] A, φ (ι k A K L x) ∈ (ι k B K L).range := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  choose T hT using fun a : A => cover B (φ (1 ⊗ₜ a))
  refine ⟨s.biUnion T, fun K hK => ?_⟩
  let fA : A →ₐ[k] L ⊗[k] B := (φ.restrictScalars k).comp Algebra.TensorProduct.includeRight
  have h1 : ∀ a : A, φ (1 ⊗ₜ a) ∈ (ι k B K L).range := by
    have hle : Algebra.adjoin k (s : Set A) ≤
        Subalgebra.comap fA ((ι k B K L).range.restrictScalars k) := by
      rw [Algebra.adjoin_le_iff]
      intro a ha
      refine hT a K (fun z hz => hK ?_)
      rw [Finset.coe_biUnion]
      exact Set.mem_biUnion ha hz
    intro a
    have : a ∈ Subalgebra.comap fA ((ι k B K L).range.restrictScalars k) :=
      hle (hs ▸ Algebra.mem_top)
    exact this
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add]; exact Subalgebra.add_mem _ hx hy
  | tmul c a =>
    have hι : ι k A K L (c ⊗ₜ a) = (algebraMap K L c) • ((1 : L) ⊗ₜ[k] a) := by
      simp [ι, TensorProduct.smul_tmul']
    rw [hι, map_smul]
    have e : (algebraMap K L c) • φ (1 ⊗ₜ a) = c • φ (1 ⊗ₜ a) := algebraMap_smul L c _
    rw [e]
    exact Subalgebra.smul_mem _ (h1 a) c

end half

section asm
variable (k : Type) [Field k] (A B : Type) [CommRing A] [CommRing B] [Bialgebra k A]
  [Bialgebra k B] (K L : Type) [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
  [IsScalarTower k K L]

theorem assemble (φ : L ⊗[k] A ≃ₐc[L] L ⊗[k] B)
    (hA : ∀ x, φ (ι k A K L x) ∈ (ι k B K L).range)
    (hB : ∀ x, φ.symm (ι k B K L x) ∈ (ι k A K L).range) :
    Nonempty ((K ⊗[k] A) ≃ₐc[K] (K ⊗[k] B)) := by
  let φa : L ⊗[k] A →ₐ[L] L ⊗[k] B := AlgHomClass.toAlgHom φ
  let φb : L ⊗[k] B →ₐ[L] L ⊗[k] A := AlgHomClass.toAlgHom φ.symm
  obtain ⟨ψ, hψ1⟩ := descend (ι k B K L) (ι_inj k B K L)
    ((φa.restrictScalars K).comp (ι k A K L)) hA
  obtain ⟨ψ', hψ1'⟩ := descend (ι k A K L) (ι_inj k A K L)
    ((φb.restrictScalars K).comp (ι k B K L)) hB
  have hψ : ∀ x, ι k B K L (ψ x) = φ (ι k A K L x) := fun x => (hψ1 x).trans rfl
  have hψ' : ∀ x, ι k A K L (ψ' x) = φ.symm (ι k B K L x) := fun x => (hψ1' x).trans rfl
  have h1 : ∀ x, ψ' (ψ x) = x := fun x => ι_inj k A K L (by
    rw [hψ', hψ]
    exact φ.symm_apply_apply _)
  have h2 : ∀ x, ψ (ψ' x) = x := fun x => ι_inj k B K L (by
    rw [hψ, hψ']
    exact φ.apply_symm_apply _)
  obtain ⟨e, he⟩ : ∃ e : K ⊗[k] A ≃ₐ[K] K ⊗[k] B, e.toAlgHom = ψ :=
    ⟨AlgEquiv.ofAlgHom ψ ψ' (AlgHom.ext h2) (AlgHom.ext h1), rfl⟩
  have hmap : ∀ z, jj k B K L (Algebra.TensorProduct.map ψ ψ z) =
      TensorProduct.map (φ : L ⊗[k] A →ₗ[L] L ⊗[k] B)
        (φ : L ⊗[k] A →ₗ[L] L ⊗[k] B) (jj k A K L z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      have e1 : Algebra.TensorProduct.map ψ ψ (x + y) =
          Algebra.TensorProduct.map ψ ψ x + Algebra.TensorProduct.map ψ ψ y :=
        (Algebra.TensorProduct.map ψ ψ).toLinearMap.map_add x y
      rw [e1, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, hx, hy]
    | tmul x y =>
      rw [Algebra.TensorProduct.map_tmul, jj_tmul, jj_tmul, hψ, hψ, TensorProduct.map_tmul]
      rfl
  refine ⟨BialgEquiv.ofAlgEquiv e ?_ ?_⟩
  · refine AlgHom.ext fun x => ?_
    rw [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, Bialgebra.counitAlgHom_apply, he]
    apply (algebraMap K L).injective
    rw [ι_counit, ι_counit, hψ]
    exact CoalgHomClass.counit_comp_apply φ _
  · refine AlgHom.ext fun x => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      Bialgebra.comulAlgHom_apply, he]
    apply jj_inj k B K L
    rw [hmap, jj_comul, jj_comul, hψ]
    exact CoalgHomClass.map_comp_comul_apply φ _

end asm

end OMA.X_mo_193949

open OMA.X_mo_193949 TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_193949.main := by
  intro k _ A B _ _ _ _ hA hB hφ
  obtain ⟨φ⟩ := hφ
  classical
  obtain ⟨T1, hT1⟩ := half A B (AlgHomClass.toAlgHom φ)
  obtain ⟨T2, hT2⟩ := half B A (AlgHomClass.toAlgHom φ.symm)
  let K := IntermediateField.adjoin k ((T1 ∪ T2 : Finset (AlgebraicClosure k)) :
    Set (AlgebraicClosure k))
  have hK1 : (T1 : Set (AlgebraicClosure k)) ⊆ K := fun z hz =>
    IntermediateField.subset_adjoin _ _ (by simp [hz])
  have hK2 : (T2 : Set (AlgebraicClosure k)) ⊆ K := fun z hz =>
    IntermediateField.subset_adjoin _ _ (by simp [hz])
  refine ⟨K, ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  exact assemble k A B K (AlgebraicClosure k) φ (hT1 K hK1) (hT2 K hK2)
