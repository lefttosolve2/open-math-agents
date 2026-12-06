import OMAStatements.S_mo_374419
import Mathlib

open scoped TensorProduct

theorem OMA.phi_exists (A B F H ι : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup F] [Module B F] [Module A F] [IsScalarTower A B F]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι B F)
    [AddCommGroup H] [Module B H] [Module A H] [IsScalarTower A B H] :
    ∃ φ : (F ⊗[B] H) ≃ₗ[A] (ι → H), ∀ f h, φ (f ⊗ₜ[B] h) = fun i => b.repr f i • h := by
  refine ⟨((TensorProduct.comm B F H).trans ((TensorProduct.congr (LinearEquiv.refl B H) b.equivFun).trans
    (TensorProduct.piScalarRight B B H ι))).restrictScalars A, ?_⟩
  intro f h
  ext i
  simp

theorem OMA.solution : type_of% @OMA.S_mo_374419.main := by
  intro A B F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  classical
  let b := Module.Free.chooseBasis B F
  obtain ⟨φ1, h1⟩ := OMA.phi_exists A B F (M →ₗ[A] N) _ b
  obtain ⟨φ2, h2⟩ := OMA.phi_exists A B F N _ b
  let mid : (Module.Free.ChooseBasisIndex B F → (M →ₗ[A] N)) ≃ₗ[A]
      (M →ₗ[A] (Module.Free.ChooseBasisIndex B F → N)) :=
    { toFun := fun g => LinearMap.pi g
      invFun := fun h i => (LinearMap.proj i).comp h
      map_add' := by intro x y; ext; simp
      map_smul' := by intro c x; ext; simp
      left_inv := by intro x; ext; simp
      right_inv := by intro x; ext; simp }
  refine ⟨φ1.trans (mid.trans (LinearEquiv.congrRight φ2.symm)), ?_⟩
  intro f g m
  show φ2.symm ((mid (φ1 (f ⊗ₜ[B] g))) m) = f ⊗ₜ[B] (g m)
  rw [LinearEquiv.symm_apply_eq, h2, h1]
  ext i
  simp [mid]
