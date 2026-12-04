import OMAStatements.S_mo_269372

namespace Sol269372
open OMA.S_mo_269372
open TensorProduct WithConv

theorem key (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    (f g : Module.Dual k H) (x : H) :
    (toConv f * toConv g) x = g (regularComponent k H f x) := by
  have hL : (LinearMap.mul' k k ∘ₗ TensorProduct.map f g) =
      g ∘ₗ (TensorProduct.lid k H).toLinearMap ∘ₗ TensorProduct.map f LinearMap.id :=
    TensorProduct.ext' fun a b => by simp
  have := congrArg (fun L : H ⊗[k] H →ₗ[k] k => L (Coalgebra.comul x)) hL
  simpa [regularComponent] using this

theorem sol : ∀ (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] (f : Module.Dual k H),
    (dualCoaction k H f = f ⊗ₜ[k] (1 : H) ↔
      ∀ x, regularComponent k H f x = f x • (1 : H)) ∧
    ((∀ x, regularComponent k H f x = f x • (1 : H)) ↔
      ∀ g : Module.Dual k H, toConv f * toConv g = g 1 • toConv f) := by
  intro k H _ _ _ _ f
  refine ⟨?_, ?_⟩
  · unfold dualCoaction
    rw [LinearEquiv.symm_apply_eq, LinearMap.ext_iff]
    simp [dualTensorHom_apply]
  · constructor
    · intro hR g
      apply WithConv.ext
      apply LinearMap.ext
      intro x
      have h1 := key k H f g x
      rw [hR x] at h1
      have h2 : (toConv f * toConv g).ofConv x = (toConv f * toConv g) x := rfl
      rw [h2, h1]
      simp [mul_comm]
    · intro h x
      rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
      intro φ
      have h1 := key k H f φ x
      rw [h φ] at h1
      have h2 : (φ 1 • toConv f) x = φ 1 * f x := rfl
      rw [h2] at h1
      rw [map_sub, ← h1]
      simp [mul_comm]

end Sol269372

theorem OMA.solution : type_of% @OMA.S_mo_269372.main := Sol269372.sol
