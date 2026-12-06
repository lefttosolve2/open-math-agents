import Mathlib
/-! # How do you show that two fiber applications are homotopic?
https://mathoverflow.net/questions/495822

The equivariant infinite-cyclic-cover construction of the mapping-torus map.
We use the period-one additive circle. Smoothness is not needed for the homotopy step.
-/
namespace OMA.S_mo_495822
noncomputable section
variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
def shift (f : M ≃ₜ M) (x : M × ℝ) : M × ℝ := (f x.1, x.2 + 1)
def rel (f : M ≃ₜ M) (x y : M × ℝ) : Prop := y = shift f x
abbrev Torus (f : M ≃ₜ M) := Quot (rel f)
def height (f : M ≃ₜ M) : C(Torus f, AddCircle (1 : ℝ)) where
  toFun := Quot.lift (fun x : M × ℝ => (x.2 : AddCircle (1 : ℝ))) (by
    rintro x _ rfl
    change _ = ((x.2 + 1 : ℝ) : AddCircle (1 : ℝ))
    simp)
  continuous_toFun := continuous_quot_lift _ (by fun_prop)
def descend (f : M ≃ₜ M) (g : N ≃ₜ N) (K : (M × ℝ) ≃ₜ (N × ℝ))
    (h : ∀ x, K (shift f x) = shift g (K x)) : C(Torus f, Torus g) where
  toFun := Quot.lift (fun x => Quot.mk (rel g) (K x)) (by
    rintro x _ rfl
    rw [h]
    exact Quot.sound rfl)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp K.continuous)
theorem main : ∀ (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ M) (g : N ≃ₜ N) (K : (M × ℝ) ≃ₜ (N × ℝ))
    (h : ∀ x, K (shift f x) = shift g (K x)),
    ((height g).comp (descend f g K h)).Homotopic (height f) := by sorry
end
end OMA.S_mo_495822
