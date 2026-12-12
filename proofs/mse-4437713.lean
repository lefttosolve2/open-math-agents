import OMAStatements.S_mse_4437713
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4437713.main := by
  intro 𝕜 V _ _ _ T S hT hS
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    apply ext_inner_right 𝕜
    intro y
    calc inner 𝕜 ((T ∘ₗ S) x) y = inner 𝕜 x ((T ∘ₗ S) y) := h x y
      _ = inner 𝕜 x (T (S y)) := rfl
      _ = inner 𝕜 (T x) (S y) := (hT x (S y)).symm
      _ = inner 𝕜 (S (T x)) y := (hS (T x) y).symm
      _ = inner 𝕜 ((S ∘ₗ T) x) y := rfl
  · intro h x y
    calc inner 𝕜 ((T ∘ₗ S) x) y = inner 𝕜 (T (S x)) y := rfl
      _ = inner 𝕜 (S x) (T y) := hT (S x) y
      _ = inner 𝕜 x (S (T y)) := hS x (T y)
      _ = inner 𝕜 x ((S ∘ₗ T) y) := rfl
      _ = inner 𝕜 x ((T ∘ₗ S) y) := by rw [h]
