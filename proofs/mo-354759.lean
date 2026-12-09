import OMAStatements.S_mo_354759
import Mathlib

open OMA.S_mo_354759

private def f : G → G
  | .a j => .a (3 * j)
  | .xa j => .xa (3 * j - 1)
private def alpha : MulAut G :=
  { toFun := f
    invFun := fun g => f (f (f g))
    left_inv := by decide
    right_inv := by decide
    map_mul' := by decide }
private def rho (b : B) : MulAut G :=
  if b = 1 then 1 else alpha

theorem OMA.solution : type_of% @OMA.S_mo_354759.main := by
  refine ⟨rho, ?_, ?_, ?_⟩
  · simp [rho]
  · decide
  · rintro ⟨X, hX, i, p, hi, hp, hex, hband⟩
    obtain ⟨x, hx⟩ := hp (Multiplicative.ofAdd (1 : ZMod 2))
    obtain ⟨k, hk⟩ := hband x
    let y := (i k)⁻¹ * x
    have pik : p (i k) = 1 := (hex (i k)).2 ⟨k, rfl⟩
    have py : p y = Multiplicative.ofAdd (1 : ZMod 2) := by
      simp [y, pik, hx]
    have hy : ∀ g : G, y * i g * y⁻¹ = i (alpha g) := by
      intro g
      have h := hk g
      rw [hx] at h
      change x * i g * x⁻¹ = i (k * alpha g * k⁻¹) at h
      simp only [map_mul, map_inv] at h
      dsimp [y]
      rw [mul_inv_rev]
      calc
        (i k)⁻¹ * x * i g * (x⁻¹ * ((i k)⁻¹)⁻¹) =
            (i k)⁻¹ * (x * i g * x⁻¹) * i k := by simp [mul_assoc]
        _ = i (alpha g) := by rw [h]; group
    have py2 : p (y * y) = 1 := by rw [map_mul, py]; decide
    obtain ⟨w, hw⟩ := (hex (y * y)).1 py2
    have hfix : alpha w = w := by
      apply hi
      rw [← hy, hw]
      group
    have hsq : ∀ g : G, w * g * w⁻¹ = alpha (alpha g) := by
      intro g
      apply hi
      simp only [map_mul, map_inv]
      rw [hw, ← hy, ← hy]
      group
    have obstruction : ∀ w : G,
        (∀ g : G, w * g * w⁻¹ = alpha (alpha g)) → alpha w ≠ w := by decide
    exact obstruction w hsq hfix
