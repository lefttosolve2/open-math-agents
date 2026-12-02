import OMAStatements.S_mo_384907
import Mathlib

namespace OMA.P384907

variable {G : Type*} [Group G] {A : Type*} [AddCommGroup A]

lemma Tlem (β : G → G → A) (hC : ∀ s t r, β s t + β (s * t) r = β s (t * r) + β t r)
    (h1 : ∀ s, β 1 s = 0) (h2 : ∀ s, β s 1 = 0) (g u v : G) :
    β (g * u * g⁻¹) (g * v * g⁻¹) + (β g u + β (g * u) g⁻¹ - β g g⁻¹)
      + (β g v + β (g * v) g⁻¹ - β g g⁻¹)
      = β u v + (β g (u * v) + β (g * (u * v)) g⁻¹ - β g g⁻¹) := by
  have C' : ∀ s t r a b : G, s * t = a → t * r = b → β s t + β a r = β s b + β t r := by
    intro s t r a b ha hb; subst ha; subst hb; exact hC s t r
  have i0 := C' (g) (g⁻¹) (g * u * g⁻¹) 1 (u * g⁻¹) (by group) (by group)
  have i1 := C' (g) (u) (g⁻¹) (g * u) (u * g⁻¹) (by group) (by group)
  have i2 := C' (g⁻¹) (g * u * g⁻¹) (g * v * g⁻¹) (u * g⁻¹) (g * u * v * g⁻¹) (by group) (by group)
  have i3 := C' (g) (g⁻¹) (g * u * v * g⁻¹) 1 (u * v * g⁻¹) (by group) (by group)
  have i4 := C' (g) (u * v) (g⁻¹) (g * u * v) (u * v * g⁻¹) (by group) (by group)
  have i5 := C' (g) (g⁻¹) (g * v * g⁻¹) 1 (v * g⁻¹) (by group) (by group)
  have i6 := C' (g) (v) (g⁻¹) (g * v) (v * g⁻¹) (by group) (by group)
  have i7 := C' (u) (g⁻¹) (g * v * g⁻¹) (u * g⁻¹) (v * g⁻¹) (by group) (by group)
  have i8 := C' (u) (v) (g⁻¹) (u * v) (v * g⁻¹) (by group) (by group)
  simp only [mul_assoc, h1, h2] at i0 i1 i2 i3 i4 i5 i6 i7 i8 ⊢
  linear_combination (norm := abel_nf) (-1:ℤ) • i0 + (1:ℤ) • i1 + (-1:ℤ) • i2 + (1:ℤ) • i3 + (-1:ℤ) • i4 + (-1:ℤ) • i5 + (1:ℤ) • i6 + (1:ℤ) • i7 + (-1:ℤ) • i8

end OMA.P384907

theorem OMA.solution : type_of% @OMA.S_mo_384907.main := by
  intro k _ _ G _ α hC hN a g ha x hx
  let β : G → G → Additive kˣ := fun s t => Additive.ofMul (α s t)
  have hC' : ∀ s t r, β s t + β (s * t) r = β s (t * r) + β t r := by
    intro s t r
    show Additive.ofMul (α s t) + Additive.ofMul (α (s * t) r) =
      Additive.ofMul (α s (t * r)) + Additive.ofMul (α t r)
    rw [← ofMul_mul, ← ofMul_mul, hC s t r]
  have h1 : ∀ s, β 1 s = 0 := by
    intro s
    show Additive.ofMul (α 1 s) = 0
    rw [(hN s).1]; rfl
  have h2 : ∀ s, β s 1 = 0 := by
    intro s
    show Additive.ofMul (α s 1) = 0
    rw [(hN s).2]; rfl
  have hy : (g⁻¹ * x * g) * a = a * (g⁻¹ * x * g) := by
    have : g⁻¹ * (x * (g * a * g⁻¹)) * g = g⁻¹ * ((g * a * g⁻¹) * x) * g := by rw [hx]
    calc (g⁻¹ * x * g) * a = g⁻¹ * (x * (g * a * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * a * g⁻¹) * x) * g := this
      _ = a * (g⁻¹ * x * g) := by group
  have hy' : β (g⁻¹ * x * g) a = β a (g⁻¹ * x * g) := by
    show Additive.ofMul (α (g⁻¹ * x * g) a) = Additive.ofMul (α a (g⁻¹ * x * g))
    rw [ha _ hy]
  have T1 := OMA.P384907.Tlem β hC' h1 h2 g (g⁻¹ * x * g) a
  have T2 := OMA.P384907.Tlem β hC' h1 h2 g a (g⁻¹ * x * g)
  have e : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
  rw [e] at T1 T2
  rw [hy] at T1
  have : β x (g * a * g⁻¹) = β (g * a * g⁻¹) x := by
    linear_combination (norm := abel_nf) T1 - T2 + (1 : ℤ) • hy'
  exact Additive.ofMul.injective this
