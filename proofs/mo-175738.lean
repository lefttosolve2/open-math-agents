import OMAStatements.S_mo_175738
import Mathlib

/-!
# Proof of MO 175738: Unique order-2 element fixed by automorphisms of ZMod 4 × ZMod 2

Every `f : (ZMod 4 × ZMod 2) ≃+ (ZMod 4 × ZMod 2)` maps `(1, 0)` to some `(a, b)` with
`f (2, 0) = (a + a, b + b) ≠ (0, 0)`. Since `b + b = 0` in `ZMod 2`, `a + a ≠ 0` in `ZMod 4`,
forcing `a + a = 2` and hence `f (2, 0) = (2, 0)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_175738.main := by
  intro f
  let a : ZMod 4 := (f (1, 0)).1
  let b : ZMod 2 := (f (1, 0)).2
  have h2 : f (2, 0) = (a + a, b + b) := by
    have h12 : ((2 : ZMod 4), (0 : ZMod 2)) = (1, 0) + (1, 0) := by decide
    rw [h12, map_add]
    ext <;> rfl
  have hne0 : f (2, 0) ≠ (0, 0) := by
    intro h0
    have hinj : ((2 : ZMod 4), (0 : ZMod 2)) = (0, 0) :=
      f.injective (h0.trans f.map_zero.symm)
    exact (by decide : ((2 : ZMod 4), (0 : ZMod 2)) ≠ (0, 0)) hinj
  have hb0 : ∀ y : ZMod 2, y + y = 0 := by decide
  have ha2 : ∀ x : ZMod 4, x + x ≠ 0 → x + x = 2 := by decide
  rw [hb0 b] at h2
  rw [h2] at hne0 ⊢
  have ha_ne : a + a ≠ 0 := fun h => hne0 (by simp [h])
  rw [ha2 a ha_ne]
