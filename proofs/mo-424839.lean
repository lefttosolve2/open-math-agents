import OMAStatements.S_mo_424839
import Mathlib

/-!
Part 1: Frobenius is x ↦ x ^ p, so invariance gives v x ^ p = v x; for x ≠ 0 the value is a
positive element of a linearly ordered group with zero, and p ≥ 2 forces v x = 1. The converse is
immediate. Part 2: over ZMod 2 the only nonzero element is 1, whose value is 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_424839.main := by
  constructor
  · intro K Γ _ _ p _ _ _ v
    have hfx : ∀ x : K, frobeniusEquiv K p x = x ^ p := fun x => rfl
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    constructor
    · intro h x hx
      have h1 : v x ^ p = v x := by rw [← map_pow, ← hfx]; exact h x
      have h0 : 0 < v x := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hx)
      rcases lt_trichotomy (v x) 1 with hl | he | hg
      · exact absurd h1 (pow_lt_self_of_lt_one₀ h0 hl hp).ne
      · exact he
      · exact absurd h1 (lt_self_pow₀ hg hp).ne'
    · intro h x
      by_cases hx : x = 0
      · rw [hx, map_zero, map_zero]
      · rw [hfx, map_pow, h x hx, one_pow]
  · intro h
    obtain ⟨Γ, _, v, ⟨x, hx, hvx⟩, _⟩ := h (ZMod 2) (RingEquiv.refl _)
    have h2 : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
    exact hvx (by rw [h2 x hx, map_one])
