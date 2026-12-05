import OMAStatements.S_mo_324656
import Mathlib

/-!
Only the bijection e ℤ is needed: any two ring maps ℤ → B are equal, so ValuativeRel ℤ would have
at most one element. But on any domain D the relation (b = 0 → a = 0) is valuative; on ℤ itself
and pulled back from ZMod 2 this gives two relations that differ on the pair (1, 2).
-/

theorem OMA.solution : type_of% @OMA.S_mo_324656.main := by
  rintro ⟨B, _, e, -⟩
  let T : (D : Type) → [CommRing D] → [IsDomain D] → ValuativeRel D := fun D _ _ =>
    { vle := fun a b => b = 0 → a = 0
      vle_total := fun x _ => by
        by_cases hx : x = 0
        · exact Or.inl fun _ => hx
        · exact Or.inr fun h => absurd h hx
      vle_trans := fun h1 h2 hz => h1 (h2 hz)
      vle_add := fun h1 h2 hz => by rw [h1 hz, h2 hz, add_zero]
      mul_vle_mul_left := fun h z hyz => by
        rcases mul_eq_zero.mp hyz with hy | hz
        · rw [h hy, zero_mul]
        · rw [hz, mul_zero]
      vle_mul_cancel := fun hz h hy =>
        (mul_eq_zero.mp (h (by rw [hy, zero_mul]))).resolve_right fun h0 => hz fun _ => h0
      not_vle_one_zero := fun h => one_ne_zero (h rfl)
      vle_mul_comm := fun h => by rw [mul_comm]; exact h }
  let v₁ : ValuativeRel ℤ := T ℤ
  let v₂ : ValuativeRel ℤ := OMA.S_mo_324656.pull (Int.castRingHom (ZMod 2)) (T (ZMod 2))
  have h : v₁ = v₂ := (e ℤ).injective (RingHom.ext_int _ _)
  have h12 : v₁.vle 1 2 := fun h2 => absurd h2 two_ne_zero
  have h12' : ¬ v₂.vle 1 2 := by
    intro hv
    have h2 : (Int.castRingHom (ZMod 2)) 2 = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd 2 2).mpr (by norm_num)
    have h0 : (Int.castRingHom (ZMod 2)) 1 = 0 := hv h2
    rw [map_one] at h0
    exact one_ne_zero h0
  exact h12' (h ▸ h12)
