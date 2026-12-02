import OMAStatements.S_mo_450223
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450223.main := by
  intro F _ _ h
  classical
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := Fˣ) 3 (by
    rw [Fintype.card_units]
    omega)
  let z : F := u.val
  have hz₃ : z ^ 3 = 1 := by
    have hp : u ^ 3 = 1 := by rw [← hu, pow_orderOf_eq_one]
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hp
  have hz₁ : z ≠ 1 := by
    intro he
    have hh : u = 1 := Units.ext he
    simp [hh] at hu
  have hf : (z - 1) * (z ^ 2 + z + 1) = 0 := by linear_combination hz₃
  have hsq : z ^ 2 + z + 1 = 0 := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hz₁)
  refine ⟨12 * (2 * z + 1), ?_⟩
  linear_combination -576 * hsq
