import OMAStatements.S_mo_450223
import Mathlib

-- Credit: @Oceanswave

/-!
# Square Discriminant of `j = 0` Elliptic Curves over `𝔽_q` (`q ≡ 1 mod 3`)

Proves `IsSquare (-432 : F)` for every finite field `F` with `|F| ≡ 1 (mod 3)`:
since `3 ∣ |Fˣ|`, Cauchy's theorem produces a primitive cube root of unity `β ∈ Fˣ`
with `β² + β + 1 = 0` (the GLV endomorphism eigenvalue on `j = 0` curves `y² = x³ + b`).
Then `(2β + 1)² = 4(β² + β) + 1 = -3`, so `-432 = (12 * (2β + 1))²` unconditionally
in every characteristic.
-/

namespace OMA.Whitepaper_Mo450223

private lemma main_proof : type_of% @OMA.S_mo_450223.main := by
  intro F _ _ hmod
  classical
  have hcard : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  have h3dvd : 3 ∣ Fintype.card Fˣ := by
    rw [hcard]
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h3dvd
  let β : F := (u : F)
  have hβ3 : β ^ 3 = 1 := by
    have hu3 : u ^ 3 = 1 := by
      rw [← hu]
      exact pow_orderOf_eq_one u
    dsimp only [β]
    rw [← Units.val_pow_eq_pow_val, hu3, Units.val_one]
  have hβne : β ≠ 1 := by
    intro h1
    have hu1 : u = 1 := Units.ext h1
    rw [hu1, orderOf_one] at hu
    omega
  have hpoly : β ^ 2 + β + 1 = 0 := by
    have hfac : (β - 1) * (β ^ 2 + β + 1) = 0 := by
      calc
        (β - 1) * (β ^ 2 + β + 1) = β ^ 3 - 1 := by ring
        _ = 1 - 1 := by rw [hβ3]
        _ = 0 := sub_self 1
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hβne)
  refine ⟨12 * (2 * β + 1), ?_⟩
  have hsq : (12 * (2 * β + 1)) * (12 * (2 * β + 1)) =
      -432 + 576 * (β ^ 2 + β + 1) := by ring
  rw [hsq, hpoly, mul_zero, add_zero]

end OMA.Whitepaper_Mo450223

theorem OMA.solution : type_of% @OMA.S_mo_450223.main :=
  OMA.Whitepaper_Mo450223.main_proof
