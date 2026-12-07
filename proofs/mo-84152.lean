import OMAStatements.S_mo_84152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_84152.main := by
  intro q a hq hnot
  have := Fact.mk hq
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have desc : ∀ N : ℕ, ∀ X Y D : ℤ, D.natAbs = N → D ≠ 0 → Y ^ 2 ≠ q * X ^ 2 + a * D ^ 2 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro X Y D hN hD h
      by_cases hqD : (q : ℤ) ∣ D
      · have hqY : (q : ℤ) ∣ Y := by
          have : (q : ℤ) ∣ Y ^ 2 := by
            rw [h]
            exact dvd_add (dvd_mul_right _ _) (Dvd.dvd.mul_left (dvd_pow hqD two_ne_zero) _)
          exact hqp.dvd_of_dvd_pow this
        obtain ⟨Y', rfl⟩ := hqY
        obtain ⟨D', rfl⟩ := hqD
        have hqX : (q : ℤ) ∣ X := by
          have e : (q : ℤ) * (q * Y' ^ 2) = (q : ℤ) * (X ^ 2 + q * a * D' ^ 2) := by
            linear_combination h
          have h' := mul_left_cancel₀ hq0 e
          have : (q : ℤ) ∣ X ^ 2 := ⟨Y' ^ 2 - a * D' ^ 2, by linear_combination -h'⟩
          exact hqp.dvd_of_dvd_pow this
        obtain ⟨X', rfl⟩ := hqX
        have hD' : D' ≠ 0 := by
          rintro rfl
          simp at hD
        have hlt : D'.natAbs < N := by
          rw [← hN, Int.natAbs_mul, Int.natAbs_natCast]
          have h1 : 1 < q := hq.one_lt
          have h2 : 0 < D'.natAbs := Int.natAbs_pos.2 hD'
          nlinarith
        refine ih D'.natAbs hlt X' Y' D' rfl hD' ?_
        have e : ((q : ℤ) ^ 2) * (Y' ^ 2 - (q * X' ^ 2 + a * D' ^ 2)) = 0 := by
          linear_combination h
        rcases mul_eq_zero.1 e with h3 | h3
        · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h3) hq0
        · exact sub_eq_zero.1 h3
      · apply hnot
        have hDq : (D : ZMod q) ≠ 0 := by
          rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        refine ⟨(Y : ZMod q) / D, ?_⟩
        have hc := congrArg (Int.cast : ℤ → ZMod q) h
        push_cast at hc
        rw [ZMod.natCast_self, zero_mul, zero_add] at hc
        rw [div_pow, hc]
        field_simp
  have main1 : ∀ x y : ℚ, y ^ 2 ≠ q * x ^ 2 + a := by
    intro x y h
    have hD : (x.den : ℤ) * y.den ≠ 0 := by simp
    apply desc _ (x.num * y.den) (y.num * x.den) ((x.den : ℤ) * y.den) rfl hD
    have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
    have e : (((y.num * x.den) ^ 2 : ℤ) : ℚ) =
        ((q * (x.num * y.den) ^ 2 + a * ((x.den : ℤ) * y.den) ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [hx, hy]
      linear_combination ((x.den : ℚ) ^ 2 * (y.den : ℚ) ^ 2) * h
    exact_mod_cast e
  refine ⟨fun ⟨x, y, h⟩ => main1 x y h, fun ⟨x, y, h⟩ => main1 (x ^ 2) y (by rw [h]; ring)⟩
