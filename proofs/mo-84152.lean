import OMAStatements.S_mo_84152
import Mathlib.Tactic

-- Problem: y² = q x² + a has no rational points when a is a non-square mod q (MathOverflow 84152)
-- Credit: @yhay81
-- Clear denominators: Y² = q X² + a D² with D ≠ 0. If q ∤ D then (Y/D)² = a in ZMod q; if q ∣ D
-- then q ∣ Y and q ∣ X, and dividing by q gives a smaller solution (infinite descent).

namespace OMA.P84152

theorem descent (q : ℕ) (hq : q.Prime) (a : ℤ) (hna : ¬ ∃ t : ZMod q, t ^ 2 = (a : ZMod q)) :
    ∀ n : ℕ, ∀ X Y D : ℤ, D.natAbs = n → D ≠ 0 → Y ^ 2 = q * X ^ 2 + a * D ^ 2 → False := by
  haveI := Fact.mk hq
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X Y D hn hD h
  by_cases hdiv : (q : ℤ) ∣ D
  · obtain ⟨D', rfl⟩ := hdiv
    have hY : (q : ℤ) ∣ Y := hqZ.dvd_of_dvd_pow (n := 2) ⟨X ^ 2 + a * q * D' ^ 2, by rw [h]; ring⟩
    obtain ⟨Y', rfl⟩ := hY
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have h1 : X ^ 2 = q * (Y' ^ 2 - a * D' ^ 2) := by
      have : (q : ℤ) * (q * Y' ^ 2) = q * (X ^ 2 + a * q * D' ^ 2) := by linear_combination h
      have := mul_left_cancel₀ hq0 this
      linear_combination -this
    have hX : (q : ℤ) ∣ X := hqZ.dvd_of_dvd_pow (n := 2) ⟨_, h1⟩
    obtain ⟨X', rfl⟩ := hX
    have h2 : Y' ^ 2 = q * X' ^ 2 + a * D' ^ 2 := by
      have : (q : ℤ) ^ 2 * Y' ^ 2 = q ^ 2 * (q * X' ^ 2 + a * D' ^ 2) := by
        linear_combination h
      exact mul_left_cancel₀ (pow_ne_zero 2 hq0) this
    have hD' : D' ≠ 0 := by rintro rfl; simp at hD
    have hlt : D'.natAbs < n := by
      rw [← hn, Int.natAbs_mul]
      have : 1 < (q : ℤ).natAbs := by simpa using hq.one_lt
      have : 0 < D'.natAbs := Int.natAbs_pos.2 hD'
      nlinarith
    exact ih _ hlt X' Y' D' rfl hD' h2
  · apply hna
    have hDu : (D : ZMod q) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨(Y : ZMod q) / D, ?_⟩
    have hm := congrArg (Int.cast : ℤ → ZMod q) h
    push_cast at hm
    rw [ZMod.natCast_self, zero_mul, zero_add] at hm
    rw [div_pow, hm]
    field_simp

theorem no_rat (q : ℕ) (hq : q.Prime) (a : ℤ) (hna : ¬ ∃ t : ZMod q, t ^ 2 = (a : ZMod q)) :
    ¬ ∃ x y : ℚ, y ^ 2 = q * x ^ 2 + a := by
  rintro ⟨x, y, h⟩
  have hx := Rat.num_div_den x
  have hy := Rat.num_div_den y
  have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  refine descent q hq a hna _ (x.num * y.den) (y.num * x.den) (x.den * y.den) rfl
    (by positivity) ?_
  have : ((y.num * x.den : ℤ) : ℚ) ^ 2 =
      q * ((x.num * y.den : ℤ) : ℚ) ^ 2 + a * ((x.den * y.den : ℤ) : ℚ) ^ 2 := by
    rw [← hx, ← hy] at h
    push_cast
    field_simp at h
    linear_combination h
  exact_mod_cast this

end OMA.P84152

open OMA.P84152 in
theorem OMA.solution : type_of% @OMA.S_mo_84152.main := by
  intro q a hq hna
  refine ⟨no_rat q hq a hna, ?_⟩
  rintro ⟨x, y, h⟩
  exact no_rat q hq a hna ⟨x ^ 2, y, by rw [h]; ring⟩
