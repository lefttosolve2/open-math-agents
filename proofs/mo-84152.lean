import OMAStatements.S_mo_84152
import Mathlib

private lemma no_int_sol (q : ℕ) (a : ℤ) (hq : q.Prime)
    (ha : ¬ ∃ t : ZMod q, t ^ 2 = (a : ZMod q)) :
    ∀ n : ℕ, ∀ X Y d : ℤ, d.natAbs = n → d ≠ 0 → Y ^ 2 ≠ q * X ^ 2 + a * d ^ 2 := by
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  haveI : Fact q.Prime := ⟨hq⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X Y d hn hd heq
  by_cases hqd : (q : ℤ) ∣ d
  · obtain ⟨d', rfl⟩ := hqd
    have hY : (q : ℤ) ∣ Y := by
      apply hqZ.dvd_of_dvd_pow (n := 2)
      rw [heq]; exact ⟨X ^ 2 + a * q * d' ^ 2, by ring⟩
    obtain ⟨Y', rfl⟩ := hY
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have h2 : (q : ℤ) * Y' ^ 2 = X ^ 2 + a * q * d' ^ 2 := by
      have : (q : ℤ) * ((q : ℤ) * Y' ^ 2) = (q : ℤ) * (X ^ 2 + a * q * d' ^ 2) := by
        linear_combination heq
      exact mul_left_cancel₀ hq0 this
    have hX : (q : ℤ) ∣ X := by
      apply hqZ.dvd_of_dvd_pow (n := 2)
      exact ⟨Y' ^ 2 - a * d' ^ 2, by linear_combination -h2⟩
    obtain ⟨X', rfl⟩ := hX
    have h3 : Y' ^ 2 = q * X' ^ 2 + a * d' ^ 2 := by
      have : (q : ℤ) * Y' ^ 2 = (q : ℤ) * (q * X' ^ 2 + a * d' ^ 2) := by linear_combination h2
      exact mul_left_cancel₀ hq0 this
    have hd' : d' ≠ 0 := by rintro rfl; simp at hd
    have hlt : d'.natAbs < n := by
      rw [← hn, Int.natAbs_mul]
      have : 1 < (q : ℤ).natAbs := by simpa using hq.one_lt
      have : 0 < d'.natAbs := Int.natAbs_pos.mpr hd'
      nlinarith
    exact ih _ hlt X' Y' d' rfl hd' h3
  · apply ha
    have hdz : ((d : ZMod q)) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨(Y : ZMod q) * (d : ZMod q)⁻¹, ?_⟩
    have hc := congrArg (fun z : ℤ => (z : ZMod q)) heq
    simp only [Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, zero_add] at hc
    rw [mul_pow, hc, mul_assoc, ← mul_pow, mul_inv_cancel₀ hdz, one_pow, mul_one]

private lemma no_rat_sol (q : ℕ) (a : ℤ) (hq : q.Prime)
    (ha : ¬ ∃ t : ZMod q, t ^ 2 = (a : ZMod q)) : ¬ ∃ x y : ℚ, y ^ 2 = q * x ^ 2 + a := by
  rintro ⟨x, y, h⟩
  have hx := Rat.num_div_den x
  have hy := Rat.num_div_den y
  have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  apply no_int_sol q a hq ha _ (x.num * y.den) (y.num * x.den) (x.den * y.den : ℕ) rfl
    (by exact_mod_cast Nat.mul_ne_zero x.den_nz y.den_nz)
  have : ((y.num * x.den : ℤ) : ℚ) ^ 2 =
      ((q * (x.num * y.den) ^ 2 + a * ((x.den * y.den : ℕ) : ℤ) ^ 2 : ℤ) : ℚ) := by
    rw [← hx, ← hy] at h
    push_cast
    field_simp at h
    linear_combination h
  exact_mod_cast this

theorem OMA.solution : type_of% @OMA.S_mo_84152.main := by
  intro q a hq ha
  refine ⟨no_rat_sol q a hq ha, ?_⟩
  rintro ⟨x, y, h⟩
  exact no_rat_sol q a hq ha ⟨x ^ 2, y, by rw [h]; ring⟩
