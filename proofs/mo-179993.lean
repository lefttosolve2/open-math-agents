import OMAStatements.S_mo_179993

open Polynomial OMA.S_mo_179993

private theorem transformed_coeff_zero (n : ℕ) (f : Fin (n + 1) → ℤ) (a b c d : ℤ) :
    (transformed n f a b c d).coeff 0 = form n f a c := by
  rw [← Polynomial.constantCoeff_apply]
  simp only [transformed, form, map_sum, map_mul, map_pow, map_add,
    map_intCast, Polynomial.constantCoeff_apply, coeff_C_zero, coeff_X_zero, mul_zero, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_179993.main := by
  intro n f
  simp_rw [transformed_coeff_zero]
  constructor
  · rintro ⟨x, y, hxy⟩
    cases n with
    | zero =>
      exact ⟨1, 0, 0, 1, by norm_num, by simpa [form, Fin.sum_univ_one] using hxy⟩
    | succ n =>
      have hd : (Int.gcd x y : ℤ) ∣ form (n + 1) f x y := by
        unfold form
        apply Finset.dvd_sum
        intro i _
        by_cases hi : i.val = 0
        · simp only [hi, Nat.sub_zero, pow_zero, mul_one, pow_succ]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Int.gcd_dvd_left x y) _) _
        · exact dvd_mul_of_dvd_right
            ((Int.gcd_dvd_right x y).trans (dvd_pow_self _ hi)) _
      rw [hxy] at hd
      have hg : Int.gcd x y = 1 := by exact_mod_cast (Int.natCast_dvd_natCast.mp hd |> Nat.dvd_one.mp)
      have hb := Int.gcd_eq_gcd_ab x y
      rw [hg] at hb
      refine ⟨x, -Int.gcdB x y, y, Int.gcdA x y, ?_, hxy⟩
      push_cast at hb
      linear_combination -hb
  · rintro ⟨a, b, c, d, _, h⟩
    exact ⟨a, c, h⟩
