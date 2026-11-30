import OMAStatements.S_mo_179993

-- Credit: @Oceanswave
/-! Direct proof of `mo-179993`: a binary form represents `1` over `ℤ` iff some `SL₂(ℤ)` transform has constant term `1`, via Bézout's identity. -/

theorem OMA.solution : type_of% @OMA.S_mo_179993.main := by
  intro n f
  have hcoeff : ∀ a b c d, (OMA.S_mo_179993.transformed n f a b c d).coeff 0 = OMA.S_mo_179993.form n f a c := fun a b c d => by
    simp only [Polynomial.coeff_zero_eq_eval_zero, OMA.S_mo_179993.transformed, OMA.S_mo_179993.form,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_intCast, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero]
  refine ⟨fun ⟨x, y, hxy⟩ => ?_, fun ⟨a, b, c, d, _, h1⟩ => ⟨a, c, (hcoeff a b c d).symm.trans h1⟩⟩
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨1, 0, 0, 1, by norm_num, ?_⟩
    rw [hcoeff]
    simpa only [OMA.S_mo_179993.form, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
      Nat.sub_zero, pow_zero, mul_one, add_zero] using hxy
  · have hg : (Int.gcd x y : ℤ) ∣ (1 : ℕ) := by
      rw [Nat.cast_one, ← hxy, OMA.S_mo_179993.form]
      exact Finset.dvd_sum fun i _ => by
        rcases eq_or_ne i.val 0 with hi | hi
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow (Int.gcd_dvd_left x y) (by omega)) _) _
        · exact dvd_mul_of_dvd_right (dvd_pow (Int.gcd_dvd_right x y) hi) _
    have hg1 : Int.gcd x y = 1 := Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hg)
    refine ⟨x, -Int.gcdB x y, y, Int.gcdA x y, ?_, by rw [hcoeff, hxy]⟩
    have hbez := Int.gcd_eq_gcd_ab x y; rw [hg1, Nat.cast_one] at hbez; linarith
