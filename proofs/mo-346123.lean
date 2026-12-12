import OMAStatements.S_mo_346123

-- Credit: @Oceanswave
/-! Direct proof of `mo-346123`: explicit unimodular factors giving the Smith normal form of `!![p, 0; x, p]` over `ℤ`. -/

theorem OMA.solution : type_of% @OMA.S_mo_346123.main := by
  intro p hp x
  have hmul : ∀ a b c d e f g h : ℤ, (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) * !![e, f; g, h] = !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := fun _ _ _ _ _ _ _ _ => by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> rfl
  have heq : ∀ a b c d e f g h : ℤ, a = e → b = f → c = g → d = h → (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) = !![e, f; g, h] := by rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
  have hdet1 : ∀ a b c d : ℤ, a * d - b * c = 1 → IsUnit (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ).det := fun _ _ _ _ h => by rw [Matrix.det_fin_two_of, h]; exact isUnit_one
  rcases hp.eq_one_or_self_of_dvd (Int.gcd x p) (Int.ofNat_dvd.mp (Int.gcd_dvd_right x p)) with hg | hg
  · let a : ℤ := Int.gcdA x p; let b : ℤ := Int.gcdB x p
    have hab : x * a + (p : ℤ) * b = 1 := by have h := Int.gcd_eq_gcd_ab x p; rw [hg, Nat.cast_one] at h; exact h.symm
    refine ⟨!![b, a; -x, (p : ℤ)], !![1, -(a * (p : ℤ)); 0, 1], hdet1 _ _ _ _ (by linear_combination hab), hdet1 _ _ _ _ (by ring), ?_⟩
    rw [hg, Nat.cast_one, show (p : ℤ) ^ 2 / 1 = (p : ℤ) ^ 2 by omega, Matrix.diagonal_vec2, hmul, hmul, show b * (p : ℤ) + a * x = 1 by linear_combination hab]
    exact heq _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)
  · obtain ⟨q, hq⟩ : (p : ℤ) ∣ x := by have h := Int.gcd_dvd_left x (p : ℤ); rw [hg] at h; exact h
    refine ⟨!![1, 0; -q, 1], !![1, 0; 0, 1], hdet1 _ _ _ _ (by ring), hdet1 _ _ _ _ (by ring), ?_⟩
    rw [hg, show (p : ℤ) ^ 2 / (p : ℤ) = (p : ℤ) by rw [sq, Int.mul_ediv_cancel_left _ (by have := hp.ne_zero; omega)], Matrix.diagonal_vec2, hq, hmul, hmul]
    exact heq _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)
