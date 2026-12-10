import OMAStatements.S_mo_346123

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_346123.main := by
  intro p hp x
  by_cases hdiv : (p : ℤ) ∣ x
  · rcases hdiv with ⟨k, rfl⟩
    have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hg : Int.gcd ((p : ℤ) * k) (p : ℤ) = p := by
      apply Nat.dvd_antisymm
      · exact_mod_cast (Int.gcd_dvd_right ((p : ℤ) * k) (p : ℤ))
      · exact_mod_cast (Int.dvd_gcd (⟨k, by ring⟩ : (p : ℤ) ∣ (p : ℤ) * k) (dvd_refl (p : ℤ)))
    have hdivp : ((p : ℤ) ^ 2) / (p : ℤ) = (p : ℤ) := by
      rw [pow_two]
      exact Int.mul_ediv_cancel_left (a := (p : ℤ)) (b := (p : ℤ)) hpz
    refine ⟨!![1, 0; -k, 1], 1, ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_two]
    · have hdet : (1 : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := Matrix.det_one
      rw [hdet]
      exact isUnit_one
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, hg, hdivp] <;>
        ring
  · have hg : Int.gcd x (p : ℤ) = 1 := by
      have hdvd : Int.gcd x (p : ℤ) ∣ p := by
        exact_mod_cast (Int.gcd_dvd_right x (p : ℤ))
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
      · exact h1
      · exfalso
        apply hdiv
        have hx : (Int.gcd x (p : ℤ) : ℤ) ∣ x := Int.gcd_dvd_left x (p : ℤ)
        rw [h1] at hx
        exact hx
    have hbez : Int.gcdB x (p : ℤ) * (p : ℤ) + Int.gcdA x (p : ℤ) * x = 1 := by
      have h := Int.gcd_eq_gcd_ab x (p : ℤ)
      rw [hg] at h
      have h' : (1 : ℤ) = x * Int.gcdA x (p : ℤ) + (p : ℤ) * Int.gcdB x (p : ℤ) := by
        simpa using h
      rw [h']
      ring
    refine ⟨!![Int.gcdB x (p : ℤ), Int.gcdA x (p : ℤ); -x, (p : ℤ)],
            !![1, -(Int.gcdA x (p : ℤ) * (p : ℤ)); 0, 1], ?_, ?_, ?_⟩
    · have hdet : (!![Int.gcdB x (p : ℤ), Int.gcdA x (p : ℤ); -x, (p : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
        simp [Matrix.det_fin_two]
        nlinarith [hbez]
      rw [hdet]
      exact isUnit_one
    · have hdet : (!![1, -(Int.gcdA x (p : ℤ) * (p : ℤ)); 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
        simp [Matrix.det_fin_two]
      rw [hdet]
      exact isUnit_one
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, hg, hbez] <;>
        ring
