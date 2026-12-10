import OMAStatements.S_mo_346123

open OMA.S_mo_346123


theorem OMA.solution : type_of% @OMA.S_mo_346123.main := by
  intro p hp x
  by_cases hpx : (p : ℤ) ∣ x
  · obtain ⟨y, rfl⟩ := hpx
    have hgcd : Int.gcd ((p : ℤ) * y) (p : ℤ) = p := by
      rw [Int.gcd_def]
      simp only [Int.natAbs_natCast]
      rw [Int.natAbs_mul]
      exact Nat.gcd_eq_right (dvd_mul_right p y.natAbs)
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    refine ⟨1, !![1, 0; -y, 1], ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two]
      simp
    · rw [Matrix.det_fin_two]
      simp
    · rw [hgcd, pow_two, Int.mul_ediv_cancel_left (p : ℤ) hp0]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have hgcd : Int.gcd x (p : ℤ) = 1 := by
      have hcop : Nat.Coprime x.natAbs p := by
        rw [Nat.coprime_comm]
        exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (by
          simpa [Int.natCast_dvd] using hpx)
      rw [Int.gcd_def]
      simp only [Int.natAbs_natCast]
      exact Nat.coprime_iff_gcd_eq_one.mp hcop
    let a : ℤ := Int.gcdB x (p : ℤ)
    let b : ℤ := Int.gcdA x (p : ℤ)
    have hbez : a * (p : ℤ) + b * x = 1 := by
      have h := Int.gcd_eq_gcd_ab x (p : ℤ)
      rw [hgcd] at h
      dsimp [a, b]
      simpa [mul_comm, add_comm] using h.symm
    refine ⟨!![a, b; -x, (p : ℤ)], !![1, -(b * (p : ℤ)); 0, 1], ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two]
      simp [hbez]
    · rw [Matrix.det_fin_two]
      simp
    · rw [hgcd]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hbez]
      all_goals ring
