import OMAStatements.S_mo_346123

theorem OMA.solution : type_of% @OMA.S_mo_346123.main := by
  intro p hp x
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases h : (p : ℤ) ∣ x
  · obtain ⟨k, rfl⟩ := h
    have hg : Int.gcd ((p : ℤ) * k) p = p := by
      rw [Int.gcd_comm]; exact Int.gcd_eq_natAbs ▸ by simp [Int.gcd, Int.natAbs_mul]
    rw [hg]
    refine ⟨!![1, 0; -k, 1], 1, ?_, by simp, ?_⟩
    · simp
    · have : ((p : ℤ) ^ 2) / (p : ℤ) = p := by rw [pow_two]; exact Int.mul_ediv_cancel _ hp'
      rw [this]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · have hc : IsCoprime x (p : ℤ) := by
      have := (Int.isCoprime_iff_gcd_eq_one (m := x) (n := p)).mpr
      apply this
      have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have : IsCoprime (p : ℤ) x := (Prime.coprime_iff_not_dvd hpp).mpr h
      exact Int.isCoprime_iff_gcd_eq_one.mp this.symm
    obtain ⟨a, b, hab⟩ := hc
    have hg : Int.gcd x p = 1 := Int.isCoprime_iff_gcd_eq_one.mp ⟨a, b, hab⟩
    rw [hg]
    refine ⟨!![b, a; -x, p], !![1, -a * p; 0, 1], ?_, by simp, ?_⟩
    · have : (!![b, a; -x, (p : ℤ)]).det = 1 := by
        rw [Matrix.det_fin_two_of]; linear_combination hab
      rw [this]; exact isUnit_one
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination hab | linear_combination (-(p : ℤ) * a) * hab
