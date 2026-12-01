import OMAStatements.S_mo_178134

theorem OMA.solution : type_of% @OMA.S_mo_178134.main := by
  intro n r hn hr ⟨m, hm⟩
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.bertrand (n / 2) (by omega)
  let S := (Finset.Icc 1 n).erase p
  let D : ℕ := ∏ k ∈ S, k
  have hpr (k : ℕ) : ((k : ℝ) ^ ((1 : ℝ) / r)) ^ r = k := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg k), one_div_mul_cancel hr0, Real.rpow_one]
  have hint (k : ℕ) : IsIntegral ℤ ((k : ℝ) ^ ((1 : ℝ) / r)) :=
    IsIntegral.of_pow (by omega : 0 < r) (by rw [hpr]; simpa using isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := (k : ℤ)))
  have heq : (D : ℝ) / (p : ℝ) ^ ((1 : ℝ) / r) = (D : ℝ) * m - ∑ k ∈ S, (D : ℝ) / (k : ℝ) ^ ((1 : ℝ) / r) := by
    have hmul := congrArg ((D : ℝ) * ·) hm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨hp.one_lt.le, hp2.trans (by omega)⟩), mul_add, Finset.mul_sum] at hmul
    simp only [mul_one_div] at hmul; linarith
  have hmI : IsIntegral ℤ ((D : ℝ) * m) := by simpa using isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := (D : ℤ) * m)
  have hiL : IsIntegral ℤ (((D : ℝ) / (p : ℝ) ^ ((1 : ℝ) / r)) ^ r) := by
    refine (heq ▸ IsIntegral.sub hmI (IsIntegral.sum _ fun k hk => ?_)).pow r
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun k : ℕ => k) hk
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2).1
    have hkr : (k : ℝ) ^ ((1 : ℝ) / r) ≠ 0 := (Real.rpow_pos_of_pos hk0 _).ne'
    have ht : (D : ℝ) / (k : ℝ) ^ ((1 : ℝ) / r) = (c : ℝ) * ((k : ℝ) ^ ((1 : ℝ) / r)) ^ (r - 1) := by
      rw [div_eq_iff hkr, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega), hpr]; exact_mod_cast hc.trans (mul_comm k c)
    have hcI : IsIntegral ℤ (c : ℝ) := by simpa using isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := (c : ℤ))
    rw [ht]; exact hcI.mul ((hint k).pow _)
  rw [div_pow, hpr p, show (D : ℝ) ^ r / p = algebraMap ℚ ℝ ((D ^ r : ℚ) / p) by push_cast; rfl] at hiL
  let _ : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hiL)
  have hzp : ((p : ℤ) * z : ℚ) = (D ^ r : ℕ) := by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    push_cast; rw [show (z : ℚ) = (D ^ r : ℚ) / p by exact_mod_cast hz, mul_div_cancel₀ _ hp0]
  obtain ⟨k, hk, hpk⟩ := (hp.prime.dvd_finsetProd_iff id).mp (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp ⟨z, (by exact_mod_cast hzp.symm)⟩))
  have ⟨hkp, hkI⟩ := Finset.mem_erase.mp hk
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hkI
  obtain ⟨c, rfl⟩ := hpk
  have hc2 : 2 ≤ c := by by_contra!; interval_cases c; { omega }; { exact hkp (mul_one p) }
  have : n < 2 * p := by omega
  nlinarith
